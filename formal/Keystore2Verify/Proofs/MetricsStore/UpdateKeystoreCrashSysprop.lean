import Keystore2Verify.Specs.Defs.MetricsStore
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorem for `keystore2::metrics_store::update_keystore_crash_sysprop`

`update_keystore_crash_sysprop` reads the system property `keystore.crash_count` and
writes it back: 0 when the property is absent, the old value plus one otherwise. It logs
an error and returns when the read or the write fails.

Source: "keystore2/src/metrics_store.rs"
-/

/-! `update_keystore_crash_sysprop` reads `keystore.crash_count` through `read_keystore_crash_count`
(a keystore2 function that the translation keeps opaque, used through its contract), computes the
new count and writes its decimal text back. The property store before and after the calls is
ambient state that the model does not represent (idealisation I9): each statement pins the outcome
of the one read and, where the property is written, the text written and the outcome of the one
write (idealisation I3). The log lines of the failure paths are not specified (idealisation I6). -/

namespace keystore2.metrics_store
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.MetricsStore
open rustutils.android.system_properties renaming
  read → readProperty, write → writeProperty, PropertyWatcherError → PropWatchErr

private lemma toDigitsCore_len (fuel n : Nat) (acc : List Char) :
    ∀ d, 0 < d → n < 10 ^ d → (Nat.toDigitsCore 10 fuel n acc).length ≤ acc.length + d := by
  induction fuel generalizing n acc with
  | zero => intro d _ _; simp [Nat.toDigitsCore]
  | succ fuel ih =>
    intro d hd_pos hd
    unfold Nat.toDigitsCore
    dsimp only
    split
    · simp; omega
    · rename_i hne
      have hd2 : 2 ≤ d := by
        by_contra hlt
        have hd1 : d = 1 := by omega
        subst hd1
        simp at hd
        omega
      have hlt : n / 10 < 10 ^ (d - 1) := by
        have hpow : 10 ^ d = 10 ^ (d - 1) * 10 := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, Nat.pow_succ]
        omega
      have h := ih (n / 10) (Nat.digitChar (n % 10) :: acc) (d - 1) (by omega) hlt
      simp only [List.length_cons] at h
      omega

private lemma utf8Size_le_four (c : Char) : c.utf8Size ≤ 4 := by
  unfold Char.utf8Size
  dsimp only
  split <;> try omega
  split <;> try omega
  split <;> omega

private lemma utf8ByteSize_ofList_le (l : List Char) : (String.ofList l).utf8ByteSize ≤ 4 * l.length := by
  induction l with
  | nil => simp
  | cons c cs ih =>
    have hcons : String.ofList (c :: cs) = String.singleton c ++ String.ofList cs := by
      rw [← String.toList_inj]; simp
    rw [hcons, String.utf8ByteSize_append, String.utf8ByteSize_singleton]
    simp only [List.length_cons]
    have hc := utf8Size_le_four c
    omega

private lemma decimal_utf8_len_le (n : Std.I32) :
    (ExternalsMore.utf8Bytes (ExternalsMore.decimal n.val)).length ≤ Std.Usize.max := by
  have hnat : n.val.natAbs ≤ 2 ^ 31 := by scalar_tac
  have h1 : (ExternalsMore.utf8Bytes (ExternalsMore.decimal n.val)).length ≤ 44 := by
    unfold ExternalsMore.utf8Bytes ExternalsMore.decimal
    rw [List.length_map, Array.length_toList, ← ByteArray.size, String.size_toByteArray]
    cases hn : n.val with
    | ofNat k =>
      have hk : k < 10 ^ 10 := by rw [hn] at hnat; simp at hnat; omega
      have hlen := toDigitsCore_len (k + 1) k [] 10 (by omega) hk
      have hstr : toString (Int.ofNat k) = String.ofList (Nat.toDigits 10 k) := rfl
      rw [hstr]
      have hb := utf8ByteSize_ofList_le (Nat.toDigits 10 k)
      unfold Nat.toDigits at hb ⊢
      simp at hlen
      omega
    | negSucc k =>
      have hk : k + 1 < 10 ^ 10 := by rw [hn] at hnat; simp at hnat; omega
      have hlen := toDigitsCore_len (k + 1 + 1) (k + 1) [] 10 (by omega) hk
      have hstr : toString (Int.negSucc k) = String.ofList ('-' :: Nat.toDigits 10 (k + 1)) := by
        simp [toString, Int.repr, Nat.repr]
      rw [hstr]
      have hb := utf8ByteSize_ofList_le ('-' :: Nat.toDigits 10 (k + 1))
      simp only [List.length_cons] at hb
      unfold Nat.toDigits at hb ⊢
      simp at hlen
      omega
  have : 44 ≤ Std.Usize.max := by scalar_tac
  omega

/-- **Spec theorem for `keystore2::metrics_store::update_keystore_crash_sysprop`**

boundary(rustutils::android::system_properties::read, write): on the paths that write, the
statement pins the property read and its outcome, and the text written and the outcome of the
write; the property after the write is ambient state.
boundary(rustutils::android::system_properties::read): on the paths that return before the write
(the read fails, or the property holds a text that `str::parse::<i32>` rejects), the statement
pins the property read and its outcome; these paths supply no write observation.
conditional: `update_keystore_crash_sysprop` returns `()` on every path that does not panic. If the
read of `keystore.crash_count` gives `p`, which `read_keystore_crash_count` makes the count `o`
(`crashCountOf`: none for an absent property, `some c` for a text read as `c`), the new count is
`n = crashCountNext o` (0 when absent, `c + 1` otherwise), and the function writes the decimal text
of `n` to `keystore.crash_count`; it returns `()` whether the write returns `Ok` or an error. If the
read fails, or the property holds a text that `str::parse::<i32>` rejects, the function returns
`()` without a write: the property is left as it is. In the Rust source a failed read, a rejected
text and a failed write are logged, if the log level allows it.
Hypotheses: the contract for `read_keystore_crash_count` and that the read returns. Only when the
read gives a count `o`: that `crashCountNext o` returns, so the count is not `i32::MAX`, whose
increment overflows (`update_keystore_crash_sysprop_overflow`). Only when, in addition,
`crashCountNext o` returns the new count `n`: the assumptions about `to_string` (the decimal text
of an `i32`) and `String::deref`, and that the write of the decimal text of `n` returns. Only on
the paths that log: the returning-log assumption `ExternalsMore.LogCallReturnsSpec` at target
`"keystore2::metrics_store"` (logging is disabled by the static or the runtime level, or it is
enabled and `loc` and `log` return), at level `Warn` for a failed read or a rejected text
(`h_warn`), and at level `Error` for a failed write (`h_error`).
Intent: the doc comment metrics_store.rs:813-815 (absent: the property is set to 0; present: it
is incremented) and the caller keystore2_main.rs:75-79, which counts the restarts of keystore.
Intent: metrics_store.rs:836-846 (a failed write is logged and the function returns).
Intent: metrics_store.rs:820-830 (a failed read is logged, "keystore crashes will not be
logged", and the function returns before the write).
Intent: metrics_store.rs:820-830 (an error of `read_keystore_crash_count`, here the parse error
of metrics_store.rs:852, is logged and the function returns before the write). -/
@[step]
theorem update_keystore_crash_sysprop_spec (root : anyhow.Error → ErrRoot)
    (hrc : ReadKeystoreCrashCountContract root)
    (h_read : readProperty KEYSTORE_CRASH_COUNT_PROPERTY ⦃ fun _ => True ⦄)
    (h_update : CrashCountUpdateContract)
    (h_warn : CrashCountReadOrParseFailed →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::metrics_store") log.Level.Warn)
    (h_error : CrashCountWriteFailed →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::metrics_store") log.Level.Error) :
    update_keystore_crash_sysprop ⦃ (result : Unit) =>
      result = () ⦄ := by
  obtain ⟨x, hx, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp h_read
  obtain ⟨r, hr, hrc_post⟩ := hrc x hx
  unfold update_keystore_crash_sysprop
  simp only [hr, bind_ok]
  cases x with
  | Err pe =>
    obtain ⟨e, he, _⟩ := hrc_post
    subst he
    have hlog := h_warn (Or.inl ⟨pe, hx⟩)
    rcases hlog with (hfalse | ⟨htrue, lf, hmax, hdyn⟩) | ⟨htrue, ⟨lf, hmax, hdyn⟩, l, hloc, hapi⟩
    · simp [hfalse]
    · simp [htrue, hmax, hdyn]
    · have hdbg : core.fmt.rt.Argument.new_debug anyhow.Error.Insts.CoreFmtDebug e = ok () := rfl
      have hnew_args : ∀ (s : Std.Array Std.U8 138#usize)
          (a : Std.Array core.fmt.rt.Argument 1#usize),
          core.fmt.Arguments.new s a = ok () := fun _ _ => rfl
      have hapi' := hapi () ()
      simp only [htrue, ↓reduceIte, hmax, bind_ok, hdyn, hdbg, hnew_args, hloc]
      erw [Std.bind_ok]; erw [Std.bind_ok]
      exact Keystore2Verify.SpecStyle.spec_of_ok hapi' trivial
  | Ok p =>
    cases hco : crashCountOf p with
    | none =>
      obtain ⟨e, he, _⟩ := hrc_post.2 hco
      subst he
      have hlog := h_warn (Or.inr ⟨p, hx, hco⟩)
      rcases hlog with (hfalse | ⟨htrue, lf, hmax, hdyn⟩) | ⟨htrue, ⟨lf, hmax, hdyn⟩, l, hloc, hapi⟩
      · simp [hfalse]
      · simp [htrue, hmax, hdyn]
      · have hdbg : core.fmt.rt.Argument.new_debug anyhow.Error.Insts.CoreFmtDebug e = ok () := rfl
        have hnew_args : ∀ (s : Std.Array Std.U8 138#usize)
            (a : Std.Array core.fmt.rt.Argument 1#usize),
            core.fmt.Arguments.new s a = ok () := fun _ _ => rfl
        have hapi' := hapi () ()
        simp only [htrue, ↓reduceIte, hmax, bind_ok, hdyn, hdbg, hnew_args, hloc]
        erw [Std.bind_ok]; erw [Std.bind_ok]
        exact Keystore2Verify.SpecStyle.spec_of_ok hapi' trivial
    | some c =>
      obtain ⟨o, ho, homap⟩ := hrc_post.1 c hco
      subst ho
      rw [← homap] at hco
      obtain ⟨n, hn, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp (h_update.1 p o hx hco)
      obtain ⟨htostr, hderef⟩ := h_update.2.1 p o n hx hco hn
      have hlen_dec := decimal_utf8_len_le n
      obtain ⟨s1, hs1, hs1_val⟩ := hderef (ExternalsMore.decimal n.val) hlen_dec
      obtain ⟨r1, hr1, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
        (h_update.2.2 p o n hx hco hn s1 hs1_val)
      cases o with
      | none =>
        have hn' : 0#i32 = n := Result.ok_injective hn
        subst hn'
        simp only [bind_ok, htostr.2.1 0#i32, hs1, hr1]
        cases r1 with
        | Ok _ => exact Keystore2Verify.SpecStyle.spec_of_ok rfl trivial
        | Err e =>
          have hlog := h_error ⟨p, none, 0#i32, s1, e, hx, hco, hn, hs1_val, hr1⟩
          rcases hlog with (hfalse | ⟨htrue, lf, hmax, hdyn⟩) | ⟨htrue, ⟨lf, hmax, hdyn⟩, l, hloc, hapi⟩
          · simp [hfalse]
          · simp [htrue, hmax, hdyn]
          · have hdbg : core.fmt.rt.Argument.new_debug PropWatchErr.Insts.CoreFmtDebug e = ok () := rfl
            have hnew_args : ∀ (s : Std.Array Std.U8 88#usize)
                (a : Std.Array core.fmt.rt.Argument 1#usize),
                core.fmt.Arguments.new s a = ok () := fun _ _ => rfl
            have hapi' := hapi () ()
            simp only [htrue, ↓reduceIte, hmax, bind_ok, hdyn, hdbg, hnew_args, hloc]
            erw [Std.bind_ok]; erw [Std.bind_ok]
            exact Keystore2Verify.SpecStyle.spec_of_ok hapi' trivial
      | some count =>
        have hn' : count + 1#i32 = ok n := hn
        simp only [hn', bind_ok, htostr.2.1 n, hs1, hr1]
        cases r1 with
        | Ok _ => exact Keystore2Verify.SpecStyle.spec_of_ok rfl trivial
        | Err e =>
          have hlog := h_error ⟨p, some count, n, s1, e, hx, hco, hn, hs1_val, hr1⟩
          rcases hlog with (hfalse | ⟨htrue, lf, hmax, hdyn⟩) | ⟨htrue, ⟨lf, hmax, hdyn⟩, l, hloc, hapi⟩
          · simp [hfalse]
          · simp [htrue, hmax, hdyn]
          · have hdbg : core.fmt.rt.Argument.new_debug PropWatchErr.Insts.CoreFmtDebug e = ok () := rfl
            have hnew_args : ∀ (s : Std.Array Std.U8 88#usize)
                (a : Std.Array core.fmt.rt.Argument 1#usize),
                core.fmt.Arguments.new s a = ok () := fun _ _ => rfl
            have hapi' := hapi () ()
            simp only [htrue, ↓reduceIte, hmax, bind_ok, hdyn, hdbg, hnew_args, hloc]
            erw [Std.bind_ok]; erw [Std.bind_ok]
            exact Keystore2Verify.SpecStyle.spec_of_ok hapi' trivial

end keystore2.metrics_store

namespace Keystore2Verify.MetricsStore
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open rustutils.android.system_properties renaming
  read → readProperty, write → writeProperty, PropertyWatcherError → PropWatchErr

/-- boundary(rustutils::android::system_properties::read): the statement pins the property read
and its outcome.
conditional: if `keystore.crash_count` holds a text that reads as `i32::MAX`, the increment
overflows and the function fails with an integer overflow (a panic in builds with overflow
checks). No hypothesis is made about the write: it is not called. Hypotheses: the contract for
`read_keystore_crash_count`; the outcome of the read.
Intent: metrics_store.rs:818 (`count + 1`, an `i32` addition). -/
theorem update_keystore_crash_sysprop_overflow (root : anyhow.Error → ErrRoot)
    (hrc : ReadKeystoreCrashCountContract root) (t : String)
    (hread : readProperty metrics_store.KEYSTORE_CRASH_COUNT_PROPERTY = ok (ROk (some t)))
    (hc : parseI32 t = some (2 ^ 31 - 1)) :
    metrics_store.update_keystore_crash_sysprop = fail Error.integerOverflow := by
  obtain ⟨r, hr, hrc_post⟩ := hrc (ROk (some t)) hread
  have hco : crashCountOf (some t) = some (some (2 ^ 31 - 1)) := by simp [crashCountOf, hc]
  obtain ⟨o, ho, homap⟩ := hrc_post.1 (some (2 ^ 31 - 1)) hco
  subst ho
  cases o with
  | none => simp at homap
  | some c =>
    simp only [Option.map_some, Option.some.injEq] at homap
    have hc_eq : c = 2147483647#i32 := IScalar.val_eq_imp _ _ homap
    subst hc_eq
    have hover : (2147483647#i32 : Std.I32) + 1#i32 = fail Error.integerOverflow := by
      change IScalar.tryMk .I32 (2147483647 + 1) = fail Error.integerOverflow
      simp [IScalar.tryMk, IScalar.tryMkOpt]
    unfold metrics_store.update_keystore_crash_sysprop
    simp [hr, hover]

end Keystore2Verify.MetricsStore
