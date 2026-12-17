/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.MetricsStore
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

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

private lemma utf8ByteSize_ofList_le (l : List Char) :
    (String.ofList l).utf8ByteSize ≤ 4 * l.length := by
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

private theorem log_debug_returns_spec {T : Type} {N : Std.Usize} {target : Str} {lv : log.Level}
    {inst : core.fmt.Debug T} {e : T} {fmt : Std.Array Std.U8 N}
    (hlog : ExternalsMore.LogCallReturnsSpec target lv) :
    (do
      let b ← core.cmp.PartialOrd.le.trait_default
        log.Level.Insts.CoreCmpPartialOrdLevelFilter lv log.STATIC_MAX_LEVEL
      if b then
        let lf ← log.max_level
        let b1 ← core.cmp.PartialOrd.le.trait_default
          log.Level.Insts.CoreCmpPartialOrdLevelFilter lv lf
        if b1 then
          let a ← core.fmt.rt.Argument.new_debug inst e
          let a1 ← core.fmt.Arguments.new fmt (Array.make 1#usize [a])
          let l ← log.__private_api.loc
          log.__private_api.log Tuple.Insts.Log__private_apiSealedKVs
            log.__private_api.GlobalLogger.Insts.LogLog () a1 lv (target, target, l) ()
        else ok ()
      else ok ()) ⦃ (_ : Unit) => True ⦄ := by
  rcases hlog with (hfalse | ⟨htrue, lf, hmax, hdyn⟩) | ⟨htrue, ⟨lf, hmax, hdyn⟩, l, hloc, hapi⟩
  · simp only [hfalse, bind_ok, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]
  · dsimp only at hdyn
    simp only [htrue, bind_ok, ↓reduceIte, hmax, hdyn, Bool.false_eq_true, WP.spec_ok]
  · dsimp only at hdyn
    simp only [htrue, bind_ok, ↓reduceIte, hmax, hdyn, hloc]
    have := fun a t => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hapi a t)
    step*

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
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hr as ⟨r', hr'⟩
  subst hr'
  cases x with
  | Err pe =>
    obtain ⟨e, he, _⟩ := hrc_post
    subst he
    dsimp only
    exact log_debug_returns_spec (h_warn (Or.inl ⟨pe, hx⟩))
  | Ok p =>
    cases hco : crashCountOf p with
    | none =>
      obtain ⟨e, he, _⟩ := hrc_post.2 hco
      subst he
      dsimp only
      exact log_debug_returns_spec (h_warn (Or.inr ⟨p, hx, hco⟩))
    | some c =>
      obtain ⟨o, ho, homap⟩ := hrc_post.1 c hco
      subst ho
      rw [← homap] at hco
      have hnext : (match o with | none => ok 0#i32 | some count => count + 1#i32)
          ⦃ (n : Std.I32) => crashCountNext o = ok n ∧ True ⦄ := by
        cases o <;> exact Keystore2Verify.StepAdapters.spec_with_eq (h_update.1 p _ hx hco)
      step with hnext as ⟨n, hn⟩
      obtain ⟨htostr, hderef⟩ := h_update.2.1 p o n hx hco hn
      have _ := decimal_utf8_len_le n
      step as ⟨s, hs⟩
      subst hs
      step as ⟨s1, hs1_val⟩
      step with Keystore2Verify.StepAdapters.spec_with_eq
        (h_update.2.2 p o n hx hco hn s1 hs1_val) as ⟨r1, hr1⟩
      cases r1 with
      | Ok _ => step*
      | Err e =>
        dsimp only
        exact log_debug_returns_spec (h_error ⟨p, o, n, s1, e, hx, hco, hn, hs1_val, hr1⟩)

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
