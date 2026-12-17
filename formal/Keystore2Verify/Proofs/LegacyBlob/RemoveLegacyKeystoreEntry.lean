import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.LegacyBlob.MakeLegacyKeystoreEntryFilename
import Keystore2Verify.Proofs.LegacyBlob.RemoveUserDirIfEmpty
import Keystore2Verify.Proofs.LegacyBlob.WithRetryInterrupted
import Keystore2Verify.Proofs.Utils.AppUid

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::remove_legacy_keystore_entry`

`remove_legacy_keystore_entry` removes the file of an entry of Keystore 1.0 and then the user
directory when it is empty. It returns whether the file existed, and `Ok false` for an alias with
a known prefix.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob

private lemma utf8Bytes_append' (a b : String) :
    Keystore2Verify.ExternalsMore.utf8Bytes (a ++ b) =
      Keystore2Verify.ExternalsMore.utf8Bytes a ++ Keystore2Verify.ExternalsMore.utf8Bytes b := by
  unfold Keystore2Verify.ExternalsMore.utf8Bytes
  simp [String.toByteArray_append]

private lemma ub_dec (c : Char) (h : c = '-' ∨ c.isDigit = true) :
    (Keystore2Verify.ExternalsMore.utf8Bytes (String.singleton c)).length = 1 ∧
    (Keystore2Verify.ExternalsMore.utf8Bytes (String.singleton c)).head? ≠ some 47#u8 := by
  have key : ∀ n, n < 58 → (n = 45 ∨ 48 ≤ n) →
      (Keystore2Verify.ExternalsMore.utf8Bytes (String.singleton (Char.ofNat n))).length = 1 ∧
      (Keystore2Verify.ExternalsMore.utf8Bytes (String.singleton (Char.ofNat n))).head? ≠
        some 47#u8 := by
    decide +kernel
  have hn : c.toNat < 58 ∧ (c.toNat = 45 ∨ 48 ≤ c.toNat) := by
    rcases h with rfl | h
    · decide
    · simp only [Char.isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h1, h2⟩ := h
      simp only [ge_iff_le, UInt32.le_iff_toNat_le] at h1 h2
      have e0 : '0'.val.toNat = 48 := by decide +kernel
      have e9 : '9'.val.toNat = 57 := by decide +kernel
      simp only [Char.toNat]
      omega
  have := key c.toNat hn.1 hn.2
  rwa [Char.ofNat_toNat] at this

private lemma decimal_first (n : Int) :
    ∃ c cs, (Keystore2Verify.ExternalsMore.decimal n).toList = c :: cs ∧
      (c = '-' ∨ c.isDigit = true) := by
  unfold Keystore2Verify.ExternalsMore.decimal
  cases n with
  | ofNat m =>
    have h1 : toString (Int.ofNat m) = Nat.repr m := rfl
    rw [h1, Nat.toList_repr]
    obtain ⟨c, cs, h⟩ := List.exists_cons_of_ne_nil (Nat.toDigits_ne_nil (n := m) (b := 10))
    exact ⟨c, cs, h, Or.inr (Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) (by rw [h]; simp))⟩
  | negSucc m =>
    have h1 : toString (Int.negSucc m) = "-" ++ Nat.repr (m + 1) := rfl
    rw [h1]
    simp

private lemma decimal_head (n : Int) (t : String) (u : List Std.U8) :
    (Keystore2Verify.ExternalsMore.utf8Bytes (Keystore2Verify.ExternalsMore.decimal n ++ t) ++
      u).head? ≠ some 47#u8 := by
  obtain ⟨c, cs, h, hc⟩ := decimal_first n
  have hd : Keystore2Verify.ExternalsMore.decimal n =
      String.singleton c ++ String.ofList cs := by
    apply String.ext
    simp [h]
  obtain ⟨hl, hh⟩ := ub_dec c hc
  rw [hd, String.append_assoc, utf8Bytes_append']
  generalize Keystore2Verify.ExternalsMore.utf8Bytes (String.singleton c) = l at hl hh ⊢
  match l, hl with
  | [b], _ => simpa using hh

private lemma userPath_ok (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max) :
    ∃ r, make_user_path_name self user = ok r ∧ view r = userDirBytes (view self.path) user := by
  obtain ⟨hclone, hpushS, -, -, -, hto, hpstr, hsderef, hts⟩ := hps
  obtain ⟨q, hq, hvq⟩ := hclone self.path
  have hd := hto (toStr "user_") "user_" (by decide +kernel)
  have hdec := hts.2.1 user
  have hsz : Std.Isize.max ≤ Std.Usize.max := by
    rcases System.Platform.numBits_eq with h | h <;>
      simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]
  have hl : (Keystore2Verify.ExternalsMore.utf8Bytes
      (Keystore2Verify.ExternalsMore.decimal user.val)).length ≤ Std.Usize.max := by
    have h1 : (utf8Bytes ("user_" ++ Keystore2Verify.ExternalsMore.decimal user.val)).length ≤
        (userDirBytes (view self.path) user).length := by
      unfold userDirBytes pathPush
      split_ifs <;> simp
      omega
    have h2 := utf8Bytes_append' "user_" (Keystore2Verify.ExternalsMore.decimal user.val)
    have h3 := congrArg List.length h2
    simp only [List.length_append] at h3
    change (Keystore2Verify.ExternalsMore.utf8Bytes _).length ≤ _ at h1
    omega
  obtain ⟨t, ht, htv⟩ := hsderef _ hl
  have hp := hpstr "user_" (Keystore2Verify.ExternalsMore.decimal user.val) t htv.symm
  obtain ⟨r, hr, hvr⟩ := hpushS q ("user_" ++ Keystore2Verify.ExternalsMore.decimal user.val)
  refine ⟨r, ?_, by rw [hvr, hvq]; rfl⟩
  unfold make_user_path_name
  simp only [hq, hd, hdec, ht, hp, hr, bind_ok]

private lemma pathPush_len (base s : List Std.U8) : s.length ≤ (pathPush base s).length := by
  unfold pathPush
  split_ifs <;> simp
  omega

private lemma pathPush_len' (base s : List Std.U8) (h : s.head? ≠ some 47#u8) :
    base.length ≤ (pathPush base s).length := by
  unfold pathPush
  simp only [h, ↓reduceIte]
  split_ifs <;> simp

private lemma hszM : Std.Isize.max ≤ Std.Usize.max := by
  rcases System.Platform.numBits_eq with h | h <;>
    simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]

private lemma enc_len (bs : List Std.U8) : bs.length ≤ (encodeAlias bs).length := by
  induction bs with
  | nil => simp [encodeAlias]
  | cons b bs ih =>
    have h : encodeAlias (b :: bs) = encodeByte b ++ encodeAlias bs := by
      simp [encodeAlias]
    rw [h, List.length_append]
    have : 1 ≤ (encodeByte b).length := by
      unfold encodeByte; split_ifs <;> simp
    simp only [List.length_cons]
    omega

private lemma userPath_facts (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max) :
    ∃ q t r, std.path.PathBuf.Insts.CoreCloneClone.clone self.path = ok q ∧
      alloc.string.String.Insts.CoreOpsDerefDerefStr.deref
        (Keystore2Verify.ExternalsMore.decimal user.val) = ok t ∧
      alloc.string.String.push_str "user_" t =
        ok ("user_" ++ Keystore2Verify.ExternalsMore.decimal user.val) ∧
      std.path.PathBuf.push alloc.string.String.Insts.CoreConvertAsRefPath q
        ("user_" ++ Keystore2Verify.ExternalsMore.decimal user.val) = ok r ∧
      view r = userDirBytes (view self.path) user := by
  obtain ⟨hclone, hpushS, -, -, -, hto, hpstr, hsderef, hts⟩ := hps
  obtain ⟨q, hq, hvq⟩ := hclone self.path
  have hsz := hszM
  have hl : (Keystore2Verify.ExternalsMore.utf8Bytes
      (Keystore2Verify.ExternalsMore.decimal user.val)).length ≤ Std.Usize.max := by
    have h1 : (utf8Bytes ("user_" ++ Keystore2Verify.ExternalsMore.decimal user.val)).length ≤
        (userDirBytes (view self.path) user).length := by
      unfold userDirBytes pathPush
      split_ifs <;> simp
      omega
    have h2 := utf8Bytes_append' "user_" (Keystore2Verify.ExternalsMore.decimal user.val)
    have h3 := congrArg List.length h2
    simp only [List.length_append] at h3
    change (Keystore2Verify.ExternalsMore.utf8Bytes _).length ≤ _ at h1
    omega
  obtain ⟨t, ht, htv⟩ := hsderef _ hl
  have hp := hpstr "user_" (Keystore2Verify.ExternalsMore.decimal user.val) t htv.symm
  obtain ⟨r, hr, hvr⟩ := hpushS q ("user_" ++ Keystore2Verify.ExternalsMore.decimal user.val)
  exact ⟨q, t, r, hq, ht, hp, hr, by rw [hvr, hvq]; rfl⟩

private lemma entryTrue_ok (hik : IsKeystoreAliasContract) (self : legacy_blob.LegacyBlobLoader)
    (uid : utils.AppUid) (al : Str)
    (hlog : ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Warn)
    (hk : hasKnownPrefix al.val = true) :
    make_legacy_keystore_entry_filename self uid al = ok none := by
  unfold make_legacy_keystore_entry_filename
  rw [hik al]
  simp only [hk, ↓reduceIte, bind_ok]
  unfold Keystore2Verify.ExternalsMore.LogCallReturnsSpec
    Keystore2Verify.ExternalsMore.LogCallReturnsAssumption at hlog
  rcases hlog with (hl | hl) | hl
  · simp [hl]
  · obtain ⟨h1, lf, h2, h3⟩ := hl
    simp [h1, h2, h3]
  · obtain ⟨h1, ⟨lf, h2, h3⟩, l, h4, h5⟩ := hl
    have hfrom : core.fmt.Arguments.from_str (toStr
        "Known keystore prefixes cannot be used with legacy keystore -> ignoring request.") =
        ok () := rfl
    have h5' := h5 () ()
    simp only [h1, ↓reduceIte, h2, h3, bind_ok, hfrom, h4]
    erw [Std.bind_ok]
    rw [h5', bind_ok]

private lemma entryFalse_ok (hik : IsKeystoreAliasContract)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (user : utils.AndroidUserId) (hk : hasKnownPrefix al.val = false)
    (hps' : PathSpecs pview view) (henc' : EncodeAliasContract)
    (hu' : utils.AppUid.owning_user uid = ok user)
    (hlen' : 2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max) :
    ∃ p, make_legacy_keystore_entry_filename self uid al = ok (some p) ∧
      view p = entryFileBytes (view self.path) user uid al.val := by
  unfold make_legacy_keystore_entry_filename
  rw [hik al]
  have hsz := hszM
  have hs : (utf8Bytes (Keystore2Verify.ExternalsMore.decimal uid.val ++ "_") ++
      encodeAlias al.val).head? ≠ some 47#u8 := decimal_head uid.val "_" _
  have hlenU : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max := by
    have := pathPush_len' (userDirBytes (view self.path) user) _ hs
    unfold entryFileBytes at hlen'
    omega
  have hlenE : (encodeAlias al.val).length ≤
      (entryFileBytes (view self.path) user uid al.val).length := by
    have := pathPush_len (userDirBytes (view self.path) user)
      (utf8Bytes (Keystore2Verify.ExternalsMore.decimal uid.val ++ "_") ++
        encodeAlias al.val)
    unfold entryFileBytes
    simp only [List.length_append] at this ⊢
    omega
  obtain ⟨q, t, path1, hq, ht, hp, hr, hvr⟩ := userPath_facts pview view hps' self user hlenU
  obtain ⟨-, hpushS, -, -, -, hto, hpstr, hsderef, hts⟩ := hps'
  obtain ⟨enc, hen, hencv0⟩ := henc' al (by omega)
  have hencv : Keystore2Verify.ExternalsMore.utf8Bytes enc = encodeAlias al.val := hencv0
  have hd := hto (toStr "user_") "user_" (by decide +kernel)
  have hdecU := hts.2.1 user
  have h4 := hts.2.2.1 uid
  have h5 := hpstr (Keystore2Verify.ExternalsMore.decimal uid.val) "_" (toStr "_")
    (by decide +kernel)
  obtain ⟨s2, hs2, hs2v⟩ := hsderef enc (by
    rw [hencv]; omega)
  have h6 := hpstr (Keystore2Verify.ExternalsMore.decimal uid.val ++ "_") enc s2 hs2v.symm
  obtain ⟨r2, hr2, hvr2⟩ := hpushS path1
    (Keystore2Verify.ExternalsMore.decimal uid.val ++ "_" ++ enc)
  have hfin : Keystore2Verify.ExternalsMore.utf8Bytes
      (Keystore2Verify.ExternalsMore.decimal uid.val ++ "_" ++ enc) =
      utf8Bytes (Keystore2Verify.ExternalsMore.decimal uid.val ++ "_") ++
        encodeAlias al.val := by
    rw [utf8Bytes_append', hencv]
  simp only [hk, Bool.false_eq_true, ↓reduceIte, hq, hu', hen, hd, hdecU, ht, hp, hr, h4, h5,
    hs2, h6, hr2, bind_ok]
  refine ⟨r2, rfl, ?_⟩
  rw [hvr2, hvr]
  unfold entryFileBytes
  exact congrArg _ hfin
private lemma retry_ok {F T : Type}
    (inst : core.ops.function.Fn F Unit (core.result.Result T core.io.error.Error)) (f : F)
    (r : core.result.Result T core.io.error.Error) (hr : inst.call f () = ok r)
    (hk : ∀ e, r = .Err e → ∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted) :
    with_retry_interrupted inst f = ok r := by
  unfold with_retry_interrupted with_retry_interrupted_loop
  rw [loop]
  simp only [with_retry_interrupted_loop.body, hr, bind_ok]
  cases r with
  | Ok v => simp
  | Err e =>
    obtain ⟨k, hek, hne⟩ := hk e rfl
    have hek' : core.io.error.Error.kind e = ok k := hek
    simp only [hek', bind_ok]
    cases k <;> first
      | exact absurd rfl hne
      | simp

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::remove_legacy_keystore_entry`**

boundary(std::fs::remove_file): when the alias does not start with one of the four prefixes of
Keystore 1.0, `owning_user` returns `user` for `uid` and `remove_legacy_keystore_entry` removes the
file `<root>/user_<user>/<uid>_<encoded alias>` (`entryFileBytes`). Its bytes are pinned: the
hypothesis about `fs::remove_file` holds for every path with those bytes. The statement pins the
outcome `rm` of `remove_file` and the outcome `rdir` of `remove_user_dir_if_empty`. Whether the
file is removed is file system state that the model does not represent.
conditional: if the alias starts with one of the four prefixes (`hasKnownPrefix`),
`remove_legacy_keystore_entry` returns `Ok false`; in the Rust source this path logs a warning and
returns before any file is touched. Otherwise:
if the removal fails with an error of the kind `NotFound`, it returns `Ok false`, and if it fails
with an error of a kind other than `NotFound` and `Interrupted`, it returns an error whose root
cause is an `io::Error` (class `other`); in the Rust source these paths do not touch the user
directory;
if the file is removed and the empty-directory step returns `Ok`, it returns `Ok true`; if that
step returns an error `e`, it returns an error with the same root cause, although the file is
already removed; the cause chain of the observed error `e` returns the same root on every walk.
Hypotheses: the contract for `is_keystore_alias`. Only on the path of a known prefix: the
returning-log assumption `ExternalsMore.LogCallReturnsSpec` at the `warn!` of
`make_legacy_keystore_entry_filename` (legacy_blob.rs:924, target `keystore2::legacy_blob`, level
`Warn`): logging at `Warn` is disabled, or `loc` and `log` return for that record. Only on the
other path: the path is built by the external
functions of `PathSpecs` with the contract for `encode_alias`, and twice its bytes are at most
`isize::MAX` bytes (idealisation I5); the outcome of `owning_user`; the outcome `rm` of
`fs::remove_file`. On an error of `remove_file`: its kind, not `Interrupted` (so the retry loop does
not repeat the call), and for a kind other than `NotFound` the `context` assumption for an
`io::Error`, the message assumptions and the premise `IoRootSpec rootIo`: the `io::Error` `e` is
returned by a `std::fs` call (`IoFromFs`, which the statement obtains from its hypothesis about that
call), so it has no source and its root cause is itself, of class `other`. When the file is removed:
the outcome `rdir` of `remove_user_dir_if_empty`, the string-context assumption, the assumption
about `format`, and `walks e` for an error `e` of that step.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:839.
Intent: the doc comment of `make_legacy_keystore_entry_filename` (legacy_blob.rs:918-920: "Legacy
blob file names must not use known keystore prefixes").
Intent: the doc comment legacy_blob.rs:832 ("Remove a legacy keystore entry by the name alias with
owner uid") and the caller legacykeystore/lib.rs:528-533, which deletes the entry after importing
it.
Intent: the code legacy_blob.rs:846-848 (the error of the clean-up is returned with a context) and
the doc comment of `remove_keystore_entry` (legacy_blob.rs:1099-1100), which counts the removal
of the user directory as part of the deletion.
Intent: the result type of `remove_legacy_keystore_entry` (legacy_blob.rs:833: `true` when an
entry was removed) and the code 840-842 (`NotFound` gives `Ok(false)`).
Intent: the Binder conversion at error.rs:277-288: an I/O failure from the OS is not a keystore2
error and reaches the caller as `SYSTEM_ERROR`. -/
@[step]
theorem remove_legacy_keystore_entry_spec (hik : IsKeystoreAliasContract)
    (self : legacy_blob.LegacyBlobLoader) (uid : utils.AppUid) (al : Str)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (user : utils.AndroidUserId) (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (walks : anyhow.Error → Prop) (rm : core.result.Result Unit IoError)
    (rdir : core.result.Result Unit anyhow.Error)
    (hlog : hasKnownPrefix al.val = true →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Warn)
    (hpath : hasKnownPrefix al.val = false → LegacyEntryPathContract pview view self uid al user)
    (hrm : hasKnownPrefix al.val = false →
      ∀ q, pview q = entryFileBytes (view self.path) user uid al.val → removeFileCall q = ok rm)
    (hcalls : hasKnownPrefix al.val = false →
      LegacyEntryRemovalContract self user root rootIo walks rm rdir) :
    remove_legacy_keystore_entry self uid al
      ⦃ (result : core.result.Result Bool anyhow.Error) =>
      (hasKnownPrefix al.val = true → result = .Ok false) ∧
      (hasKnownPrefix al.val = false →
        (∀ e, rm = .Err e → ioErrorKind e = ok ioNotFound → result = .Ok false) ∧
        (∀ e k, rm = .Err e → ioErrorKind e = ok k → k ≠ ioNotFound →
          ∃ e', result = .Err e' ∧ root e' = ErrRoot.other) ∧
        (rm = .Ok () → rdir = .Ok () → result = .Ok true) ∧
        (rm = .Ok () → ∀ e, rdir = .Err e → ∃ e', result = .Err e' ∧ root e' = root e)) ⦄ := by
  unfold remove_legacy_keystore_entry
  cases hk : hasKnownPrefix al.val
  · obtain ⟨hps, henc, hu, hlen⟩ := hpath hk
    obtain ⟨p, hp, hvp⟩ := entryFalse_ok hik pview view self uid al user hk hps henc hu hlen
    simp only [hp, bind_ok]
    have has := hps.2.2.2.2.1
    obtain ⟨pp, hpp, hvpp⟩ := has p
    have hrm' := hrm hk pp (by rw [hvpp, hvp])
    have hcall : remove_legacy_keystore_entry.closure.Insts.CoreOpsFunctionFnTupleResultTupleError.call
        p () = ok rm := by
      unfold remove_legacy_keystore_entry.closure.Insts.CoreOpsFunctionFnTupleResultTupleError.call
      simp only [hpp, bind_ok]
      exact hrm'
    obtain ⟨hc1, hc2⟩ := hcalls hk
    have hret := retry_ok
      remove_legacy_keystore_entry.closure.Insts.CoreOpsFunctionFnTupleResultTupleError p rm hcall
      (fun e he => by
        obtain ⟨k, hek, hne, -⟩ := hc1 e he
        exact ⟨k, hek, hne⟩)
    simp only [hret, bind_ok]
    cases rm with
    | Ok u =>
      cases u
      obtain ⟨hrd, hfmt, hwc, hwalk⟩ := hc2 rfl
      obtain ⟨s, hs⟩ := hfmt ()
      have hfa : core.fmt.rt.Argument.new_debug utils.AndroidUserId.Insts.CoreFmtDebug user =
          ok () := rfl
      simp only [hu, hrd, hfa, bind_ok]
      erw [Std.bind_ok]
      simp only [core.fmt.Arguments.new]
      erw [Std.bind_ok]
      simp only [hs, core.hint.must_use, bind_ok]
      cases rdir with
      | Ok v =>
        have hc := hwc.1 (Or.inl rfl) v s
        simp [hc, core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.WP.spec_ok]
      | Err x =>
        obtain ⟨e, he, hroot⟩ := hwc.2 x s (hwalk x rfl)
        simp [he, core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, Aeneas.Std.WP.spec_ok, hroot]
    | Err e =>
      obtain ⟨k, hek, hne, hrest⟩ := hc1 e rfl
      have hek' : core.io.error.Error.kind e = ok k := hek
      simp only [hek', bind_ok]
      by_cases hnf : k = ioNotFound
      · have hnf' : k = core.io.error.ErrorKind.NotFound := hnf
        subst hnf'
        simp only [Aeneas.Std.WP.spec_ok]
        refine ⟨by simp, fun _ => ⟨fun _ _ _ => trivial, ?_, by simp, by simp⟩⟩
        intro e1 k' he h1 hk'
        cases he
        simp only [hek, Std.Result.ok.injEq] at h1
        subst h1
        exact absurd rfl hk'
      · obtain ⟨hm, hio, hroot⟩ := hrest hnf
        obtain ⟨a, ha⟩ := hm.2 (toStr "keystore2/src/legacy_blob.rs:842")
        obtain ⟨s, hs⟩ := hm.1 a
        have hfs : ExternalsMore.IoFromFs e :=
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hrm'⟩))))))
        obtain ⟨e', he', hroot'⟩ := hio.2 e s hfs
        have hrootO : root e' = ErrRoot.other := hroot'.trans (hroot e hfs).2
        cases k <;> first
          | exact absurd rfl hne
          | exact absurd rfl hnf
          | (simp [ha, hs, core.hint.must_use, he', hek, hnf, hrootO])
  · rw [entryTrue_ok hik self uid al (hlog hk) hk]
    simp [Aeneas.Std.WP.spec_ok]

end keystore2.legacy_blob.LegacyBlobLoader
