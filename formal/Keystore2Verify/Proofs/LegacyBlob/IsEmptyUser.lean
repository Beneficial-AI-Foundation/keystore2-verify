import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.LegacyBlob.WithRetryInterrupted

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::is_empty_user`

`is_empty_user` returns whether the directory of a user has no entry. A user whose directory does
not exist is empty, and an error of the directory read is returned.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError renaming
  next → readDirNextFn
open std.path.Path renaming is_dir → pathIsDir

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

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::is_empty_user`**

boundary(std::path::Path::is_dir, std::path::Path::read_dir): `is_empty_user` tests and reads the
directory `<root>/user_<user>`, the user in decimal (`userDirBytes`). Its bytes are pinned: a
hypothesis about a file system call holds for every path with those bytes. The statement pins the
outcome `b` of `is_dir`, the outcome `rd` of `read_dir` and the first result of `next`; whether a
directory exists and its entries are file system state that the model does not represent.
dropped effect: the directory handle `dir'` and the entry read from it are dropped, which closes
the directory (`closedir`); the drop of a directory handle asserts that `closedir` succeeds and can
panic. The translation has no function for this drop: idealisation I1 erases `Drop::drop`, so no
extracted call stands for it, and the premise `dropsDir dir'` is a drop-normality assumption that
the caller supplies at the Rust boundary; nothing is said of a run where the drop panics. It is
kept as in S1, so that the S1 statements follow from this one.
conditional: if that path is not a directory (`b` is `false`), `is_empty_user` returns `Ok true`;
in the Rust source this path returns before the directory is read. If it is a directory and
reading it returns `dir`, `is_empty_user` returns `Ok true` exactly when the first call of `next`
on `dir` returns `none`; an entry that is an `Err` counts as an entry. If reading it returns the
error `e`, whose kind is not `Interrupted`, `is_empty_user` returns an error whose root cause is an
`io::Error` (class `other`); no call of `next` is made.
Hypotheses: the outcome of `is_dir`; the paths are built by the external functions of `PathSpecs`,
and twice the bytes of the directory are at most `isize::MAX` bytes (idealisation I5). Only when
the path is a directory: the message assumptions, the `context` assumption for an `io::Error`,
and the outcome `rd` of `read_dir` (`hrd`), with, when `rd` is `Ok dir`, the first result of
`next` and the drop of the handle, and, when `rd` is `Err e`, the kind of `e` and the premise
`IoRootSpec rootIo`: the `io::Error` `e` is returned by a `std::fs` call (`IoFromFs`, which the
statement obtains from its hypothesis about that call), so it has no source and its root cause is
itself, of class `other`.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:994.
Intent: the doc comment of `is_empty_user` (legacy_blob.rs:986-987: the user is empty when there
is no entry under `user_<user>`) and its caller `remove_super_key` (legacy_blob.rs:1344-1346).
Intent: the doc comment of `is_empty_user` (legacy_blob.rs:986-987: the user is empty when the
directory has no entry).
Intent: the Binder conversion at error.rs:277-288: an I/O failure from the OS is not a keystore2
error and reaches the caller as `SYSTEM_ERROR`. -/
@[step]
theorem is_empty_user_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (b : Bool) (hdir : ∀ p, pview p = userDirBytes (view self.path) user → pathIsDir p = ok b)
    (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (dropsDir : std.fs.ReadDir → Prop)
    (hmsg : b = true → MessageSpecs)
    (hctx : b = true → IoErrCtxSpec rootIo root std.fs.ReadDir)
    (hrd : b = true → ∃ rd,
      (∀ p, pview p = userDirBytes (view self.path) user → pathReadDirCall p = ok rd) ∧
      (∀ dir, rd = .Ok dir → ∃ o dir', readDirNextFn dir = ok (o, dir') ∧ dropsDir dir') ∧
      (∀ e, rd = .Err e →
        (∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted) ∧ ExternalsMore.IoRootSpec rootIo)) :
    is_empty_user self user ⦃ (result : core.result.Result Bool anyhow.Error) =>
      match result with
      | .Ok v => (b = false ∧ v = true) ∨
          (b = true ∧ ∀ rd,
            (∀ p, pview p = userDirBytes (view self.path) user → pathReadDirCall p = ok rd) →
            ∃ dir, rd = .Ok dir ∧ ∀ o dir', readDirNextFn dir = ok (o, dir') → v = o.isNone)
      | .Err e' => b = true ∧ root e' = ErrRoot.other ∧ ∀ rd,
          (∀ p, pview p = userDirBytes (view self.path) user → pathReadDirCall p = ok rd) →
          ∃ e, rd = .Err e ⦄ := by
  obtain ⟨q, t, r, hq, ht, hp, hr, hvr⟩ := userPath_facts pview view hps self user hlen
  obtain ⟨-, -, -, hderef, has, hto, -, -, hts⟩ := id hps
  have hd := hto (toStr "user_") "user_" (by decide +kernel)
  have hdec := hts.2.1 user
  obtain ⟨p, hpp, hvpp⟩ := has r
  have hb := hdir p (by rw [hvpp, hvr])
  unfold is_empty_user
  simp only [hq, hd, hdec, ht, hp, hr, hpp, hb, bind_ok]
  cases b
  · simp [Aeneas.Std.WP.spec_ok]
  · simp only [↓reduceIte]
    obtain ⟨rd, hrd1, hrd2, hrd3⟩ := hrd rfl
    have hmsg' := hmsg rfl
    have hctx' := hctx rfl
    obtain ⟨pp2, hpp2, hvpp2⟩ := hderef r
    have hrc := hrd1 pp2 (by rw [hvpp2, hvr])
    have hcall : is_empty_user.closure.Insts.CoreOpsFunctionFnTupleResultReadDirError.call r ()
        = ok rd := by
      unfold is_empty_user.closure.Insts.CoreOpsFunctionFnTupleResultReadDirError.call
      simp only [hpp2, bind_ok]
      exact hrc
    have hret := retry_ok is_empty_user.closure.Insts.CoreOpsFunctionFnTupleResultReadDirError r rd
      hcall (fun e he => (hrd3 e he).1)
    obtain ⟨a, ha⟩ := hmsg'.2 (toStr "keystore2/src/legacy_blob.rs:995: Failed to open legacy user dir.")
    obtain ⟨s, hs⟩ := hmsg'.1 a
    simp only [hret, ha, hs, core.hint.must_use, bind_ok]
    cases rd with
    | Ok dir =>
      have hc := hctx'.1 ExternalsMore.DropSafe.string dir s
      obtain ⟨o, dir', hnext, -⟩ := hrd2 dir rfl
      simp only [hc, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, hnext]
      refine (Aeneas.Std.WP.spec_ok _).2 ?_
      refine Or.inr ⟨trivial, fun rd' hrd' => ⟨dir, ?_, ?_⟩⟩
      · have h2 := hrd' pp2 (by rw [hvpp2, hvr])
        rw [hrc] at h2
        simpa using h2.symm
      · intro o' dir'' hn
        rw [hnext] at hn
        simp only [Std.Result.ok.injEq, Prod.mk.injEq] at hn
        rw [hn.1]
        rfl
    | Err e =>
      have hfs : ExternalsMore.IoFromFs e :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨pp2, hrc⟩))))
      obtain ⟨e', he', hroot'⟩ := hctx'.2 e s hfs
      have hrootO : root e' = ErrRoot.other := hroot'.trans ((hrd3 e rfl).2 e hfs).2
      simp only [he', bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Aeneas.Std.bind_tc_ok]
      rw [Aeneas.Std.WP.spec_ok]
      refine ⟨trivial, hrootO, fun rd' hrd' => ⟨e, ?_⟩⟩
      have h2 := hrd' pp2 (by rw [hvpp2, hvr])
      rw [hrc] at h2
      simpa using h2.symm

end keystore2.legacy_blob.LegacyBlobLoader
