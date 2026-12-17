import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.LegacyBlob.MakeUserPathName
import Keystore2Verify.Proofs.LegacyBlob.WithRetryInterrupted

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::list_user`

`list_user` lists the names of the entries in the directory of a user. A user without a directory
has no entries, an entry whose name is not valid UTF-8 is skipped, and a failure of the directory
read or of the read of an entry is an error.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.LegacyBlob
open std.fs.ReadDir.Insts renaming
  CoreIterTraitsIteratorIteratorResultDirEntryError.next → readDirNext

private lemma utf8Bytes_append' (a b : String) :
    Keystore2Verify.ExternalsMore.utf8Bytes (a ++ b) =
      Keystore2Verify.ExternalsMore.utf8Bytes a ++ Keystore2Verify.ExternalsMore.utf8Bytes b := by
  unfold Keystore2Verify.ExternalsMore.utf8Bytes
  simp [String.toByteArray_append]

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

private lemma retry_ok {F T : Type}
    (inst : core.ops.function.Fn F Unit (core.result.Result T core.io.error.Error)) (f : F)
    (r : core.result.Result T core.io.error.Error)
    (hr : inst.call f () = ok r)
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

private lemma userDirTerminalStep_unique
    {dirLast1 dirLast2 dirEnd1 dirEnd2 : std.fs.ReadDir}
    {last1 last2 : Option (core.result.Result std.fs.DirEntry IoError)}
    (pre1 : List std.fs.DirEntry) :
    ∀ (dir : std.fs.ReadDir) (pre2 : List std.fs.DirEntry),
      UserDirTerminalStep dir pre1 dirLast1 last1 dirEnd1 →
      UserDirTerminalStep dir pre2 dirLast2 last2 dirEnd2 →
      pre1 = pre2 ∧ last1 = last2 := by
  induction pre1 with
  | nil =>
    intro dir pre2 h1 h2
    rcases h1 with ⟨hp1, hl1, hne1⟩
    rcases h2 with ⟨hp2, hl2, hne2⟩
    simp only [List.map_nil, NextPrefix] at hp1
    subst hp1
    cases pre2 with
    | nil =>
      simp only [List.map_nil, NextPrefix] at hp2
      subst hp2
      rw [hl1] at hl2
      exact ⟨rfl, (by simpa using hl2 : last1 = last2 ∧ _).1⟩
    | cons d rest =>
      obtain ⟨it1, hnext, _⟩ := hp2
      rw [hl1] at hnext
      have hlast : last1 = some (.Ok d) :=
        (by simpa [okEntry] using hnext : last1 = some (.Ok d) ∧ _).1
      exact absurd hlast (hne1 d)
  | cons d1 rest1 ih =>
    intro dir pre2 h1 h2
    rcases h1 with ⟨⟨it1, hnext1, hp1⟩, hl1, hne1⟩
    rcases h2 with ⟨hp2, hl2, hne2⟩
    cases pre2 with
    | nil =>
      simp only [List.map_nil, NextPrefix] at hp2
      subst hp2
      rw [hnext1] at hl2
      have hlast : last2 = some (.Ok d1) :=
        (by simpa [okEntry] using hl2.symm : last2 = some (.Ok d1) ∧ _).1
      exact absurd hlast (hne2 d1)
    | cons d2 rest2 =>
      obtain ⟨it2, hnext2, hp2'⟩ := hp2
      rw [hnext1] at hnext2
      have heq : d1 = d2 ∧ it1 = it2 := by simpa [okEntry] using hnext2
      rcases heq with ⟨rfl, rfl⟩
      obtain ⟨hrest, hlast⟩ := ih it1 rest2 ⟨hp1, hl1, hne1⟩ ⟨hp2', hl2, hne2⟩
      exact ⟨by rw [hrest], hlast⟩

private lemma list_user_loop_run
    (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (osBytes : std.ffi.os_str.OsStr → List Std.U8)
    (nm : std.fs.DirEntry → Option Str)
    (hts : ExternalsMore.ToStringSpec)
    (dirLast dirEnd : std.fs.ReadDir)
    (last : Option (core.result.Result std.fs.DirEntry IoError))
    (hlast : readDirNext dirLast = ok (last, dirEnd))
    (hlast_cases : last = none ∨ ∃ e, last = some (.Err e) ∧ ExternalsMore.IoRootSpec rootIo)
    (pre : List std.fs.DirEntry) :
    ∀ (dir : std.fs.ReadDir) (acc : alloc.vec.Vec String),
      NextPrefix readDirNext dir (pre.map okEntry) dirLast →
      (pre ≠ [] ∨ last ≠ none → MessageSpecs ∧ IoErrCtxSpec rootIo root std.fs.DirEntry) →
      (pre ≠ [] → OsStrToStrSpec osBytes) →
      (∀ d ∈ pre, FileNameIs d (nm d)) →
      (pre.filterMap nm ≠ [] → acc.val.length + (pre.filterMap nm).length ≤ Std.Usize.max) →
      list_user_loop dir acc ⦃ (res : core.result.Result (alloc.vec.Vec String) anyhow.Error) =>
        (last = none → ∃ v, res = .Ok v ∧
          v.val.map utf8Bytes = acc.val.map utf8Bytes ++ (pre.filterMap nm).map (·.val)) ∧
        (∀ e, last = some (.Err e) → ∃ e', res = .Err e' ∧ root e' = ErrRoot.other) ⦄ := by
  induction pre with
  | nil =>
    intro dir acc hpre hmsg_ctx _ _ _
    simp only [List.map_nil, NextPrefix] at hpre
    subst hpre
    rcases hlast_cases with rfl | ⟨e, rfl, hioroot⟩
    · have hbody : list_user_loop.body dirLast acc = ok (ControlFlow.done (core.result.Result.Ok acc)) := by
        unfold list_user_loop.body
        rw [hlast]; erw [Std.bind_ok]; rfl
      have hloop : list_user_loop dirLast acc = ok (core.result.Result.Ok acc) := by
        unfold list_user_loop
        rw [loop]; dsimp only; rw [hbody]; erw [Std.bind_ok]
      exact Keystore2Verify.SpecStyle.spec_of_ok hloop
        ⟨fun _ => ⟨acc, rfl, by simp⟩, fun _ h => (by cases h)⟩
    · obtain ⟨⟨hfmt, hfrom⟩, hioctx⟩ := hmsg_ctx (Or.inr (by simp))
      obtain ⟨a, ha⟩ := hfrom (toStr
        "keystore2/src/legacy_blob.rs:1027: Trying to access dir entry")
      obtain ⟨s, hs⟩ := hfmt a
      have hs1 : core.hint.must_use s = ok s := rfl
      have hfromfs : ExternalsMore.IoFromFs e :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dirLast, dirEnd, hlast⟩)))))
      obtain ⟨e', hc, hroot_e'⟩ := hioctx.2 e s hfromfs
      have hroot_io : rootIo e = ErrRoot.other := (hioroot e hfromfs).2
      have hbody : list_user_loop.body dirLast acc = ok (ControlFlow.done (core.result.Result.Err e')) := by
        unfold list_user_loop.body
        simp only [hlast, bind_ok, uncurry_apply_pair]
        rw [ha]; erw [Std.bind_ok]; rw [hs]; erw [Std.bind_ok]; rw [hs1]; erw [Std.bind_ok]
        rw [hc]; erw [Std.bind_ok]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        simp
      have hloop : list_user_loop dirLast acc = ok (core.result.Result.Err e') := by
        unfold list_user_loop
        rw [loop]; dsimp only; rw [hbody]; erw [Std.bind_ok]
      exact Keystore2Verify.SpecStyle.spec_of_ok hloop
        ⟨fun h => (by cases h), fun _ _ => ⟨e', rfl, by rw [hroot_e', hroot_io]⟩⟩
  | cons d rest ih =>
    intro dir acc ⟨dir1, hnext, hpre'⟩ hmsg_ctx hos hfn hcap
    obtain ⟨⟨hfmt, hfrom⟩, hioctx⟩ := hmsg_ctx (Or.inl (by simp))
    have hos' : OsStrToStrSpec osBytes := hos (by simp)
    obtain ⟨os, os', hfname, hosderef, hostostr⟩ := hfn d (by simp)
    obtain ⟨a, ha⟩ := hfrom (toStr
      "keystore2/src/legacy_blob.rs:1027: Trying to access dir entry")
    obtain ⟨s, hs⟩ := hfmt a
    have hs1 : core.hint.must_use s = ok s := rfl
    have hc := hioctx.1 ExternalsMore.DropSafe.string d s
    cases hnm : nm d with
    | none =>
      have hbody : list_user_loop.body dir acc = ok (ControlFlow.cont (dir1, acc)) := by
        unfold list_user_loop.body
        simp only [hnext, bind_ok, okEntry, uncurry_apply_pair]
        rw [ha]; erw [Std.bind_ok]; rw [hs]; erw [Std.bind_ok]; rw [hs1]; erw [Std.bind_ok]
        rw [hc]; erw [Std.bind_ok]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        rw [hfname]; erw [Std.bind_ok]; rw [hosderef]; erw [Std.bind_ok]
        rw [hostostr, hnm]; erw [Std.bind_ok]
      have hstep : list_user_loop dir acc = list_user_loop dir1 acc := by
        unfold list_user_loop
        conv_lhs => rw [loop]
        dsimp only; rw [hbody]; erw [Std.bind_ok]
      rw [hstep]
      have hfm : (d :: rest).filterMap nm = rest.filterMap nm := by simp [hnm]
      rw [hfm]
      exact ih dir1 acc hpre'
        (fun _ => ⟨⟨hfmt, hfrom⟩, hioctx⟩) (fun _ => hos')
        (fun d' hd' => hfn d' (by simp [hd']))
        (fun hne => by rw [← hfm]; exact hcap (by rwa [hfm]))
    | some f =>
      have hf_bytes : f.val = osBytes os' := (hos' os').2.2 f (by simpa [hnm] using hostostr)
      have hvalid : ValidUtf8 (osBytes os') := by
        by_contra hnvalid
        have hnone := (hos' os').2.1 hnvalid
        rw [hnone] at hostostr
        simp [hnm] at hostostr
      obtain ⟨str, hstr_bytes⟩ := hvalid
      have hstr_eq : utf8Bytes str = f.val := by rw [hstr_bytes, hf_bytes]
      have htostr : alloc.string.ToString.Blanket.to_string Str.Insts.CoreFmtDisplay f = ok str :=
        hts.1 f str hstr_eq
      have hfm : (d :: rest).filterMap nm = f :: rest.filterMap nm := by simp [hnm]
      have hcap' : acc.val.length + (f :: rest.filterMap nm).length ≤ Std.Usize.max := by
        rw [← hfm]; exact hcap (by simp [hfm])
      have hpush_bound : acc.length < Std.Usize.max := by
        have : acc.length = acc.val.length := rfl
        simp only [List.length_cons] at hcap'
        omega
      obtain ⟨acc1, hpush, hacc1_val⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
        (alloc.vec.Vec.push_spec acc str hpush_bound)
      have hbody : list_user_loop.body dir acc = ok (ControlFlow.cont (dir1, acc1)) := by
        unfold list_user_loop.body
        simp only [hnext, bind_ok, okEntry, uncurry_apply_pair]
        rw [ha]; erw [Std.bind_ok]; rw [hs]; erw [Std.bind_ok]; rw [hs1]; erw [Std.bind_ok]
        rw [hc]; erw [Std.bind_ok]
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
        rw [hfname]; erw [Std.bind_ok]; rw [hosderef]; erw [Std.bind_ok]
        rw [hostostr, hnm]; erw [Std.bind_ok]; dsimp only
        rw [htostr]; erw [Std.bind_ok]; rw [hpush]; erw [Std.bind_ok]
      have hstep : list_user_loop dir acc = list_user_loop dir1 acc1 := by
        unfold list_user_loop
        conv_lhs => rw [loop]
        dsimp only; rw [hbody]; erw [Std.bind_ok]
      rw [hstep]
      have hres := ih dir1 acc1 hpre'
        (fun _ => ⟨⟨hfmt, hfrom⟩, hioctx⟩) (fun _ => hos')
        (fun d' hd' => hfn d' (by simp [hd']))
        (fun _ => by
          rw [hacc1_val]
          simp only [List.length_append, List.length_cons, List.length_nil] at hcap' ⊢
          omega)
      obtain ⟨res, hloop_eq, hok, herr⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hres
      refine Keystore2Verify.SpecStyle.spec_of_ok hloop_eq ⟨fun hl => ?_, herr⟩
      obtain ⟨v, hv_eq, hv_map⟩ := hok hl
      refine ⟨v, hv_eq, ?_⟩
      rw [hv_map, hacc1_val, hfm]
      simp [hstr_eq]

private lemma list_user_err_arm (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (path : std.path.PathBuf) (e : IoError)
    (hfromfs : ExternalsMore.IoFromFs e)
    (hfmt : AllocFmtFormatSpec)
    (hioctx : IoErrCtxSpec rootIo root (alloc.vec.Vec String))
    (hioroot : ExternalsMore.IoRootSpec rootIo)
    (arr : Std.Array Std.U8 75#usize) :
    (do
      let a ← core.fmt.rt.Argument.new_debug std.path.PathBuf.Insts.CoreFmtDebug path
      let a1 ← core.fmt.Arguments.new arr (Array.make 1#usize [a])
      let s ← alloc.fmt.format a1
      let s1 ← core.hint.must_use s
      core.result.Result.Insts.AnyhowContext.context
        (anyhow.context.ext.StdError.Blanket core.io.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay (core.result.Result.Err e) s1)
      ⦃ (result : core.result.Result (alloc.vec.Vec String) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = ErrRoot.other ⦄ := by
  have hnd : core.fmt.rt.Argument.new_debug std.path.PathBuf.Insts.CoreFmtDebug path =
      ok (() : core.fmt.rt.Argument) := rfl
  have han : ∀ (a : Std.Array core.fmt.rt.Argument 1#usize),
      core.fmt.Arguments.new arr a = ok (() : core.fmt.Arguments) := fun _ => rfl
  obtain ⟨s, hs⟩ := hfmt ()
  have hs1 : core.hint.must_use s = ok s := rfl
  obtain ⟨e', hc, hroot_e'⟩ := hioctx.2 e s hfromfs
  have hroot_io : rootIo e = ErrRoot.other := (hioroot e hfromfs).2
  rw [hnd]; erw [Std.bind_ok]; rw [han]; erw [Std.bind_ok]
  rw [hs]; erw [Std.bind_ok]; rw [hs1]; erw [Std.bind_ok]
  exact Keystore2Verify.SpecStyle.spec_of_ok hc ⟨e', rfl, by rw [hroot_e', hroot_io]⟩

/-- **Spec theorem for `keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::list_user`**

boundary(std::fs::read_dir): `list_user` reads the directory `<root>/user_<user>`
(`userDirBytes`, built by `make_user_path_name`). Its bytes are pinned: the hypothesis about
`fs::read_dir` holds for every path with those bytes. The statement pins the outcome `rd` of
`read_dir` and the results of `next` up to the first item that is not an entry; the entries of a
directory are file system state that the model does not represent.
dropped effect: the directory handle is dropped when the loop ends, at its end or at an error,
which closes the directory (`closedir`); the drop asserts that `closedir` succeeds and can panic.
The translation has no function for this drop: idealisation I1 erases `Drop::drop`, so no
extracted call stands for it, and the premise `dropsDir dirEnd` is a drop-normality assumption
that the caller supplies at the Rust boundary. It is kept as in S1, so that the S1 statements
follow from this one.
conditional: if reading the directory returns `Ok dir` and its entries `pre` (none of them an
error) are followed by the end, `list_user` returns the names of the entries, in the order of
`next`, without the entries whose name is not valid UTF-8. `nm d` is the name that the calls on the
entry `d` return, `none` for a name that is not valid UTF-8. If the entries `pre` are followed by
an entry that is an error `e`, `list_user` returns an error whose root cause is an `io::Error`
(class `other`); the names read before the error are dropped, the function returns at the error,
so the iterator is not called again and nothing is assumed about what it would yield. If reading
the directory returns an error of the kind `NotFound`, `list_user` returns `Ok` of the empty list;
for an error of a kind other than `NotFound` and `Interrupted`, it returns an error whose root
cause is an `io::Error` (class `other`).
Hypotheses: the paths are built by the external functions of `PathSpecs`, and twice the bytes of
the directory are at most `isize::MAX` bytes (idealisation I5); the outcome `rd` of `fs::read_dir`
(`hrd`). When `rd` is an error: its kind, not `Interrupted`; for the kind `NotFound` the assumption
about `default` of a vector of strings; for another kind the assumption about `format`, the
`context` assumption for an `io::Error` and the premise `IoRootSpec rootIo`. When `rd` is `Ok dir`:
first the results of `next` (`NextPrefix` for the entries `pre`, then `last`, which is the end or
an error, from `dirLast`) and the drop of the handle; then, only when there is an item (`pre` is not
empty or `last` is an error), the message assumptions and the `context` assumption for an
`io::Error` that each item reaches; only when `pre` is not empty, the assumption about
`OsStr::to_str`; the calls that give the name of each entry of `pre`; only when some name is kept
(valid UTF-8), that the vector of names fits: it grows by doubling from 4 elements of `sz` bytes
each, and above `isize::MAX` bytes Rust panics with a capacity overflow (idealisation I5); at an
error entry, the premise `IoRootSpec rootIo`. The assumption about `to_string` of a `&str` is part
of `PathSpecs`.
Premise `IoRootSpec rootIo`: the `io::Error` `e` is returned by a `std::fs` call (`IoFromFs`,
which the statement obtains from its hypothesis about that call), so it has no source and its
root cause is itself, of class `other`.
The assumption about `OsStr::to_str` is exact for the bytes `osBytes` of a file name: a valid UTF-8
name is kept with its bytes and any other name gives `None`.
Domain: first attempts that are final (`CallReturns`, idealisation I4); call site:
legacy_blob.rs:1015.
Intent: doc comment legacy_blob.rs:1011-1012 (all entries of the user, the unchanged file names).
Intent: the Binder conversion at error.rs:277-288: a failure to read a directory entry is not a
keystore2 error and reaches the caller as `SYSTEM_ERROR`.
Intent: the test `list_non_existing_user` (legacy_blob/tests.rs:617-624): a user without a
directory has no entries.
Intent: the Binder conversion at error.rs:277-288: an I/O failure from the OS is not a keystore2
error and reaches the caller as `SYSTEM_ERROR`. -/
@[step]
theorem list_user_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (hlen : 2 * (userDirBytes (view self.path) user).length ≤ Std.Isize.max)
    (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (osBytes : std.ffi.os_str.OsStr → List Std.U8) (dropsDir : std.fs.ReadDir → Prop)
    (nm : std.fs.DirEntry → Option Str) (sz : Std.Usize)
    (hrd : ∃ rd, ReadsUserDirectory pview view self user rd ∧
      UserDirListingContract root rootIo osBytes dropsDir nm sz rd) :
    list_user self user ⦃ (result : core.result.Result (alloc.vec.Vec String) anyhow.Error) =>
      match result with
      | .Ok v => ∀ rd, ReadsUserDirectory pview view self user rd → UserDirListed nm rd v
      | .Err e' => root e' = ErrRoot.other ∧
          ∀ rd, ReadsUserDirectory pview view self user rd → UserDirListingFailed rd ⦄ := by
  obtain ⟨path, hpath, hvpath⟩ := userPath_ok pview view hps self user hlen
  obtain ⟨q, hq, hvq⟩ := hps.2.2.2.2.1 path
  have hq_bytes : pview q = userDirBytes (view self.path) user := by rw [hvq, hvpath]
  obtain ⟨rd, hrd_call, hcontract⟩ := hrd
  have hrd_q : readDirCall q = ok rd := hrd_call q hq_bytes
  have hrd_uniq : ∀ rd', ReadsUserDirectory pview view self user rd' → rd' = rd := by
    intro rd' h'
    have h1 := h' q hq_bytes
    rw [hrd_q] at h1
    simpa using h1.symm
  have hcall :
      legacy_blob.LegacyBlobLoader.list_user.closure.Insts.CoreOpsFunctionFnTupleResultReadDirError.call
        path () = ok rd := by
    unfold legacy_blob.LegacyBlobLoader.list_user.closure.Insts.CoreOpsFunctionFnTupleResultReadDirError.call
    rw [hq]; erw [Std.bind_ok]
    exact hrd_q
  have hretry :
      with_retry_interrupted
        legacy_blob.LegacyBlobLoader.list_user.closure.Insts.CoreOpsFunctionFnTupleResultReadDirError
        path = ok rd := by
    refine retry_ok _ path rd hcall ?_
    intro e he
    obtain ⟨k, hk, hne, _, _⟩ := hcontract.1 e he
    exact ⟨k, hk, hne⟩
  unfold list_user
  rw [hpath]; erw [Std.bind_ok]; rw [hretry]; erw [Std.bind_ok]
  cases rd with
  | Err e =>
    dsimp only
    obtain ⟨k, hk, _, hnf, hoth⟩ := hcontract.1 e rfl
    have hk' : core.io.error.Error.kind e = ok k := hk
    rw [hk']; erw [Std.bind_ok]
    by_cases hknf : k = ioNotFound
    · subst hknf
      obtain ⟨v, hv_eq, hv_empty⟩ := hnf rfl
      have hv_eq' : alloc.vec.Vec.Insts.CoreDefaultDefault.default String = ok v := hv_eq
      rw [hv_eq']; erw [Std.bind_ok]
      refine Keystore2Verify.SpecStyle.spec_of_ok rfl ?_
      intro rd' hrd'
      rw [hrd_uniq rd' hrd']
      exact Or.inl ⟨e, rfl, hk, hv_empty⟩
    · obtain ⟨hfmt, hioctx, hioroot⟩ := hoth hknf
      have hfromfs : ExternalsMore.IoFromFs e :=
        Or.inr (Or.inr (Or.inr (Or.inl ⟨std.path.Path, _, q, hrd_q⟩)))
      cases k <;> first
        | exact absurd rfl hknf
        | (obtain ⟨res, hres, e', rfl, hroot'⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
             (list_user_err_arm root rootIo path e hfromfs hfmt hioctx hioroot _)
           refine Keystore2Verify.SpecStyle.spec_of_ok hres ⟨hroot', fun rd' hrd' => ?_⟩
           rw [hrd_uniq rd' hrd']
           exact Or.inl ⟨e, _, rfl, hk, hknf⟩)
  | Ok dir =>
    obtain ⟨pre, dirLast, last, dirEnd, hpre, hlast, _, hlast_cases, hmsg_ctx, hos, hfn, hcap⟩ :=
      hcontract.2 dir rfl
    have hsz : Std.Isize.max ≤ Std.Usize.max := by
      rcases System.Platform.numBits_eq with h | h <;>
        simp [Isize.max, Usize.max, Isize.numBits, Usize.numBits, h]
    have hcap_len : pre.filterMap nm ≠ [] →
        (alloc.vec.Vec.new String).val.length + (pre.filterMap nm).length ≤ Std.Usize.max := by
      intro hne
      obtain ⟨_, hsz_pos, hbound⟩ := hcap hne
      have h1 : (pre.filterMap nm).length ≤ max 4 (2 * (pre.filterMap nm).length) := by omega
      have h2 : max 4 (2 * (pre.filterMap nm).length) ≤
          max 4 (2 * (pre.filterMap nm).length) * sz.val := Nat.le_mul_of_pos_right _ hsz_pos
      have h0 : (alloc.vec.Vec.new String).val.length = 0 := rfl
      omega
    obtain ⟨res, hloop_eq, hok, herr⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
      (list_user_loop_run root rootIo osBytes nm hps.2.2.2.2.2.2.2.2 dirLast dirEnd last
        hlast hlast_cases pre dir (alloc.vec.Vec.new String) hpre hmsg_ctx hos hfn hcap_len)
    have hstep0 : UserDirTerminalStep dir pre dirLast last dirEnd := by
      refine ⟨hpre, hlast, fun d h => ?_⟩
      rcases hlast_cases with hl | ⟨_, hl, _⟩ <;> rw [hl] at h <;> cases h
    rcases hlast_cases with hl | ⟨e, hl, _⟩
    · obtain ⟨v, rfl, hv_map⟩ := hok hl
      refine Keystore2Verify.SpecStyle.spec_of_ok hloop_eq ?_
      intro rd' hrd'
      rw [hrd_uniq rd' hrd']
      refine Or.inr ⟨dir, rfl, fun pre' dirLast' last' dirEnd' hstep' => ?_⟩
      obtain ⟨rfl, hlast_eq⟩ := userDirTerminalStep_unique pre dir pre' hstep0 hstep'
      refine ⟨by rw [← hlast_eq, hl], ?_⟩
      simpa using hv_map
    · obtain ⟨e', rfl, hroot'⟩ := herr e hl
      refine Keystore2Verify.SpecStyle.spec_of_ok hloop_eq ⟨hroot', fun rd' hrd' => ?_⟩
      rw [hrd_uniq rd' hrd']
      refine Or.inr ⟨dir, rfl, fun pre' dirLast' last' dirEnd' hstep' => ?_⟩
      obtain ⟨_, hlast_eq⟩ := userDirTerminalStep_unique pre dir pre' hstep0 hstep'
      exact ⟨e, by rw [← hlast_eq, hl]⟩

end keystore2.legacy_blob.LegacyBlobLoader
