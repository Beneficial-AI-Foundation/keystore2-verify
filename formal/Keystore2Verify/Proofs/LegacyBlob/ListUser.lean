/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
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

private lemma list_user_loop_unfold (iter : std.fs.ReadDir) (result : alloc.vec.Vec String) :
    list_user_loop iter result =
      (do
        let res ← list_user_loop.body iter result
        match res with
        | ControlFlow.cont (iter1, result1) => list_user_loop iter1 result1
        | ControlFlow.done r => ok r) := by
  conv_lhs => unfold list_user_loop; rw [loop]
  dsimp only
  congr 1; funext res; cases res with
  | cont x => rfl
  | done r => rfl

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
    rw [list_user_loop_unfold]
    unfold list_user_loop.body
    rcases hlast_cases with rfl | ⟨eio, rfl, hioroot⟩
    · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hlast as ⟨p, hp⟩
      rcases p with ⟨o, dir1⟩
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      step*
      exact ⟨⟨acc, rfl, by simp only [List.filterMap_nil, List.map_nil, List.append_nil]⟩,
        fun _ h => (by cases h)⟩
    · obtain ⟨⟨hfmt, hfrom⟩, hioctx⟩ := hmsg_ctx (Or.inr (by simp))
      have hfromfs : ExternalsMore.IoFromFs eio :=
        Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨dirLast, dirEnd, hlast⟩)))))
      have := fun s => (hioctx.2 eio s hfromfs).elim fun e' h =>
        Keystore2Verify.SpecStyle.spec_of_ok
          (p := fun res => ∃ e', res = core.result.Result.Err e' ∧ root e' = rootIo eio)
          h.1 ⟨e', rfl, h.2⟩
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hlast as ⟨p, hp⟩
      rcases p with ⟨o, dir1⟩
      simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      step; step; step; step as ⟨r, e', hr, hroot⟩
      subst hr
      have hrootO : root e' = ErrRoot.other := hroot.trans (hioroot eio hfromfs).2
      step as ⟨cf, hcf⟩
      subst hcf
      step*
      · exact e'
      · rfl
      · exact ⟨fun h => (by cases h), fun _ _ => ⟨e', r_post, hrootO⟩⟩
  | cons d rest ih =>
    intro dir acc ⟨dir1, hnext, hpre'⟩ hmsg_ctx hos hfn hcap
    obtain ⟨⟨hfmt, hfrom⟩, hioctx⟩ := hmsg_ctx (Or.inl (by simp))
    have hos' : OsStrToStrSpec osBytes := hos (by simp)
    obtain ⟨os, os', hfname, hosderef, hostostr⟩ := hfn d (by simp)
    have := fun s => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr
      (hioctx.1 ExternalsMore.DropSafe.string d s)
    rw [list_user_loop_unfold]
    unfold list_user_loop.body
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hnext as ⟨p, hp⟩
    rcases p with ⟨o, dir1'⟩
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, hdir1⟩ := hp
    subst dir1'
    dsimp only [okEntry]
    step; step; step; step as ⟨r, hr⟩
    subst hr
    step as ⟨cf, hcf⟩
    subst hcf
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hfname as ⟨fn, hfn'⟩
    subst fn
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hosderef as ⟨os1, hos1⟩
    subst os1
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hostostr as ⟨o1, ho1⟩
    subst o1
    cases hnm : nm d with
    | none =>
      simp only [bind_ok]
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
      have hfm : (d :: rest).filterMap nm = f :: rest.filterMap nm := by simp [hnm]
      have hcap' : acc.val.length + (f :: rest.filterMap nm).length ≤ Std.Usize.max := by
        rw [← hfm]; exact hcap (by simp [hfm])
      have hpush_bound : acc.length < Std.Usize.max := by
        have : acc.length = acc.val.length := rfl
        simp only [List.length_cons] at hcap'
        omega
      step with StepAdapters.to_string_str_spec hts f str hstr_eq as ⟨s2, hs2⟩
      subst s2
      step with alloc.vec.Vec.push_spec acc str hpush_bound as ⟨acc1, hacc1_val⟩
      step with ih dir1 acc1 hpre'
        (fun _ => ⟨⟨hfmt, hfrom⟩, hioctx⟩) (fun _ => hos')
        (fun d' hd' => hfn d' (by simp [hd']))
        (fun _ => by
          rw [hacc1_val]
          simp only [List.length_append, List.length_cons, List.length_nil] at hcap' ⊢
          omega) as ⟨res, hok, herr⟩
      refine ⟨fun hl => ?_, herr⟩
      obtain ⟨v, hv_eq, hv_map⟩ := hok hl
      refine ⟨v, hv_eq, ?_⟩
      rw [hv_map, hacc1_val, hfm]
      simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
        List.singleton_append, hstr_eq]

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
  have := fun s => (hioctx.2 e s hfromfs).elim fun e' h =>
    Keystore2Verify.SpecStyle.spec_of_ok
      (p := fun res => ∃ e', res = core.result.Result.Err e' ∧ root e' = rootIo e)
      h.1 ⟨e', rfl, h.2⟩
  step*
  exact ⟨_, ‹_›, Eq.trans ‹_› (hioroot e hfromfs).2⟩

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::list_user`**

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
  unfold list_user
  step with make_user_path_name_spec pview view hps self user hlen as ⟨path, hvpath⟩
  obtain ⟨q, hq, hvq⟩ := hps.2.2.2.2.1 path
  have hq_bytes : pview q = userDirBytes (view self.path) user := by rw [hvq, hvpath]
  obtain ⟨rd, hrd_call, hcontract⟩ := hrd
  have hrd_q : readDirCall q = ok rd := hrd_call q hq_bytes
  have hrd_uniq : ∀ rd', ReadsUserDirectory pview view self user rd' → rd' = rd := by
    intro rd' h'
    have h1 := h' q hq_bytes
    rw [hrd_q] at h1
    simpa only [Std.Result.ok.injEq] using h1.symm
  open legacy_blob.LegacyBlobLoader.list_user.closure.Insts in
  have hcall : CoreOpsFunctionFnTupleResultReadDirError.call path () = ok rd := by
    unfold CoreOpsFunctionFnTupleResultReadDirError.call
    simp only [hq, bind_ok]
    exact hrd_q
  step with with_retry_interrupted_spec
    legacy_blob.LegacyBlobLoader.list_user.closure.Insts.CoreOpsFunctionFnTupleResultReadDirError
    ExternalsMore.DropSafe.pathBuf path rd hcall
    (fun e he => by obtain ⟨k, hk, hne, _, _⟩ := hcontract.1 e he; exact ⟨k, hk, hne⟩)
    as ⟨rd', hrd'⟩
  subst rd'
  cases rd with
  | Err e =>
    obtain ⟨k, hk, _, hnf, hoth⟩ := hcontract.1 e rfl
    have hk0 : core.io.error.Error.kind e = ok k := hk
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hk0 as ⟨ek, hek⟩
    subst ek
    by_cases hknf : k = ioNotFound
    · have hknf' : k = core.io.error.ErrorKind.NotFound := hknf
      subst hknf'
      obtain ⟨v, hv_eq, hv_empty⟩ := hnf rfl
      have hv_eq0 : alloc.vec.Vec.Insts.CoreDefaultDefault.default String = ok v := hv_eq
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hv_eq0 as ⟨v', hv'⟩
      subst v'
      intro rd' hrd'
      rw [hrd_uniq rd' hrd']
      exact Or.inl ⟨e, rfl, hk, hv_empty⟩
    · obtain ⟨hfmt, hioctx, hioroot⟩ := hoth hknf
      have hfromfs : ExternalsMore.IoFromFs e :=
        Or.inr (Or.inr (Or.inr (Or.inl ⟨std.path.Path, _, q, hrd_q⟩)))
      cases k <;> first
        | exact absurd rfl hknf
        | exact Aeneas.Std.WP.spec_mono
            (list_user_err_arm root rootIo path e hfromfs hfmt hioctx hioroot _)
            (fun res ⟨e', hres, hroot'⟩ => by
              subst hres
              refine ⟨hroot', fun rd' hrd' => ?_⟩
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
    step with list_user_loop_run root rootIo osBytes nm hps.2.2.2.2.2.2.2.2 dirLast dirEnd last
      hlast hlast_cases pre dir (alloc.vec.Vec.new String) hpre hmsg_ctx hos hfn hcap_len
      as ⟨res, hok, herr⟩
    have hstep0 : UserDirTerminalStep dir pre dirLast last dirEnd := by
      refine ⟨hpre, hlast, fun d h => ?_⟩
      rcases hlast_cases with hl | ⟨_, hl, _⟩ <;> rw [hl] at h <;> cases h
    rcases hlast_cases with hl | ⟨e, hl, _⟩
    · obtain ⟨v, rfl, hv_map⟩ := hok hl
      intro rd' hrd'
      rw [hrd_uniq rd' hrd']
      refine Or.inr ⟨dir, rfl, fun pre' dirLast' last' dirEnd' hstep' => ?_⟩
      obtain ⟨rfl, hlast_eq⟩ := userDirTerminalStep_unique pre dir pre' hstep0 hstep'
      refine ⟨by rw [← hlast_eq, hl], ?_⟩
      have h0 : (alloc.vec.Vec.new String).val = [] := rfl
      simpa only [h0, List.map_nil, List.nil_append] using hv_map
    · obtain ⟨e', rfl, hroot'⟩ := herr e hl
      refine ⟨hroot', fun rd' hrd' => ?_⟩
      rw [hrd_uniq rd' hrd']
      refine Or.inr ⟨dir, rfl, fun pre' dirLast' last' dirEnd' hstep' => ?_⟩
      obtain ⟨_, hlast_eq⟩ := userDirTerminalStep_unique pre dir pre' hstep0 hstep'
      exact ⟨e, by rw [← hlast_eq, hl]⟩

end keystore2.legacy_blob.LegacyBlobLoader
