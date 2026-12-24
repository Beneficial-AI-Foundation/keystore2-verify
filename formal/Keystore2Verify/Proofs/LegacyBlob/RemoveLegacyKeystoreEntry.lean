/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters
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

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::remove_legacy_keystore_entry`**

boundary(std::fs::remove_file, std::fs::remove_dir): when the alias does not start with one of
the four prefixes of Keystore 1.0, `owning_user` returns `user` for `uid` and
`remove_legacy_keystore_entry` removes the file `<root>/user_<user>/<uid>_<encoded alias>`
(`entryFileBytes`). The statement pins the outcome `rm` of `remove_file` on the constructed path
and the outcome `rdir` of `remove_user_dir_if_empty`. Whether the file or user directory is
removed is file system state that the model does not represent.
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
    (hps : hasKnownPrefix al.val = false → PathSpecs pview view)
    (henc : hasKnownPrefix al.val = false → EncodeAliasContract)
    (user : utils.AndroidUserId) (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (walks : anyhow.Error → Prop) (rm : core.result.Result Unit IoError)
    (rdir : core.result.Result Unit anyhow.Error)
    (hlog : hasKnownPrefix al.val = true →
      ExternalsMore.LogCallReturnsSpec (toStr "keystore2::legacy_blob") log.Level.Warn)
    (hu : hasKnownPrefix al.val = false → utils.AppUid.owning_user uid = ok user)
    (hlen : hasKnownPrefix al.val = false →
      2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max)
    (hrm : hasKnownPrefix al.val = false →
      ∀ pb q, make_legacy_keystore_entry_filename self uid al = ok (some pb) →
        std.path.PathBuf.as_path pb = ok q → removeFileCall q = ok rm)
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
  obtain ⟨o, ho, ho_t, ho_f⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp
    (make_legacy_keystore_entry_filename_spec
      pview view hik self uid al user hlog hps henc hu hlen)
  unfold remove_legacy_keystore_entry
  rw [ho, bind_ok]
  cases hk : hasKnownPrefix al.val
  · obtain ⟨p, rfl, _⟩ := ho_f hk
    obtain ⟨pp, hpp, _⟩ := (hps hk).2.2.2.2.1 p
    have hrm' : removeFileCall pp = ok rm := hrm hk p pp ho hpp
    have hcall :
        remove_legacy_keystore_entry.closure.Insts.CoreOpsFunctionFnTupleResultTupleError.call
          p () = ok rm := by
      unfold remove_legacy_keystore_entry.closure.Insts.CoreOpsFunctionFnTupleResultTupleError.call
      simp only [hpp, bind_ok]
      exact hrm'
    obtain ⟨hc1, hc2⟩ := hcalls hk
    step with with_retry_interrupted_spec
      remove_legacy_keystore_entry.closure.Insts.CoreOpsFunctionFnTupleResultTupleError
      ExternalsMore.DropSafe.pathBuf p rm hcall
      (fun e he => by obtain ⟨k, hek, hne, -⟩ := hc1 e he; exact ⟨k, hek, hne⟩) as ⟨r', hr'⟩
    subst r'
    cases rm with
    | Ok u =>
      cases u
      obtain ⟨hrd, hfmt, hwc, hwalk⟩ := hc2 rfl
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hu hk) as ⟨user', huser'⟩
      subst user'
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hrd as ⟨r1', hr1'⟩
      subst r1'
      cases rdir with
      | Ok v =>
        have := fun s => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hwc.1 (Or.inl rfl) v s)
        step; step; step; step; step
        subst r2_post
        step*
      | Err x =>
        have := fun s => (hwc.2 x s (hwalk x rfl)).elim fun e h =>
          Keystore2Verify.SpecStyle.spec_of_ok
            (p := fun res => ∃ e, res = core.result.Result.Err e ∧ root e = root x)
            h.1 ⟨e, rfl, h.2⟩
        step; step; step; step; step
        subst r2_post
        step*
        cases (by assumption : cf = _).symm.trans cf_post
        cases residual_post
        subst e_post
        subst result
        refine ⟨fun h => absurd h (by decide), fun _ h => (by cases h), fun _ _ h => (by cases h),
          fun h => (by cases h), fun _ he => by cases he; exact ⟨_, rfl, r2_post1⟩⟩
    | Err eio =>
      obtain ⟨k, hek, hne, hrest⟩ := hc1 eio rfl
      have hek0 : core.io.error.Error.kind eio = ok k := hek
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hek0 as ⟨ek, hek'⟩
      subst ek
      by_cases hnf : k = ioNotFound
      · have hnf' : k = core.io.error.ErrorKind.NotFound := hnf
        subst hnf'
        step*
        refine ⟨fun h => absurd h (by decide), fun _ _ _ => trivial,
          fun e1 k' he h1 hk' => ?_, fun h => (by cases h), fun h => (by cases h)⟩
        cases he
        simp only [hek, Std.Result.ok.injEq] at h1
        subst h1
        exact absurd rfl hk'
      · obtain ⟨⟨hfmt, hfrom⟩, hio, hroot⟩ := hrest hnf
        have hfs : ExternalsMore.IoFromFs eio :=
          Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, hrm'⟩))))))
        have := fun s => (hio.2 eio s hfs).elim fun e' h =>
          Keystore2Verify.SpecStyle.spec_of_ok
            (p := fun res => ∃ e', res = core.result.Result.Err e' ∧ root e' = rootIo eio)
            h.1 ⟨e', rfl, h.2⟩
        cases k <;> first
          | exact absurd rfl hne
          | exact absurd rfl hnf
          | (step*
             subst result
             refine ⟨fun h => absurd h (by decide),
               fun e1 he1 h1 => by
                 cases he1; rw [hek] at h1; exact absurd (Std.Result.ok.injEq.mp h1) hnf,
               fun _ _ _ _ _ => ⟨_, rfl, Eq.trans ‹_› (hroot eio hfs).2⟩,
               fun h => (by cases h), fun h => (by cases h)⟩)
  · rw [ho_t hk]
    simp only [Aeneas.Std.WP.spec_ok]
    exact ⟨fun _ => trivial, fun h => by cases h⟩

end keystore2.legacy_blob.LegacyBlobLoader
