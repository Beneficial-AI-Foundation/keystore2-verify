import Keystore2Verify.Specs.Defs.AttestationKeyUtils
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorems for `keystore2::attestation_key_utils::load_attest_key_blob_and_cert`

`load_attest_key_blob_and_cert` loads the attestation key that the caller named, after a `Use`
permission check, and returns its key id guard, key blob, certificate and blob metadata. A key
descriptor in the domain `BLOB` is rejected, and a key entry without a key blob or without a
certificate is rejected. The permission check is the closure at line 112. One spec theorem gives
the outcome of the closure for a caller without an SELinux context and one the outcome of the
function; the panics and the decision of the closure for a caller with a context are separate
statements.

Source: "keystore2/src/attestation_key_utils.rs"
-/

namespace keystore2.attestation_key_utils.load_attest_key_blob_and_cert.closure.Insts.CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals
open Keystore2Verify.AttestationKeyUtils (PermissionInputsReady CheckKeyPermissionContract)
open android_system_keystore2.aidl.android.system.keystore2

/-- **Spec theorem for `keystore2::attestation_key_utils::load_attest_key_blob_and_cert::{impl core::ops::function::Fn<(&'_0 android_system_keystore2::aidl::android::system::keystore2::KeyDescriptor::KeyDescriptor, core::option::Option<keystore2::permission::KeyPermSet>), core::result::Result<(), anyhow::Error>> for keystore2::attestation_key_utils::load_attest_key_blob_and_cert::{closure}}::call`**

boundary(ThreadState::with_calling_sid): the statement pins the outcomes of the two Binder reads
of `utils::check_key_permission`, the caller's SELinux context (here none) and uid; the Binder
transaction they come from is ambient state that the model does not represent.
conditional: if the caller has no SELinux context, the permission check that
`load_attest_key_blob_and_cert` passes to `load_key_entry` returns an error
whose root cause is `Error::sys()` (`SYSTEM_ERROR`), whatever the descriptor and the access
vector, also one that holds `Use`. Hypotheses: the contract for `utils::check_key_permission` with
these read outcomes and completed context construction.
The decision for a caller with a context is `load_attest_key_blob_and_cert_closure_decision`, and
its panic `load_attest_key_blob_and_cert_closure_fail`.
Intent: the closure at attestation_key_utils.rs:112 (`|k, av| check_key_permission(KeyPerm::Use, k,
&av)`) and utils.rs:155-160 (a missing caller context is `Error::sys()`, "Cannot check permission
without calling_sid"). -/
@[step]
theorem call_spec (root : anyhow.Error → ErrRoot)
    (uid : utils.AppUid) (ready : PermissionInputsReady)
    (hperm : CheckKeyPermissionContract root uid none ready)
    (k : KeyDescriptor.KeyDescriptor) (av : Option permission.KeyPermSet) (hr : ready .Use k av) :
    call () (k, av) ⦃ (result : core.result.Result Unit anyhow.Error) =>
      ∃ e, result = .Err e ∧ root e = ErrRoot.ks Permission.sysError ⦄ := by
  unfold call
  obtain ⟨e, he, hroot⟩ := hperm .Use k av hr
  exact Keystore2Verify.SpecStyle.spec_of_ok he ⟨e, rfl, hroot⟩

end keystore2.attestation_key_utils.load_attest_key_blob_and_cert.closure.Insts.CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError

namespace keystore2.attestation_key_utils
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.SpecStyle
open Keystore2Verify.AttestationKeyUtils (KsCtxAssumption Loaded)
open Keystore2Verify.Permission (invalidArgumentError)
open android_system_keystore2.aidl.android.system.keystore2
open load_attest_key_blob_and_cert.closure.Insts
  renaming CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError → loadCheck
open database.KeystoreDB renaming load_key_entry → loadKeyEntry
open Keystore2Verify.AttestationKeyUtils (loadAttestationEntry AttestationEntryUseContract)

/-- **Spec theorem for `keystore2::attestation_key_utils::load_attest_key_blob_and_cert`**

dropped effect: key-id lock release: on the paths where the loaded entry has no key blob or no
certificate, the guard of the loaded entry drops, and in Rust its destructor releases the lock on
the key id (database.rs:629-636); the translation runs no destructor (idealisation I1). The
destructor locks the mutex of the key id lock and panics when that lock is poisoned: the statement
describes the run in which the drop returns (the observation `dropsGuard key_id_guard`), and the
run in which it panics is not stated.
conditional: for the domain `BLOB` (3), the result is an error whose root cause is the keystore2
error `Km(INVALID_ARGUMENT)`, the code -38, and the database `db` unchanged. In the Rust source this
path returns before `load_key_entry` is called. For a domain other than `BLOB`, the function calls
`load_key_entry` (with the key type `Client`, the load bits `BOTH` and the permission check `Use`)
and adds a context to its result. If it returns an error `x`, the result is an error `e` that is
`x` with a context added (`WithStringContext`) and has the root cause of `x`. If it returns the
guard `key_id_guard` and an entry with no key blob (`key_blob_info = none`), or with a key blob
and no certificate (`cert = none`), the result is an error whose root cause is the keystore2 error
`Rc(INVALID_ARGUMENT)`. If the entry has a key blob `(blob, blob_metadata)` and a certificate
`cert`, the result is `Ok (key_id_guard, blob, cert, blob_metadata)`; the entry is consumed. On
these paths the database is the one that `load_key_entry` returned. The context messages are not
stated (message text not specified, idealisation I6).
Hypotheses: `format` and `from_str_nonconst` do not fail. Only for the domain `BLOB`: the
assumption about the KeyMint `ErrorCode` constants (`KmErrorCodesSpec`) and the assumption about
`context` for a keystore2 error (`KsCtxAssumption`) at the type of the result. Only for another
domain: `load_key_entry` returns (it does not panic, see `load_attest_key_blob_and_cert_load_fail`;
it is a database read that may sleep and retry), and the `context` call after it keeps its result
(`StringCtxKeeps root`: an `Ok` stays the same, an `Err x` gets the root cause of `x`). Only when
`load_key_entry` returns an entry: `KsCtxAssumption` at the type of the key blob, and only when
that entry has a key blob: `KsCtxAssumption` at the type of the certificate. Only when the entry
has no key blob or no certificate: `dropsGuard key_id_guard`, the drop of the guard that
`load_key_entry` returned returns.
Walked errors: `StringCtxKeeps root` follows from `AnyWalkedCtxSpec` on an `Ok`, and on an error
whose cause chain is stable and terminates.
Intent: attestation_key_utils.rs:102-104 ("Domain::BLOB attestation keys not supported", rejected
with `Km(INVALID_ARGUMENT)`) and KeyMint ErrorCode.aidl (`INVALID_ARGUMENT = -38`).
Intent: attestation_key_utils.rs:106-116 propagates the contextualized load error before reading
the blob from the entry.
Intent: attestation_key_utils.rs:116-119 (an attestation key entry without a KeyMint blob is
rejected with `Rc(INVALID_ARGUMENT)`, "KM blob was missing").
Intent: attestation_key_utils.rs:120-123 (an attestation key entry without a certificate is
rejected with `Rc(INVALID_ARGUMENT)`, "cert was missing").
Intent: attestation_key_utils.rs:106-124 returns the guard from the load alongside the blob,
certificate and blob metadata taken from the entry. -/
@[step]
theorem load_attest_key_blob_and_cert_spec (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db : database.KeystoreDB)
    (dropsGuard : database.KeyIdGuard → Prop)
    (hblob : key.domain = 3#i32 → KsCtxAssumption root Loaded ∧ ExternalsMore.KmErrorCodesSpec)
    (hload : key.domain ≠ 3#i32 →
      loadAttestationEntry db key caller_uid ⦃ (r, _) => StringCtxKeeps root r ⦄)
    (hentry : ∀ key_id_guard key_entry db1, key.domain ≠ 3#i32 →
      loadAttestationEntry db key caller_uid = ok (.Ok (key_id_guard, key_entry), db1) →
      AttestationEntryUseContract root dropsGuard key_id_guard key_entry) :
    load_attest_key_blob_and_cert key caller_uid db ⦃
        ((res : core.result.Result (database.KeyIdGuard × alloc.vec.Vec Std.U8 ×
            alloc.vec.Vec Std.U8 × database.BlobMetaData) anyhow.Error),
         (db1 : database.KeystoreDB)) =>
      match res with
      | .Ok (key_id_guard, blob, cert, blob_metadata) => key.domain ≠ 3#i32 ∧ ∃ key_entry,
          loadAttestationEntry db key caller_uid = ok (.Ok (key_id_guard, key_entry), db1) ∧
          key_entry.key_blob_info = some (blob, blob_metadata) ∧ key_entry.cert = some cert
      | .Err e =>
          (key.domain = 3#i32 ∧ db1 = db ∧ root e = ErrRoot.ks (error.Error.Km (-38)#i32)) ∨
          (key.domain ≠ 3#i32 ∧ ∃ x, loadAttestationEntry db key caller_uid = ok (.Err x, db1) ∧
            WithStringContext (database.KeyIdGuard × database.KeyEntry) x e ∧ root e = root x) ∨
          (key.domain ≠ 3#i32 ∧ ∃ key_id_guard key_entry,
            loadAttestationEntry db key caller_uid = ok (.Ok (key_id_guard, key_entry), db1) ∧
            key_entry.key_blob_info = none ∧ root e = ErrRoot.ks invalidArgumentError) ∨
          (key.domain ≠ 3#i32 ∧ ∃ key_id_guard key_entry kb,
            loadAttestationEntry db key caller_uid = ok (.Ok (key_id_guard, key_entry), db1) ∧
            key_entry.key_blob_info = some kb ∧ key_entry.cert = none ∧
            root e = ErrRoot.ks invalidArgumentError) ⦄ := by
  choose fstr hfstr using hstr
  choose ffmt hffmt using hfmt
  by_cases hd : key.domain = 3#i32
  · obtain ⟨hks, hkm⟩ := hblob hd
    have hec : android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode.INVALID_ARGUMENT =
        ok (-38)#i32 := hkm.1
    choose fe hfe hroot using hks.2 (error.Error.Km (-38)#i32)
    apply spec_of_ok
    · unfold load_attest_key_blob_and_cert
      dsimp only
      rw [hd]
      simp [hec, hfstr, hffmt, core.hint.must_use, hfe]
      rfl
    · exact Or.inl ⟨hd, rfl, hroot _⟩
  · obtain ⟨⟨r, db1⟩, hload_eq, hkeep⟩ := spec_iff_ok.mp (hload hd)
    cases r with
    | Err x =>
      choose fe hfe hroot using hkeep
      apply spec_of_ok
      · unfold load_attest_key_blob_and_cert
        dsimp only
        split
        · contradiction
        · simp [show loadKeyEntry loadCheck db key database.KeyType.Client
              database.KeyEntryLoadBits.BOTH caller_uid () = ok (.Err x, db1) from hload_eq,
            hfstr, hffmt, core.hint.must_use, hfe,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          rfl
      · exact Or.inr (Or.inl ⟨hd, x, hload_eq, ⟨_, hfe _⟩, hroot _⟩)
    | Ok val =>
      obtain ⟨key_id_guard, key_entry⟩ := val
      have hctx_ok : ∀ s, stringCtx (.Ok (key_id_guard, key_entry)) s =
          ok (.Ok (key_id_guard, key_entry)) := hkeep
      obtain ⟨hks_blob, hks_cert, _⟩ := hentry key_id_guard key_entry db1 hd hload_eq
      cases hkb : key_entry.key_blob_info with
      | none =>
        choose fe hfe hroot using hks_blob.2
          (error.Error.Rc ResponseCode.ResponseCode.INVALID_ARGUMENT)
        apply spec_of_ok
        · unfold load_attest_key_blob_and_cert
          dsimp only
          split
          · contradiction
          · simp [show loadKeyEntry loadCheck db key database.KeyType.Client
                database.KeyEntryLoadBits.BOTH caller_uid () = ok (.Ok (key_id_guard, key_entry), db1) from hload_eq,
              hfstr, hffmt, core.hint.must_use, hctx_ok,
              core.result.Result.Insts.CoreOpsTry.branch,
              database.KeyEntry.take_key_blob_info, hkb, core.option.Option.take,
              core.option.Option.ok_or, hfe,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
            rfl
        · exact Or.inr (Or.inr (Or.inl ⟨hd, key_id_guard, key_entry, hload_eq, hkb, hroot _⟩))
      | some kb =>
        obtain ⟨blob, blob_metadata⟩ := kb
        have hks_blob_ok := hks_blob.1 (blob, blob_metadata)
        cases hcert : key_entry.cert with
        | none =>
          choose fe hfe hroot using (hks_cert (blob, blob_metadata) hkb).2
            (error.Error.Rc ResponseCode.ResponseCode.INVALID_ARGUMENT)
          apply spec_of_ok
          · unfold load_attest_key_blob_and_cert
            dsimp only
            split
            · contradiction
            · simp [show loadKeyEntry loadCheck db key database.KeyType.Client
                  database.KeyEntryLoadBits.BOTH caller_uid () = ok (.Ok (key_id_guard, key_entry), db1) from hload_eq,
                hfstr, hffmt, core.hint.must_use, hctx_ok,
                core.result.Result.Insts.CoreOpsTry.branch,
                database.KeyEntry.take_key_blob_info, hkb, core.option.Option.take,
                core.option.Option.ok_or, hks_blob_ok,
                database.KeyEntry.take_cert, hcert, hfe,
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                core.convert.FromSame.from]
              rfl
          · exact Or.inr (Or.inr (Or.inr ⟨hd, key_id_guard, key_entry, (blob, blob_metadata),
              hload_eq, hkb, hcert, hroot _⟩))
        | some cert =>
          have hks_cert_ok := (hks_cert (blob, blob_metadata) hkb).1 cert
          apply spec_of_ok
          · unfold load_attest_key_blob_and_cert
            dsimp only
            split
            · contradiction
            · simp [show loadKeyEntry loadCheck db key database.KeyType.Client
                  database.KeyEntryLoadBits.BOTH caller_uid () = ok (.Ok (key_id_guard, key_entry), db1) from hload_eq,
                hfstr, hffmt, core.hint.must_use, hctx_ok,
                core.result.Result.Insts.CoreOpsTry.branch,
                database.KeyEntry.take_key_blob_info, hkb, core.option.Option.take,
                core.option.Option.ok_or, hks_blob_ok,
                database.KeyEntry.take_cert, hcert, hks_cert_ok]
              rfl
          · exact ⟨hd, key_entry, hload_eq, hkb, hcert⟩

end keystore2.attestation_key_utils

namespace Keystore2Verify.AttestationKeyUtils
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.Permission
open android_system_keystore2.aidl.android.system.keystore2
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open attestation_key_utils.load_attest_key_blob_and_cert.closure.Insts
  renaming CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError → loadCheck
open database.KeystoreDB renaming load_key_entry → loadKeyEntry

/-- conditional: for a domain other than `BLOB`, if `load_key_entry` (with the key type `Client`,
the load bits `BOTH` and the permission check `Use`) fails with `er` (a panic, for example on a
poisoned lock of the key ids), `load_attest_key_blob_and_cert` fails with `er`: nothing after the
load runs. Hypothesis: the outcome of `load_key_entry`.
Intent: the body attestation_key_utils.rs:106-114: the load is the first step of this path, and a
panic in it is not caught. -/
theorem load_attest_key_blob_and_cert_load_fail
    (key : KeyDescriptor.KeyDescriptor) (caller_uid : utils.AppUid) (db : database.KeystoreDB)
    (hd : key.domain ≠ 3#i32) (er : Error)
    (hload : loadKeyEntry loadCheck db key database.KeyType.Client
      database.KeyEntryLoadBits.BOTH caller_uid () = fail er) :
    attestation_key_utils.load_attest_key_blob_and_cert key caller_uid db = fail er := by
  unfold attestation_key_utils.load_attest_key_blob_and_cert
  dsimp only
  split
  · contradiction
  · simp [hload]

/-- boundary(ThreadState::with_calling_sid): the statement pins the outcomes of the two Binder reads
of `utils::check_key_permission`, the caller's SELinux context `ctx` and uid `uid`; the Binder
transaction they come from is ambient state that the model does not represent.
conditional: if the caller has the SELinux context `ctx` and the uid `uid`, the result of the
permission check that `load_attest_key_blob_and_cert` passes to `load_key_entry`
is the decision of the translated `permission::check_key_permission` for `uid`, `ctx`, the
permission `Use`, the descriptor and the access vector: `Ok(())` exactly when that function grants
`Use`, and its error otherwise. Hypotheses: the contract for `utils::check_key_permission` with these
read outcomes and completed context construction.
Intent: the closure at attestation_key_utils.rs:112: the caller needs the `Use` permission on the
attestation key; utils.rs:147-149, 155-165 (the namesake in `permission` decides, for the caller's
uid and context). -/
theorem load_attest_key_blob_and_cert_closure_decision (root : anyhow.Error → ErrRoot)
    (uid : utils.AppUid) (ctx : core.ffi.c_str.CStr)
    (ready : PermissionInputsReady) (hperm : CheckKeyPermissionContract root uid (some ctx) ready)
    (k : KeyDescriptor.KeyDescriptor) (av : Option permission.KeyPermSet) (hr : ready .Use k av) :
    loadCheck.call () (k, av) = permission.check_key_permission uid ctx permission.KeyPerm.Use k av := by
  unfold attestation_key_utils.load_attest_key_blob_and_cert.closure.Insts.CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError.call
  exact hperm .Use k av hr

/-- boundary(ThreadState::with_calling_sid): the statement pins the outcomes of the two Binder reads
of `utils::check_key_permission`, the caller's SELinux context `ctx` and uid `uid`.
conditional: if the caller has the SELinux context `ctx` and the uid `uid`, and the translated
`permission::check_key_permission` fails with `x` for them, the permission `Use`, the descriptor
and the access vector (for example a panic when the SELinux key contexts cannot be opened,
permission.rs:45-48), the permission check that `load_attest_key_blob_and_cert` passes to
`load_key_entry` fails with the same `x`. Hypotheses: the contract for `utils::check_key_permission`
with these read outcomes; the failure of the inner check.
Intent: utils.rs:155-165 (the result of the namesake in `permission` is returned as it is; a panic
in it is not caught); the closure at attestation_key_utils.rs:112. -/
theorem load_attest_key_blob_and_cert_closure_fail (root : anyhow.Error → ErrRoot)
    (uid : utils.AppUid) (ctx : core.ffi.c_str.CStr)
    (ready : PermissionInputsReady) (hperm : CheckKeyPermissionContract root uid (some ctx) ready)
    (k : KeyDescriptor.KeyDescriptor) (av : Option permission.KeyPermSet) (hr : ready .Use k av) (x : Error)
    (hx : permission.check_key_permission uid ctx permission.KeyPerm.Use k av = fail x) :
    loadCheck.call () (k, av) = fail x := by
  rw [load_attest_key_blob_and_cert_closure_decision root uid ctx ready hperm k av hr, hx]

end Keystore2Verify.AttestationKeyUtils
