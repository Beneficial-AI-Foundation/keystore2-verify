import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Specifications for `raw_device::KeyMintDevice`

The key descriptor of an internal key and the key lookup by descriptor.

Source: "keystore2/src/raw_device.rs"
-/

namespace keystore2.raw_device.KeyMintDevice.lookup_from_desc.closure.Insts.CoreOpsFunctionFnOncePairShared0KeyDescriptorOptionKeyPermSetResultTupleError
open Aeneas Aeneas.Std Result
open android_system_keystore2.aidl.android.system.keystore2

/-- **Spec theorem for `keystore2::raw_device::{keystore2::raw_device::KeyMintDevice}::lookup_from_desc::{impl core::ops::function::FnOnce<(&'_0 android_system_keystore2::aidl::android::system::keystore2::KeyDescriptor::KeyDescriptor, core::option::Option<keystore2::permission::KeyPermSet>), core::result::Result<(), anyhow::Error>> for keystore2::raw_device::{keystore2::raw_device::KeyMintDevice}::lookup_from_desc::{closure}}::call_once`**

exact: The internal lookup callback grants the database load for every descriptor and grant set.
Intent: raw_device.rs:150-157. -/
@[step]
theorem call_once_spec (c : raw_device.KeyMintDevice.lookup_from_desc.closure)
    (key : KeyDescriptor.KeyDescriptor) (grants : Option permission.KeyPermSet) :
    call_once c (key, grants) ⦃ (result : core.result.Result Unit anyhow.Error) =>
      result = .Ok () ⦄ := by
  refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Ok ()) ?_ rfl
  unfold call_once
  unfold raw_device.KeyMintDevice.lookup_from_desc.closure.Insts.CoreOpsFunctionFnMutPairShared0KeyDescriptorOptionKeyPermSetResultTupleError.call_mut
  unfold raw_device.KeyMintDevice.lookup_from_desc.closure.Insts.CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError.call
  simp only [bind_ok, uncurry_apply_pair]

end keystore2.raw_device.KeyMintDevice.lookup_from_desc.closure.Insts.CoreOpsFunctionFnOncePairShared0KeyDescriptorOptionKeyPermSetResultTupleError

namespace keystore2.raw_device.KeyMintDevice
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.SpecStyle
open android_system_keystore2.aidl.android.system.keystore2
open lookup_from_desc.closure.Insts
  renaming CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError → lookupCheck
open database.KeystoreDB renaming load_key_entry → loadKeyEntry

/-- **Spec theorem for `keystore2::raw_device::{keystore2::raw_device::KeyMintDevice}::internal_descriptor`**

conditional: `internal_descriptor alias` returns the key descriptor with the domain `APP` (0),
the namespace `AID_KEYSTORE` (1017, the uid of keystore), the alias `alias` and no blob.
Hypothesis: the assumption about the two constants `Domain::APP` and `AID_KEYSTORE`
(`DomainAppAidKeystoreSpec`).
Intent: the body and doc comment of `internal_descriptor` (raw_device.rs:140-148): keys that
keystore2 owns are stored in the `APP` domain under its own uid. -/
@[step]
theorem internal_descriptor_spec (h : ExternalsMore.DomainAppAidKeystoreSpec) («alias» : String) :
    internal_descriptor «alias» ⦃ (result : KeyDescriptor.KeyDescriptor) =>
      result =
        { domain := 0#i32, nspace := 1017#i64, «alias» := some «alias», blob := none } ⦄ := by
  obtain ⟨happ, haid⟩ := h
  unfold ExternalsMore.AidlConstAssumption at happ haid
  unfold internal_descriptor utils.AID_KEYSTORE
  simp [happ, haid, lift]
  rfl

/-- **Spec theorem for `keystore2::raw_device::{keystore2::raw_device::KeyMintDevice}::lookup_from_desc`**

boundary(AID_KEYSTORE): the statement pins the value `k` of the external constant
`rustutils::android::users::AID_KEYSTORE` (utils.rs:553), which the translation keeps opaque
(BD-120).
conditional: `lookup_from_desc` calls `load_key_entry` (with the load bits `KM`, as `AID_KEYSTORE`,
and a permission check that always succeeds) and adds a context to its result. If `load_key_entry`
returns an entry `v`, the result is `Ok v`; if it returns an error `x`, the result is an error `e`
that is `x` with a context added (`WithStringContext`) and has the root cause of `x`. In both
cases the database is the one that `load_key_entry` returned.
Hypotheses: the external constant `AID_KEYSTORE` is `k`, passed as an `i64` (the value is kept);
`load_key_entry` returns (it does not panic, see `lookup_from_desc_fails`), and the `context` call
after it keeps its result (`StringCtxKeeps root`: an `Ok` stays the same, an `Err x` gets the root
cause of `x`); `format` and `from_str_nonconst` do not fail.
Walked errors: `StringCtxKeeps root` follows from `AnyWalkedCtxSpec` on an `Ok`, and on an error
whose cause chain is stable and terminates.
`load_key_entry` is a database read that sleeps and retries for as long as the key is locked
(database.rs:2354-2372), and it waits for the lock on the key id (database.rs:599-606), so a run
may not return; such a run is not stated (idealisation I7).
message text not specified (idealisation I6)
Intent: raw_device.rs:150-157 returns the guard and entry from the internal key lookup.
Intent: raw_device.rs:156-157 adds context to the error returned by `load_key_entry`. -/
@[step]
theorem lookup_from_desc_spec (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (db : database.KeystoreDB) (key_desc : KeyDescriptor.KeyDescriptor)
    (key_type : database.KeyType) (k : Std.U32)
    (hk : rustutils.android.users.AID_KEYSTORE = ok k)
    (hload : loadKeyEntry lookupCheck db key_desc key_type database.KeyEntryLoadBits.KM
      (UScalar.hcast .I64 k) () ⦃ (r, _) => StringCtxKeeps root r ⦄) :
    lookup_from_desc db key_desc key_type ⦃
        ((res : core.result.Result (database.KeyIdGuard × database.KeyEntry) anyhow.Error),
         (db1 : database.KeystoreDB)) =>
      match res with
      | .Ok v =>
          loadKeyEntry lookupCheck db key_desc key_type database.KeyEntryLoadBits.KM
            (UScalar.hcast .I64 k) () = ok (.Ok v, db1)
      | .Err e => ∃ x,
          loadKeyEntry lookupCheck db key_desc key_type database.KeyEntryLoadBits.KM
            (UScalar.hcast .I64 k) () = ok (.Err x, db1) ∧
          WithStringContext (database.KeyIdGuard × database.KeyEntry) x e ∧
          root e = root x ⦄ := by
  obtain ⟨r, db1, hload_eq, hkeeps⟩ := spec_pair_iff.mp hload
  obtain ⟨a, ha⟩ := hstr (toStr "keystore2/src/raw_device.rs:157: load_key_entry failed.")
  obtain ⟨s, hs⟩ := hfmt a
  cases r with
  | Ok v =>
    have hctx := hkeeps s
    unfold stringCtx at hctx
    unfold lookup_from_desc utils.AID_KEYSTORE
    simp [hk, lift, hload_eq, ha, hs, core.hint.must_use, hctx]
  | Err x =>
    obtain ⟨e, he, hroot⟩ := hkeeps s
    unfold stringCtx at he
    unfold lookup_from_desc utils.AID_KEYSTORE
    simp [hk, lift, hload_eq, ha, hs, core.hint.must_use, he]
    exact ⟨⟨s, he⟩, hroot⟩

end keystore2.raw_device.KeyMintDevice

namespace Keystore2Verify.RawDevice
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open android_system_keystore2.aidl.android.system.keystore2
open raw_device.KeyMintDevice renaming
  internal_descriptor → internalDescriptor, lookup_from_desc → lookupFromDesc
open raw_device.KeyMintDevice.lookup_from_desc.closure.Insts
  renaming CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError → lookupCheck
open database.KeystoreDB renaming load_key_entry → loadKeyEntry

/-- conditional: if `load_key_entry` fails with `er` (a panic, for example when the lock of the
key id lock set or of the watchdog state is poisoned), `lookup_from_desc` fails with `er`, before
the context is added. Hypotheses: the external constant `AID_KEYSTORE` is `k`, passed as an `i64`
(the value is kept), and the failure of `load_key_entry`.
Intent: the code raw_device.rs:156-157 (the lookup calls `load_key_entry` and does not catch a
panic). -/
theorem lookup_from_desc_fails (db : database.KeystoreDB)
    (key_desc : KeyDescriptor.KeyDescriptor) (key_type : database.KeyType) (k : Std.U32)
    (hk : rustutils.android.users.AID_KEYSTORE = ok k) (er : Error)
    (hload : loadKeyEntry lookupCheck db key_desc key_type database.KeyEntryLoadBits.KM
      (UScalar.hcast .I64 k) () = fail er) :
    lookupFromDesc db key_desc key_type = fail er := by
  unfold lookupFromDesc utils.AID_KEYSTORE
  simp [hk, lift, hload]

end Keystore2Verify.RawDevice
