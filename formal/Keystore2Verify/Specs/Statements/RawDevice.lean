import Keystore2Verify.Proofs.RawDevice.KeyMintDevice

namespace keystore2.raw_device.KeyMintDevice.lookup_from_desc.closure.Insts.CoreOpsFunctionFnOncePairShared0KeyDescriptorOptionKeyPermSetResultTupleError
open Aeneas Aeneas.Std Result
open android_system_keystore2.aidl.android.system.keystore2

recall call_once_spec (c : raw_device.KeyMintDevice.lookup_from_desc.closure)
    (key : KeyDescriptor.KeyDescriptor) (grants : Option permission.KeyPermSet) :
    call_once c (key, grants) ⦃ (result : core.result.Result Unit anyhow.Error) =>
      result = .Ok () ⦄

end keystore2.raw_device.KeyMintDevice.lookup_from_desc.closure.Insts.CoreOpsFunctionFnOncePairShared0KeyDescriptorOptionKeyPermSetResultTupleError

namespace keystore2.raw_device.KeyMintDevice
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.SpecStyle
open android_system_keystore2.aidl.android.system.keystore2
open lookup_from_desc.closure.Insts
  renaming CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError → lookupCheck
open database.KeystoreDB renaming load_key_entry → loadKeyEntry

recall internal_descriptor_spec (h : ExternalsMore.DomainAppAidKeystoreSpec) («alias» : String) :
    internal_descriptor «alias» ⦃ (result : KeyDescriptor.KeyDescriptor) =>
      result =
        { domain := 0#i32, nspace := 1017#i64, «alias» := some «alias», blob := none } ⦄

recall lookup_from_desc_spec (root : anyhow.Error → ErrRoot)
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
          root e = root x ⦄

end keystore2.raw_device.KeyMintDevice

namespace Keystore2Verify.RawDevice

section KeyMintDevice
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open android_system_keystore2.aidl.android.system.keystore2
open raw_device.KeyMintDevice renaming
  internal_descriptor → internalDescriptor, lookup_from_desc → lookupFromDesc
open raw_device.KeyMintDevice.lookup_from_desc.closure.Insts
  renaming CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError → lookupCheck
open database.KeystoreDB renaming load_key_entry → loadKeyEntry

recall lookup_from_desc_fails (db : database.KeystoreDB)
    (key_desc : KeyDescriptor.KeyDescriptor) (key_type : database.KeyType) (k : Std.U32)
    (hk : rustutils.android.users.AID_KEYSTORE = ok k) (er : Error)
    (hload : loadKeyEntry lookupCheck db key_desc key_type database.KeyEntryLoadBits.KM
      (UScalar.hcast .I64 k) () = fail er) :
    lookupFromDesc db key_desc key_type = fail er

end KeyMintDevice

end Keystore2Verify.RawDevice
