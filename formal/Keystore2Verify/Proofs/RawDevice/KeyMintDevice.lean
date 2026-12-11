import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore

namespace Keystore2Verify.RawDevice
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open android_system_keystore2.aidl.android.system.keystore2
open raw_device.KeyMintDevice renaming
  internal_descriptor → internalDescriptor, lookup_from_desc → lookupFromDesc
open raw_device.KeyMintDevice.lookup_from_desc.closure.Insts
  renaming CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError → lookupCheck
open database.KeystoreDB renaming load_key_entry → loadKeyEntry

/-- exact: The internal lookup callback grants the database load for every descriptor and grant set.
Intent: raw_device.rs:150-157. -/
theorem lookup_from_desc_callback (c : raw_device.KeyMintDevice.lookup_from_desc.closure)
    (key : KeyDescriptor.KeyDescriptor) (grants : Option permission.KeyPermSet) :
    raw_device.KeyMintDevice.lookup_from_desc.closure.Insts.CoreOpsFunctionFnOncePairShared0KeyDescriptorOptionKeyPermSetResultTupleError.call_once
      c (key, grants) = ok (.Ok ()) := by
  unfold raw_device.KeyMintDevice.lookup_from_desc.closure.Insts.CoreOpsFunctionFnOncePairShared0KeyDescriptorOptionKeyPermSetResultTupleError.call_once
  unfold raw_device.KeyMintDevice.lookup_from_desc.closure.Insts.CoreOpsFunctionFnMutPairShared0KeyDescriptorOptionKeyPermSetResultTupleError.call_mut
  unfold raw_device.KeyMintDevice.lookup_from_desc.closure.Insts.CoreOpsFunctionFnPairShared0KeyDescriptorOptionKeyPermSetResultTupleError.call
  simp

/-- conditional: `internal_descriptor alias` returns the key descriptor with the domain `APP` (0),
the namespace `AID_KEYSTORE` (1017, the uid of keystore), the alias `alias` and no blob.
Hypothesis: the assumption about the two constants `Domain::APP` and `AID_KEYSTORE`
(`DomainAppAidKeystoreSpec`).
Intent: the body and doc comment of `internal_descriptor` (raw_device.rs:140-148): keys that
keystore2 owns are stored in the `APP` domain under its own uid. -/
theorem internal_descriptor_value (h : ExternalsMore.DomainAppAidKeystoreSpec) (alias_ : String) :
    internalDescriptor alias_ =
      ok { domain := 0#i32, nspace := 1017#i64, «alias» := some alias_, blob := none } := by
  sorry

/-- conditional: if `load_key_entry` (with the load bits `KM`, as `AID_KEYSTORE`, and a permission
check that always succeeds) returns an entry, `lookup_from_desc` returns it, and the database that
`load_key_entry` returned. Hypotheses: the external constant `AID_KEYSTORE` is `k`, passed as an
`i64` (the value is kept), and the outcome of `load_key_entry` (a database read that may sleep and
retry); `format` and `from_str_nonconst` do not fail. String context preserves the successful
load. `load_key_entry` sleeps and retries for as long as the key is locked
(database.rs:2354-2372), and it waits for the lock on the key id (database.rs:599-606), so a run
may not return; such a run is not stated (idealisation I7).
Intent: raw_device.rs:150-157 returns the guard and entry from the internal key lookup. -/
theorem lookup_from_desc_ok (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : ExternalsMore.AnyWalkedCtxSpec (fun _ => False) root (database.KeyIdGuard × database.KeyEntry))
    (db db1 : database.KeystoreDB) (key_desc : KeyDescriptor.KeyDescriptor)
    (key_type : database.KeyType) (k : Std.U32)
    (hk : rustutils.android.users.AID_KEYSTORE = ok k)
    (v : database.KeyIdGuard × database.KeyEntry)
    (hload : loadKeyEntry lookupCheck db key_desc key_type database.KeyEntryLoadBits.KM
      (UScalar.hcast .I64 k) () =
      ok (.Ok v, db1)) :
    lookupFromDesc db key_desc key_type = ok (.Ok v, db1) := by
  sorry

/-- conditional: if `load_key_entry` returns an error `e`, `lookup_from_desc` returns an error with
the same root cause, and the database that `load_key_entry` returned. Hypotheses: the external
constant `AID_KEYSTORE` is `k`, passed as an `i64` (the value is kept), and the outcome of
`load_key_entry`; `format` and `from_str_nonconst` do not fail. The cause chain of `e` is stable
and terminates, and String context preserves its root. A run of `load_key_entry` that does not
return (it retries while
the key is locked, database.rs:2354-2372) is not stated (idealisation I7).
Intent: raw_device.rs:156-157 adds context to the error returned by `load_key_entry`. -/
theorem lookup_from_desc_err (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hany : ExternalsMore.AnyWalkedCtxSpec walks root (database.KeyIdGuard × database.KeyEntry))
    (db db1 : database.KeystoreDB) (key_desc : KeyDescriptor.KeyDescriptor)
    (key_type : database.KeyType) (k : Std.U32)
    (hk : rustutils.android.users.AID_KEYSTORE = ok k)
    (e : anyhow.Error) (hwalk : walks e)
    (hload : loadKeyEntry lookupCheck db key_desc key_type database.KeyEntryLoadBits.KM
      (UScalar.hcast .I64 k) () =
      ok (.Err e, db1)) :
    ∃ e', lookupFromDesc db key_desc key_type = ok (.Err e', db1) ∧ root e' = root e := by
  sorry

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
  sorry
