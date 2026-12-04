import Keystore2Verify.Specs.Defs.Globals

namespace Keystore2Verify.Globals
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals
open globals.DevicesMap.Insts
open std.collections.hash.map
open std.collections.hash.map.HashMapKVSGlobal.Insts
open std.hash.random.RandomState

/-- conditional: the default `DevicesMap` has two maps with no entry. Hypotheses: the assumption for
`HashMap::new`, which makes `devices_by_uuid`, and the assumption for `Default::default`, which
makes `uuid_by_sec_level`.
Premise `HasherSeeded`: the hasher seed of the thread is available. The device type `T` is
universe-polymorphic, so the statement covers keystore2's `dyn IKeyMintDevice` (`KEY_MINT_DEVICES`,
globals.rs:153-155).
Intent: the derived `Default` of the Rust type builds empty maps; Rust panics instead when the OS
gives no random seed, so the statement takes `HasherSeeded`. -/
theorem DevicesMap_default {T : Type _} (inst : binder.FromIBinder T)
    (entsD : Entries database.Uuid (Device T)) (entsS : Entries SecLevel database.Uuid)
    (hD : HashMapNewEmptySpec database.Uuid (Device T) entsD)
    (hS : HashMapDefaultEmptySpec SecLevel database.Uuid entsS)
    (hseed : ExternalsMore.HasherSeeded) :
    ∃ d, CoreDefaultDefault.default inst = ok d ∧
      entsD d.devices_by_uuid = [] ∧ entsS d.uuid_by_sec_level = [] := by
  sorry

end Keystore2Verify.Globals
