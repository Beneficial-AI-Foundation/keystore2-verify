import Keystore2Verify.Specs.Defs.Globals

namespace Keystore2Verify.Globals
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals
open database.Uuid.Insts

/-- dropped effect: an entry of `devices_by_uuid` that the insert replaces, a device handle
(`Strong<T>`) with its hardware info, is dropped (globals.rs:134), which releases its Binder handle
(`Strong<dyn IKeyMintDevice>` for keystore2's map, globals.rs:154); the model does not represent
the drop (idealisation I1).
conditional: `insert` makes the key `uuid` from the requested level `sec` with
`Uuid::from`, binds `uuid` to `(dev, hw)` in `devices_by_uuid`, and binds `sec` to `uuid` in
`uuid_by_sec_level`. Every other entry of both maps stays, and an entry that had the same key is
replaced. The security level in `hw` need not equal `sec`. The statement names the key as the
result of the translated function `Uuid::from`; that function is outside this file. Hypotheses:
the assumptions for `HashMap::insert` on both maps, read through `entsD` and `entsS`; the drop of
the replaced device entry returns (`drops old` for the entry `old` that `devices_by_uuid` binds to
the key, an observation of this call, as for the drop of a key id guard): dropping a `Strong<T>`
runs the destructor of `T`, which for a generic `T` need not return, so the statement is for the
runs in which it returns. When the map has no entry with that key, nothing is dropped and the
premise holds for every `drops`.
Each map has one entry per key, so `MapUpdate` fixes the entries of the new maps up to their order.
The device type `T` is universe-polymorphic, so the statement covers keystore2's
`dyn IKeyMintDevice`.
Intent: the caller `connect_keymint` (globals.rs:350) records the device so that `dev_by_sec_level`
and `devices` find exactly one entry for it. -/
theorem DevicesMap_insert {T : Type _} (inst : binder.FromIBinder T)
    (entsD : Entries database.Uuid (Device T)) (entsS : Entries SecLevel database.Uuid)
    (hD : DevicesInsertSpec entsD) (hS : SecLevelInsertSpec entsS)
    (self : globals.DevicesMap T) (sec : SecLevel) (dev : binder.Strong T) (hw : KmHwInfo)
    (drops : Device T → Prop)
    (hdrop : ∀ uuid old, CoreConvertFromSecurityLevel.from sec = ok uuid →
      (uuid, old) ∈ entsD self.devices_by_uuid → drops old) :
    ∃ uuid m m', CoreConvertFromSecurityLevel.from sec = ok uuid ∧
      globals.DevicesMap.insert inst self sec dev hw =
        ok { devices_by_uuid := m, uuid_by_sec_level := m' } ∧
      MapUpdate entsD self.devices_by_uuid m uuid (dev, hw) ∧
      MapUpdate entsS self.uuid_by_sec_level m' sec uuid := by
  sorry

end Keystore2Verify.Globals
