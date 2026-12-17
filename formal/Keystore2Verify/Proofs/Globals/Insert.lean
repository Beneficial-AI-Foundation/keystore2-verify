/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Globals
import Keystore2Verify.Proofs.Database.Uuid
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::globals::DevicesMap::insert`

`insert` records a device for a security level: it makes the UUID of the level with `Uuid::from`,
binds the UUID to the device and its hardware information in `devices_by_uuid`, and binds the level
to the UUID in `uuid_by_sec_level`.

Source: "keystore2/src/globals.rs"
-/

namespace keystore2.globals.DevicesMap
open Aeneas Aeneas.Std Result
open Keystore2Verify.Globals
open keystore2.database.Uuid.Insts

/-- **Spec theorem for `keystore2::globals::{keystore2::globals::DevicesMap<T>}::insert`**

dropped effect: an entry of `devices_by_uuid` that the insert replaces, a device handle
(`Strong<T>`) with its hardware info, is dropped (globals.rs:134), which releases its Binder handle
(`Strong<dyn IKeyMintDevice>` for keystore2's map, globals.rs:154); the model does not represent
the drop (idealisation I1).
conditional: `insert` makes the key `uuid` from the requested level `sec_level` with
`Uuid::from`, binds `uuid` to `(dev, hw_info)` in `devices_by_uuid`, and binds `sec_level` to
`uuid` in `uuid_by_sec_level`. Every other entry of both maps stays, and an entry that had the same
key is replaced. The security level in `hw_info` need not equal `sec_level`. The statement names
the key as the result of the translated function `Uuid::from`; that function is outside this file.
Hypotheses: the assumptions for `HashMap::insert` on both maps, read through `entsD` and `entsS`;
the drop of the replaced device entry returns (`drops old` for the entry `old` that
`devices_by_uuid` binds to the key, an observation of this call, as for the drop of a key id
guard): dropping a `Strong<T>` runs the destructor of `T`, which for a generic `T` need not return,
so the statement is for the runs in which it returns. When the map has no entry with that key,
nothing is dropped and the premise holds for every `drops`.
Each map has one entry per key, so `MapUpdate` fixes the entries of the new maps up to their order.
The device type `T` is universe-polymorphic, so the statement covers keystore2's
`dyn IKeyMintDevice`.
Intent: the caller `connect_keymint` (globals.rs:350) records the device so that `dev_by_sec_level`
and `devices` find exactly one entry for it. -/
@[step]
theorem insert_spec {T : Type _} (inst : binder.FromIBinder T)
    (entsD : Entries database.Uuid (Device T)) (entsS : Entries SecLevel database.Uuid)
    (hD : DevicesInsertSpec entsD) (hS : SecLevelInsertSpec entsS)
    (self : DevicesMap T) (sec_level : SecLevel) (dev : binder.Strong T) (hw_info : KmHwInfo)
    (drops : Device T → Prop)
    (hdrop : ∀ uuid old, CoreConvertFromSecurityLevel.from sec_level = ok uuid →
      (uuid, old) ∈ entsD self.devices_by_uuid → drops old) :
    insert inst self sec_level dev hw_info ⦃ (result : DevicesMap T) =>
      ∃ uuid m m', CoreConvertFromSecurityLevel.from sec_level = ok uuid ∧
        result = { devices_by_uuid := m, uuid_by_sec_level := m' } ∧
        MapUpdate entsD self.devices_by_uuid m uuid (dev, hw_info) ∧
        MapUpdate entsS self.uuid_by_sec_level m' sec_level uuid ⦄ := by
  have _ := hdrop
  have hD_spec := fun uuid =>
    (hD.2 self.devices_by_uuid uuid (dev, hw_info)).elim fun _ h =>
      h.elim fun hm ⟨hhm, hupd, _⟩ =>
        Keystore2Verify.SpecStyle.spec_of_ok
          (p := fun (r : Option (Device T) × HMap database.Uuid (Device T)) =>
            MapUpdate entsD self.devices_by_uuid r.2 uuid (dev, hw_info)) hhm hupd
  have hS_spec := fun uuid =>
    (hS.2 self.uuid_by_sec_level sec_level uuid).elim fun _ h =>
      h.elim fun hm1 ⟨hhm1, hupd, _⟩ =>
        Keystore2Verify.SpecStyle.spec_of_ok
          (p := fun (r : Option database.Uuid × HMap SecLevel database.Uuid) =>
            MapUpdate entsS self.uuid_by_sec_level r.2 sec_level uuid) hhm1 hupd
  unfold insert core.convert.IntoFrom.into
  step with Keystore2Verify.StepAdapters.spec_with_eq
    (CoreConvertFromSecurityLevel.from_spec sec_level) as ⟨uuid, huuid, _, _⟩
  step*

end keystore2.globals.DevicesMap
