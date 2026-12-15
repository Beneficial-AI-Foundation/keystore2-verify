import Keystore2Verify.Specs.Defs.Globals

/-!
# Spec theorem for `keystore2::globals::DevicesMap::dev_by_sec_level`

`dev_by_sec_level` looks up a device by its security level: it finds the UUID of the level in
`uuid_by_sec_level` and then the device of that UUID with `dev_by_uuid`, and it returns `None` when
the level has no UUID or the UUID has no device. The closure that it passes to `Option::and_then`
is `dev_by_uuid` on the captured map.

Source: "keystore2/src/globals.rs"
-/

namespace keystore2.globals.DevicesMap
open Aeneas Aeneas.Std Result
open Keystore2Verify.Globals

/-- **Spec theorem for `keystore2::globals::{keystore2::globals::DevicesMap<T>}::dev_by_sec_level`**

conditional: if `uuid_by_sec_level` maps `sec_level` to `uuid`, and `devices_by_uuid` maps `uuid`
to the device `dev` with the hardware information `hw`, the function returns
`Some((dev, hw, uuid))`. If `sec_level` is not a key of `uuid_by_sec_level`, the function returns
`None`. If `uuid_by_sec_level` maps `sec_level` to a `uuid` that is not a key of `devices_by_uuid`
(a dangling entry), the function returns `None`. The map is not changed (the Rust takes `&self`).
Hypotheses: the assumptions for `HashMap::get` on `uuid_by_sec_level` (read through `entsS`) and
for `Option::and_then` at the closure of this function, whose `None` case is stated at this closure
(it borrows the map, so dropping it unused runs no code); on the path where `sec_level` has a UUID,
the assumption for `HashMap::get` on `devices_by_uuid` (read through `entsD`); on the path where
that UUID has a device, the assumptions for the clones of the handle and of the hardware
information.
The device handle is a clone: it is stated through the Binder object `ident` it refers to, for a
stored handle that satisfies `issued` (a handle that the generated
`FromIBinder::try_from` or `new_binder` returned) and whose native Binder objects (the
`AIBinder` and the `IBinder` it holds) have at most `0xfffff` weak references during the clone
(`weak`): above it libutils terminates the process,
and that run is not stated (a resource limit, idealisation I5). The device type `T` is
universe-polymorphic, so the statement covers keystore2's `dyn IKeyMintDevice`.
Intent: the caller `get_keymint_device` (globals.rs:345-352) returns the device registered for the
security level, and Binder calls on the clone reach that device; the doc comment of the caller
(globals.rs:338-339: a device from the cache, or else a new connection) and its code
(globals.rs:345-350). -/
@[step]
theorem dev_by_sec_level_spec {T : Type _} {β : Type} (inst : binder.FromIBinder T)
    (entsS : Entries SecLevel database.Uuid) (entsD : Entries database.Uuid (Device T))
    (hS : SecLevelGetSpec entsS) (hand : DevBySecLevelAndThenSpec inst)
    (issued : binder.Strong T → Prop) (ident : binder.Strong T → β)
    (weak : binder.Strong T → Nat)
    (self : DevicesMap T) (sec_level : SecLevel)
    (hD : ∀ uuid, (sec_level, uuid) ∈ entsS self.uuid_by_sec_level → DevicesGetSpec entsD)
    (h_clone : ∀ uuid dev hw, (sec_level, uuid) ∈ entsS self.uuid_by_sec_level →
      (uuid, (dev, hw)) ∈ entsD self.devices_by_uuid →
      StrongCloneSpec inst issued ident weak ∧ KmHwInfoCloneSpec ∧ issued dev ∧
        weak dev ≤ 0xfffff) :
    dev_by_sec_level inst self sec_level ⦃ (result :
        Option (binder.Strong T × KmHwInfo × database.Uuid)) =>
      (∀ uuid dev hw, (sec_level, uuid) ∈ entsS self.uuid_by_sec_level →
        (uuid, (dev, hw)) ∈ entsD self.devices_by_uuid →
        ∃ dev', result = some (dev', hw, uuid) ∧ issued dev' ∧ ident dev' = ident dev) ∧
      ((∀ uuid, (sec_level, uuid) ∉ entsS self.uuid_by_sec_level) → result = none) ∧
      (∀ uuid, (sec_level, uuid) ∈ entsS self.uuid_by_sec_level →
        (∀ v, (uuid, v) ∉ entsD self.devices_by_uuid) → result = none) ⦄ := by
  obtain ⟨oS, hoS, hmemS⟩ := hS self.uuid_by_sec_level sec_level
  cases oS with
  | none =>
    unfold dev_by_sec_level
    simp only [hoS, bind_ok, hand.1 self, WP.spec_ok]
    refine ⟨?_, fun _ => trivial, ?_⟩
    · intro uuid _ _ hinS _
      exact absurd ((hmemS uuid).mpr hinS) (by simp)
    · intro uuid hinS _
      exact absurd ((hmemS uuid).mpr hinS) (by simp)
  | some uuid =>
    have hinS : (sec_level, uuid) ∈ entsS self.uuid_by_sec_level := (hmemS uuid).mp rfl
    have hgetD := hD uuid hinS
    obtain ⟨oD, hoD, hmemD⟩ := hgetD self.devices_by_uuid uuid
    cases oD with
    | none =>
      unfold dev_by_sec_level
      simp [hoS, hand.2.2 uuid self,
        dev_by_sec_level.closure.Insts.CoreOpsFunctionFnOnceTupleShared0UuidOptionTupleStrongKeyMintHardwareInfoUuid.call_once,
        dev_by_uuid, hoD, core.option.Option.map]
      intro uuid1 dev1 hw1 hinS1 hinD1
      have heqS := (hmemS uuid1).mpr hinS1
      injection heqS with hu
      subst hu
      exact absurd ((hmemD (dev1, hw1)).mpr hinD1) (by simp)
    | some p =>
      rcases p with ⟨dev, hw⟩
      have hinD : (uuid, (dev, hw)) ∈ entsD self.devices_by_uuid := (hmemD (dev, hw)).mp rfl
      obtain ⟨hstrong, hhw, hiss, hweak⟩ := h_clone uuid dev hw hinS hinD
      obtain ⟨dev', hdev', hiss', hident'⟩ := hstrong dev hiss hweak
      have hhw' := hhw hw
      unfold dev_by_sec_level
      simp [hoS, hand.2.2 uuid self,
        dev_by_sec_level.closure.Insts.CoreOpsFunctionFnOnceTupleShared0UuidOptionTupleStrongKeyMintHardwareInfoUuid.call_once,
        dev_by_uuid, hoD, core.option.Option.map,
        dev_by_uuid.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PairStrongKeyMintHardwareInfoTupleStrongKeyMintHardwareInfoUuid.call_once,
        hdev', hhw']
      refine ⟨?_, ⟨uuid, hinS⟩, ?_⟩
      · intro uuid1 dev1 hw1 hinS1 hinD1
        have heqS := (hmemS uuid1).mpr hinS1
        injection heqS with hu
        subst hu
        have heqD := (hmemD (dev1, hw1)).mpr hinD1
        injection heqD with hp
        cases hp
        exact ⟨rfl, rfl, hiss', hident'⟩
      · intro uuid1 hinS1
        have heqS := (hmemS uuid1).mpr hinS1
        injection heqS with hu
        subst hu
        exact ⟨dev, hw, hinD⟩

end keystore2.globals.DevicesMap

namespace Keystore2Verify.Globals
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals

open globals.DevicesMap.dev_by_sec_level.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0UuidOptionTupleStrongKeyMintHardwareInfoUuid → bySecLevelFnOnce
in
/-- exact: the closure that `dev_by_sec_level` passes to `Option::and_then` (globals.rs:111)
captures the map, and on a `uuid` it returns what `dev_by_uuid` returns on the map and `uuid`. The
device type `T` is universe-polymorphic.
Intent: the code globals.rs:111 (`.and_then(|uuid| self.dev_by_uuid(uuid))`): the device of a
security level is the device registered under its uuid (the caller `get_keymint_device`,
globals.rs:345-352). -/
theorem DevicesMap_dev_by_sec_level_closure {T : Type _} (inst : binder.FromIBinder T)
    (self : globals.DevicesMap T) (uuid : database.Uuid) :
    (bySecLevelFnOnce inst).call_once self uuid =
      globals.DevicesMap.dev_by_uuid inst self uuid := by
  rfl

end Keystore2Verify.Globals
