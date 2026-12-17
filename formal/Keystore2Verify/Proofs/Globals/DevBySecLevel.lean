/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Globals
import Keystore2Verify.Proofs.Globals.DevByUuid
import Keystore2Verify.Proofs.Lemmas.StepAdapters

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
  have hS_spec : _ ⦃ (oS : Option database.Uuid) =>
      ∀ v, oS = some v ↔ (sec_level, v) ∈ entsS self.uuid_by_sec_level ⦄ :=
    Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hS self.uuid_by_sec_level sec_level)
  unfold dev_by_sec_level
  step as ⟨oS, hmemS⟩
  cases oS with
  | none =>
    have hand_none : _ ⦃ (r : Option (binder.Strong T × KmHwInfo × database.Uuid)) =>
        r = none ⦄ :=
      Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hand.1 self)
    step*
    refine ⟨?_, fun _ => ‹_›, ?_⟩
    · intro uuid _ _ hinS _
      exact absurd ((hmemS uuid).mpr hinS) (by simp)
    · intro uuid hinS _
      exact absurd ((hmemS uuid).mpr hinS) (by simp)
  | some uuid =>
    have hinS : (sec_level, uuid) ∈ entsS self.uuid_by_sec_level := (hmemS uuid).mp rfl
    have hgetD := hD uuid hinS
    rw [hand.2.2 uuid self]
    change dev_by_uuid inst self uuid ⦃ _ ⦄
    step with dev_by_uuid_spec inst entsD hgetD issued ident weak self uuid
      (fun dev hw hinD => h_clone uuid dev hw hinS hinD) as ⟨res, hres_some, hres_none⟩
    refine ⟨?_, fun hnone => absurd hinS (hnone uuid), ?_⟩
    · intro uuid1 dev1 hw1 hinS1 hinD1
      have heqS := (hmemS uuid1).mpr hinS1
      injection heqS with hu
      subst hu
      exact hres_some dev1 hw1 hinD1
    · intro uuid1 hinS1 hnoneD
      have heqS := (hmemS uuid1).mpr hinS1
      injection heqS with hu
      subst hu
      exact hres_none hnoneD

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
