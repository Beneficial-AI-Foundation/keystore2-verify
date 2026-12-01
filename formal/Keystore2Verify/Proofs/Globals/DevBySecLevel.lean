import Keystore2Verify.Specs.Defs.Globals

namespace Keystore2Verify.Globals
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals

/-- conditional: if `uuid_by_sec_level` maps `sec` to `uuid`, and `devices_by_uuid` maps `uuid` to
the device `dev` with the hardware information `hw`, the function returns `Some((dev, hw, uuid))`.
The map is not changed (the Rust takes `&self`). Hypotheses: the assumptions for `HashMap::get` on
both maps (read through `entsS` and `entsD`), for `Option::and_then` at the closure of this
function, and for the clones of the handle and of the hardware information.
The device handle is a clone: it is stated through the Binder object `ident` it refers to, for a
stored handle that satisfies `issued` (a handle that `FromIBinder::try_from` or the generated
`new_binder` returned) and whose native Binder objects (the
`AIBinder` and the `IBinder` it holds) have at most `0xfffff` weak references during the clone
(`weak`): above it libutils terminates the process,
and that run is not stated (a resource limit, idealisation I5). The device type `T` is
universe-polymorphic, so the statement covers keystore2's `dyn IKeyMintDevice`.
Intent: the caller `get_keymint_device` (globals.rs:345-352) returns the device registered for the
security level, and Binder calls on the clone reach that device. -/
theorem DevicesMap_dev_by_sec_level_found {T : Type _} {β : Type} (inst : binder.FromIBinder T)
    (entsS : Entries SecLevel database.Uuid) (entsD : Entries database.Uuid (Device T))
    (hS : SecLevelGetSpec entsS) (hD : DevicesGetSpec entsD) (hand : DevBySecLevelAndThenSpec inst)
    (issued : binder.Strong T → Prop) (ident : binder.Strong T → β)
    (weak : binder.Strong T → Nat)
    (hdev : StrongCloneSpec inst issued ident weak) (hhw : KmHwInfoCloneSpec)
    (self : globals.DevicesMap T) (sec : SecLevel) (uuid : database.Uuid)
    (dev : binder.Strong T) (hw : KmHwInfo)
    (hs : (sec, uuid) ∈ entsS self.uuid_by_sec_level)
    (hd : (uuid, (dev, hw)) ∈ entsD self.devices_by_uuid) (hp : issued dev)
    (hweak : weak dev ≤ 0xfffff) :
    ∃ dev', globals.DevicesMap.dev_by_sec_level inst self sec = ok (some (dev', hw, uuid)) ∧
      issued dev' ∧ ident dev' = ident dev := by
  sorry

/-- conditional: if `sec` is not a key of `uuid_by_sec_level`, the function returns `None`.
Hypotheses: the assumptions for `HashMap::get` on `uuid_by_sec_level` and for `Option::and_then` at
the closure of this function, whose `None` case is stated at this closure (it borrows the map, so
dropping it unused runs no code). Stated at the device type of keystore2, `dyn IKeyMintDevice`.
Intent: the doc comment of the caller `get_keymint_device` (globals.rs:338-339: a device from the
cache, or else a new connection) and its code (globals.rs:345-350). -/
theorem DevicesMap_dev_by_sec_level_unknown
    (inst : binder.FromIBinder ExternalsMore.KeyMintDevice)
    (entsS : Entries SecLevel database.Uuid) (hS : SecLevelGetSpec entsS)
    (hand : DevBySecLevelAndThenSpec inst)
    (self : globals.DevicesMap ExternalsMore.KeyMintDevice) (sec : SecLevel)
    (hs : ∀ u, (sec, u) ∉ entsS self.uuid_by_sec_level) :
    globals.DevicesMap.dev_by_sec_level inst self sec = ok none := by
  sorry

/-- conditional: if `uuid_by_sec_level` maps `sec` to a `uuid` that is not a key of
`devices_by_uuid` (a dangling entry), the function returns `None`. Hypotheses: the assumptions for
`HashMap::get` on both maps and for `Option::and_then` at the closure of this function, whose
`None` case is stated at this closure (it borrows the map). Stated at the device type of keystore2,
`dyn IKeyMintDevice`.
Intent: the doc comment of the caller `get_keymint_device` (globals.rs:338-339: a device from the
cache, or else a new connection) and its code (globals.rs:345-350). -/
theorem DevicesMap_dev_by_sec_level_dangling
    (inst : binder.FromIBinder ExternalsMore.KeyMintDevice)
    (entsS : Entries SecLevel database.Uuid)
    (entsD : Entries database.Uuid (Device ExternalsMore.KeyMintDevice))
    (hS : SecLevelGetSpec entsS) (hD : DevicesGetSpec entsD) (hand : DevBySecLevelAndThenSpec inst)
    (self : globals.DevicesMap ExternalsMore.KeyMintDevice) (sec : SecLevel) (uuid : database.Uuid)
    (hs : (sec, uuid) ∈ entsS self.uuid_by_sec_level)
    (hd : ∀ v, (uuid, v) ∉ entsD self.devices_by_uuid) :
    globals.DevicesMap.dev_by_sec_level inst self sec = ok none := by
  sorry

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
  sorry

end Keystore2Verify.Globals
