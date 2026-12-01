import Keystore2Verify.Specs.Defs.Globals

namespace Keystore2Verify.Globals
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals

/-- conditional: if `uuid` is a key of `devices_by_uuid` with the device `dev` and the hardware
information `hw`, the function returns `Some((dev, hw, uuid))`: clones of the stored values and
the requested UUID. The map is not changed (the Rust takes `&self`). Hypotheses: the assumptions for
`HashMap::get` on `devices_by_uuid` (read through `ents`), for the clone of the binder handle and
for the clone of the hardware information.
The device handle is a clone: it is stated through the Binder object `ident` it refers to, for a
stored handle that satisfies `issued` (a handle that `FromIBinder::try_from` or the generated
`new_binder` returned) and whose native Binder objects (the
`AIBinder` and the `IBinder` it holds) have at most `0xfffff` weak references during the clone
(`weak`): above it libutils terminates the process,
and that run is not stated (a resource limit, idealisation I5). The device type `T` is
universe-polymorphic, so the statement covers keystore2's `dyn IKeyMintDevice`.
Intent: the caller `get_keymint_dev_by_uuid` (globals.rs:360-367) returns the device registered for
the UUID, and Binder calls on the clone reach that device. -/
theorem DevicesMap_dev_by_uuid_found {T : Type _} {β : Type} (inst : binder.FromIBinder T)
    (ents : Entries database.Uuid (Device T)) (hget : DevicesGetSpec ents)
    (issued : binder.Strong T → Prop) (ident : binder.Strong T → β)
    (weak : binder.Strong T → Nat)
    (hdev : StrongCloneSpec inst issued ident weak) (hhw : KmHwInfoCloneSpec)
    (self : globals.DevicesMap T) (uuid : database.Uuid) (dev : binder.Strong T) (hw : KmHwInfo)
    (h : (uuid, (dev, hw)) ∈ ents self.devices_by_uuid) (hp : issued dev)
    (hweak : weak dev ≤ 0xfffff) :
    ∃ dev', globals.DevicesMap.dev_by_uuid inst self uuid = ok (some (dev', hw, uuid)) ∧
      issued dev' ∧ ident dev' = ident dev := by
  sorry

/-- conditional: if `uuid` is not a key of `devices_by_uuid`, the function returns `None`. The
only hypothesis is the assumption for `HashMap::get` on `devices_by_uuid`. The device type `T` is
universe-polymorphic, so the statement covers keystore2's `dyn IKeyMintDevice`.
Intent: the caller `get_keymint_dev_by_uuid` (globals.rs:356-369: a UUID that is not cached gives
no device, and the caller reports an error). -/
theorem DevicesMap_dev_by_uuid_missing {T : Type _} (inst : binder.FromIBinder T)
    (ents : Entries database.Uuid (Device T)) (hget : DevicesGetSpec ents)
    (self : globals.DevicesMap T) (uuid : database.Uuid)
    (h : ∀ v, (uuid, v) ∉ ents self.devices_by_uuid) :
    globals.DevicesMap.dev_by_uuid inst self uuid = ok none := by
  sorry

end Keystore2Verify.Globals
