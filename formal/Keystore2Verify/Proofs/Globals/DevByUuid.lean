import Keystore2Verify.Specs.Defs.Globals

namespace Keystore2Verify.Globals
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals

/-- conditional: if `uuid` is a key of `devices_by_uuid` with the device `dev` and the hardware
information `hw`, the function returns `Some((dev, hw, uuid))`: clones of the stored values and
the requested UUID. The map is not changed (the Rust takes `&self`). Hypotheses: the assumptions for
`HashMap::get` on `devices_by_uuid` (read through `ents`), for the clone of the binder handle and
for the clone of the hardware information.
The device handle is a clone: it is stated through the Binder object `ident` it refers to, for a
stored handle that satisfies `proxy` (a generated AIDL handle).
Intent: the caller `get_keymint_dev_by_uuid` (globals.rs:360-367) returns the device registered for
the UUID, and Binder calls on the clone reach that device. -/
theorem DevicesMap_dev_by_uuid_found {T β : Type} (inst : binder.FromIBinder T)
    (ents : Entries database.Uuid (Device T)) (hget : DevicesGetSpec ents)
    (proxy : binder.Strong T → Prop) (ident : binder.Strong T → β)
    (hdev : StrongCloneSpec inst proxy ident) (hhw : KmHwInfoCloneSpec)
    (self : globals.DevicesMap T) (uuid : database.Uuid) (dev : binder.Strong T) (hw : KmHwInfo)
    (h : (uuid, (dev, hw)) ∈ ents self.devices_by_uuid) (hp : proxy dev) :
    ∃ dev', globals.DevicesMap.dev_by_uuid inst self uuid = ok (some (dev', hw, uuid)) ∧
      proxy dev' ∧ ident dev' = ident dev := by
  sorry

/-- conditional: if `uuid` is not a key of `devices_by_uuid`, the function returns `None`. The
only hypothesis is the assumption for `HashMap::get` on `devices_by_uuid`. -/
theorem DevicesMap_dev_by_uuid_missing {T : Type} (inst : binder.FromIBinder T)
    (ents : Entries database.Uuid (Device T)) (hget : DevicesGetSpec ents)
    (self : globals.DevicesMap T) (uuid : database.Uuid)
    (h : ∀ v, (uuid, v) ∉ ents self.devices_by_uuid) :
    globals.DevicesMap.dev_by_uuid inst self uuid = ok none := by
  sorry

end Keystore2Verify.Globals
