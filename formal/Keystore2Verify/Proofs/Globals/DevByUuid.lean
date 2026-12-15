import Keystore2Verify.Specs.Defs.Globals

/-!
# Spec theorem for `keystore2::globals::DevicesMap::dev_by_uuid`

`dev_by_uuid` looks up a device by its UUID in the map `devices_by_uuid`: it returns clones of the
stored device handle and hardware information with the UUID, or `None` when the UUID is not a key.

Source: "keystore2/src/globals.rs"
-/

namespace keystore2.globals.DevicesMap
open Aeneas Aeneas.Std Result
open Keystore2Verify.Globals

/-- **Spec theorem for `keystore2::globals::{keystore2::globals::DevicesMap<T>}::dev_by_uuid`**

conditional: if `uuid` is a key of `devices_by_uuid` with the device `dev` and the hardware
information `hw`, the function returns `Some((dev, hw, uuid))`: clones of the stored values and
the requested UUID. If `uuid` is not a key of `devices_by_uuid`, the function returns `None`. The
map is not changed (the Rust takes `&self`). Hypotheses: the assumption for `HashMap::get` on
`devices_by_uuid` (read through `ents`); on the path where `uuid` is a key, the assumptions for the
clone of the binder handle and for the clone of the hardware information.
The device handle is a clone: it is stated through the Binder object `ident` it refers to, for a
stored handle that satisfies `issued` (a handle that the generated
`FromIBinder::try_from` or `new_binder` returned) and whose native Binder objects (the
`AIBinder` and the `IBinder` it holds) have at most `0xfffff` weak references during the clone
(`weak`): above it libutils terminates the process,
and that run is not stated (a resource limit, idealisation I5). The device type `T` is
universe-polymorphic, so the statement covers keystore2's `dyn IKeyMintDevice`.
Intent: the caller `get_keymint_dev_by_uuid` (globals.rs:360-367) returns the device registered for
the UUID, and Binder calls on the clone reach that device; a UUID that is not cached gives no
device, and the caller reports an error (globals.rs:356-369). -/
@[step]
theorem dev_by_uuid_spec {T : Type _} {β : Type} (inst : binder.FromIBinder T)
    (ents : Entries database.Uuid (Device T)) (hget : DevicesGetSpec ents)
    (issued : binder.Strong T → Prop) (ident : binder.Strong T → β)
    (weak : binder.Strong T → Nat)
    (self : DevicesMap T) (uuid : database.Uuid)
    (h_clone : ∀ dev hw, (uuid, (dev, hw)) ∈ ents self.devices_by_uuid →
      StrongCloneSpec inst issued ident weak ∧ KmHwInfoCloneSpec ∧ issued dev ∧
        weak dev ≤ 0xfffff) :
    dev_by_uuid inst self uuid ⦃ (result :
        Option (binder.Strong T × KmHwInfo × database.Uuid)) =>
      (∀ dev hw, (uuid, (dev, hw)) ∈ ents self.devices_by_uuid →
        ∃ dev', result = some (dev', hw, uuid) ∧ issued dev' ∧ ident dev' = ident dev) ∧
      ((∀ v, (uuid, v) ∉ ents self.devices_by_uuid) → result = none) ⦄ := by
  obtain ⟨o, ho, hmem⟩ := hget self.devices_by_uuid uuid
  cases o with
  | none =>
    unfold dev_by_uuid
    simp only [ho, bind_ok, core.option.Option.map, WP.spec_ok]
    refine ⟨?_, fun _ => trivial⟩
    intro dev hw hin
    exact absurd ((hmem (dev, hw)).mpr hin) (by simp)
  | some p =>
    rcases p with ⟨dev, hw⟩
    have hin : (uuid, (dev, hw)) ∈ ents self.devices_by_uuid := (hmem (dev, hw)).mp rfl
    obtain ⟨hstrong, hhw, hiss, hweak⟩ := h_clone dev hw hin
    obtain ⟨dev', hdev', hiss', hident'⟩ := hstrong dev hiss hweak
    have hhw' := hhw hw
    unfold dev_by_uuid
    simp [ho, core.option.Option.map,
      dev_by_uuid.closure.Insts.CoreOpsFunctionFnOnceTupleShared0PairStrongKeyMintHardwareInfoTupleStrongKeyMintHardwareInfoUuid.call_once,
      hdev', hhw']
    refine ⟨?_, ?_⟩
    · intro dev1 hw1 hin1
      have heq := (hmem (dev1, hw1)).mpr hin1
      injection heq with hp
      cases hp
      exact ⟨rfl, hiss', hident'⟩
    · exact ⟨dev, hw, hin⟩

end keystore2.globals.DevicesMap
