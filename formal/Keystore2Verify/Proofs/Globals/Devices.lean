import Keystore2Verify.Specs.Defs.Globals

/-!
# Spec theorems for `keystore2::globals::DevicesMap::devices`

`devices` lists every device of `devices_by_uuid` with its security level: it iterates over the
values of the hash map and clones each handle with the security level of its hardware information.
The spec theorems cover the function and the closure that it passes to `Iterator::map`.

Source: "keystore2/src/globals.rs"
-/

namespace keystore2.globals.DevicesMap
open Aeneas Aeneas.Std Result
open Keystore2Verify.Globals

/-- **Spec theorem for `keystore2::globals::{keystore2::globals::DevicesMap<T>}::devices`**

conditional: `devices` returns a `Vec` that holds, in some order, one pair `(dev,
hw.securityLevel)` for each entry `(uuid, (dev, hw))` of `devices_by_uuid`. The order is that of the
iteration of the hash map, which the Rust does not fix, so the statement is about the elements as a
multiset (`List.Perm`); an empty map gives the empty `Vec`. The security level is the one in the
hardware information, which can differ from the key of `uuid_by_sec_level`. The map is not changed
(the Rust takes `&self`). Hypotheses: the assumptions for `HashMap::values`, for `next` of the
`Values` iterator (both read through `ents` and `elems`, the values the iterator has left), and for
`Iterator::map` and for `next` of the `Map` adapter at the closure of this function; that the map
has at most `usize::MAX` entries (the conversion of the list into a `Vec` panics above this); only
when the map has an entry, the assumption for the clone of the binder handle (an empty map runs the
closure zero times, so no handle is cloned).
The device handles are clones: they are stated through the Binder objects `ident` they refer to,
for stored handles that satisfy `issued` (handles that the generated
`FromIBinder::try_from` or `new_binder` returned) and whose native Binder objects
(the `AIBinder` and the `IBinder` it holds) have at most `0xfffff` weak references during their
clones (`weak`): above it libutils terminates the
process, and that run is not stated (a resource limit, idealisation I5). The device type `T` is
universe-polymorphic, so the statement covers keystore2's `dyn IKeyMintDevice`.
Intent: the caller `get_keymint_devices` (globals.rs:372-374) lists every registered device with its
security level. -/
@[step]
theorem devices_spec {T : Type _} {β : Type} (inst : binder.FromIBinder T)
    (ents : Entries database.Uuid (Device T))
    (elems : Vals database.Uuid (Device T) → List (Device T))
    (hvals : DevicesValuesSpec ents elems) (hnext : DevicesValuesNextSpec elems)
    (hmap : DevicesMapSpec inst) (hmapnext : DevicesMapNextSpec inst)
    (issued : binder.Strong T → Prop) (ident : binder.Strong T → β)
    (weak : binder.Strong T → Nat)
    (self : DevicesMap T) (hlen : (ents self.devices_by_uuid).length ≤ Std.Usize.max)
    (hdev : ents self.devices_by_uuid ≠ [] → StrongCloneSpec inst issued ident weak)
    (hp : ∀ e ∈ ents self.devices_by_uuid, issued e.2.1)
    (hweak : ∀ e ∈ ents self.devices_by_uuid, weak e.2.1 ≤ 0xfffff) :
    devices inst self ⦃ (result : alloc.vec.Vec (binder.Strong T × SecLevel)) =>
      (∀ x ∈ result.val, issued x.1) ∧
      (result.val.map fun x => (ident x.1, x.2)).Perm
        ((ents self.devices_by_uuid).map fun e => (ident e.2.1, e.2.2.securityLevel)) ⦄ := by
  sorry

end keystore2.globals.DevicesMap

namespace keystore2.globals.DevicesMap.devices.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStrongKeyMintHardwareInfoPairStrongSecurityLevel
open Aeneas Aeneas.Std Result
open Keystore2Verify.Globals

/-- **Spec theorem for `keystore2::globals::{keystore2::globals::DevicesMap<T>}::devices::{impl core::ops::function::FnMut<(&'_0 (binder::Strong<T>, android_hardware_security_keymint::aidl::android::hardware::security::keymint::KeyMintHardwareInfo::KeyMintHardwareInfo),), (binder::Strong<T>, android_hardware_security_keymint::aidl::android::hardware::security::keymint::SecurityLevel::SecurityLevel)> for keystore2::globals::{keystore2::globals::DevicesMap<T>[TraitClause0]}::devices::{closure}<'_0, T>}::call_mut`**

conditional: the closure that `devices` passes to `Iterator::map` (globals.rs:123), on a stored
pair `(dev, hw_info)`, returns a clone of the handle `dev` with the security level of `hw_info`,
and keeps its (empty) state. The handle is a clone: it is stated through the Binder object `ident`
it refers to, for a handle that satisfies `issued` and whose native Binder objects (the `AIBinder`
and the `IBinder` it holds) have at most `0xfffff` weak references during the clone (`weak`), as in
`devices_spec`. Hypothesis: the assumption about the clone of the binder handle
(`StrongCloneSpec`).
Intent: the code globals.rs:123 (`.map(|(dev, hw_info)| (dev.clone(), hw_info.securityLevel))`)
and the caller `get_keymint_devices` (globals.rs:372-374). -/
@[step]
theorem call_mut_spec {T : Type _} {β : Type} (inst : binder.FromIBinder T)
    (issued : binder.Strong T → Prop) (ident : binder.Strong T → β)
    (weak : binder.Strong T → Nat) (hdev : StrongCloneSpec inst issued ident weak)
    (dev : binder.Strong T) (hw_info : KmHwInfo) (hp : issued dev)
    (hweak : weak dev ≤ 0xfffff) :
    call_mut inst () (dev, hw_info) ⦃ (result :
        (binder.Strong T × SecLevel) × DevicesMap.devices.closure T) =>
      ∃ dev', result = ((dev', hw_info.securityLevel), ()) ∧
        issued dev' ∧ ident dev' = ident dev ⦄ := by
  sorry

end keystore2.globals.DevicesMap.devices.closure.Insts.CoreOpsFunctionFnMutTupleShared0PairStrongKeyMintHardwareInfoPairStrongSecurityLevel
