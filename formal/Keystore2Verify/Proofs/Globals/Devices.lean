/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Globals
import Keystore2Verify.Proofs.Lemmas.StepAdapters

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
open devices.closure.Insts renaming
  CoreOpsFunctionFnMutTupleShared0PairStrongKeyMintHardwareInfoPairStrongSecurityLevel → devClosure

private lemma devices_iterToList {T : Type _} {β : Type} (inst : binder.FromIBinder T)
    (elems : Vals database.Uuid (Device T) → List (Device T))
    (hnext : DevicesValuesNextSpec elems)
    (hmapnext : DevicesMapNextSpec inst)
    (issued : binder.Strong T → Prop) (ident : binder.Strong T → β)
    (weak : binder.Strong T → Nat)
    (l : List (Device T)) (v : Vals database.Uuid (Device T))
    (acc : List (binder.Strong T × SecLevel))
    (hl : elems v = l)
    (hdev : l ≠ [] → StrongCloneSpec inst issued ident weak)
    (hp : ∀ d ∈ l, issued d.1)
    (hweak : ∀ d ∈ l, weak d.1 ≤ 0xfffff) :
    ∃ out,
      alloc.vec.FromIteratorVec.iterToList
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
          (std.collections.hash.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV
            database.Uuid (Device T))
          (devClosure
            inst))
        ⟨v, ()⟩ acc = ok (acc.reverse ++ out) ∧
      out.length = l.length ∧
      (∀ x ∈ out, issued x.1) ∧
      out.map (fun x => (ident x.1, x.2)) =
        l.map (fun d => (ident d.1, d.2.securityLevel)) := by
  induction l generalizing v acc with
  | nil =>
    obtain ⟨v', hv', _⟩ := (hnext v).1 hl
    refine ⟨[], ?_, rfl, by simp, rfl⟩
    rw [alloc.vec.FromIteratorVec.iterToList]
    simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator,
      hmapnext v (),
      std.collections.hash.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV,
      hv']
  | cons d xs ih =>
    rcases d with ⟨dev, hw⟩
    obtain ⟨v', hv', hrest⟩ := (hnext v).2 (dev, hw) xs hl
    have hstrong := hdev (by simp)
    obtain ⟨dev', hclone, hiss', hident'⟩ :=
      hstrong.1 dev (hp (dev, hw) (by simp)) (hweak (dev, hw) (by simp))
    obtain ⟨out', hout', hlen', hiss_out', hmap_out'⟩ :=
      ih v' ((dev', hw.securityLevel) :: acc) hrest
        (fun _ => hstrong)
        (fun d hd => hp d (List.mem_cons_of_mem _ hd))
        (fun d hd => hweak d (List.mem_cons_of_mem _ hd))
    refine ⟨(dev', hw.securityLevel) :: out', ?_, ?_, ?_, ?_⟩
    · rw [alloc.vec.FromIteratorVec.iterToList]
      simp [core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator,
        hmapnext v (),
        std.collections.hash.map.Values.Insts.CoreIterTraitsIteratorIteratorSharedAV,
        hv',
        devClosure,
        devClosure.call_mut,
        hclone, hout']
    · simp [hlen']
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hiss'
      · exact hiss_out' x hx'
    · simp [hident', hmap_out']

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
  have hvals_spec : _ ⦃ (v : Vals database.Uuid (Device T)) =>
      (elems v).Perm ((ents self.devices_by_uuid).map Prod.snd) ⦄ :=
    Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hvals self.devices_by_uuid)
  have hmap_spec : ∀ (v : Vals database.Uuid (Device T)),
      _ ⦃ (m : core.iter.adapters.map.Map (Vals database.Uuid (Device T)) (devices.closure T)) =>
        m = ⟨v, ()⟩ ⦄ :=
    fun v => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hmap v ())
  unfold devices
  step as ⟨v, hperm⟩
  step as ⟨m, hm⟩
  subst hm
  have hdev_v : elems v ≠ [] → StrongCloneSpec inst issued ident weak := by
    intro hne
    apply hdev
    intro hempty
    simp only [hempty, List.map_nil, List.perm_nil] at hperm
    exact hne hperm
  have hp_v : ∀ d ∈ elems v, issued d.1 := by
    intro d hd
    have hd' : d ∈ (ents self.devices_by_uuid).map Prod.snd := hperm.subset hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd'
    exact hp e he
  have hweak_v : ∀ d ∈ elems v, weak d.1 ≤ 0xfffff := by
    intro d hd
    have hd' : d ∈ (ents self.devices_by_uuid).map Prod.snd := hperm.subset hd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hd'
    exact hweak e he
  obtain ⟨out, hout, hlen_out, hiss_out, hmap_out⟩ :=
    devices_iterToList inst elems hnext hmapnext issued ident weak (elems v) v [] rfl
      hdev_v hp_v hweak_v
  have hlen_bound : out.length ≤ Std.Usize.max := by
    rw [hlen_out, hperm.length_eq, List.length_map]
    exact hlen
  have hiter_spec : _ ⦃ (l : List (binder.Strong T × SecLevel)) => l = out ⦄ :=
    Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (by simpa using hout)
  dsimp only [core.iter.traits.iterator.Iterator.collect.default,
    core.iter.traits.collect.FromIteratorVec, alloc.vec.FromIteratorVec.from_iter,
    core.iter.traits.collect.IntoIterator.Blanket.into_iter]
  step as ⟨l, hl⟩
  subst hl
  simp only [hlen_bound, ↓reduceDIte]
  step*
  have hval : (alloc.vec.Vec.from l hlen_bound).val = l := by
    simp only [alloc.vec.Vec.from, alloc.vec.Vec.val, Slice.from_val]
  rw [hval]
  refine ⟨fun x hx => hiss_out x hx, ?_⟩
  rw [hmap_out]
  simpa [List.map_map, Function.comp_def] using
    hperm.map (fun d : Device T => (ident d.1, d.2.securityLevel))

end keystore2.globals.DevicesMap

namespace keystore2.globals.DevicesMap.devices.closure.Insts
namespace CoreOpsFunctionFnMutTupleShared0PairStrongKeyMintHardwareInfoPairStrongSecurityLevel
open Aeneas Aeneas.Std Result
open Keystore2Verify.Globals

/-- **Spec theorem for `keystore2::globals::{keystore2::globals::DevicesMap<T>}::devices::{impl
core::ops::function::FnMut<(&'_0 (binder::Strong<T>,
android_hardware_security_keymint::aidl::android::hardware::security::keymint::
KeyMintHardwareInfo::KeyMintHardwareInfo),), (binder::Strong<T>,
android_hardware_security_keymint::aidl::android::hardware::security::keymint::
SecurityLevel::SecurityLevel)> for
keystore2::globals::{keystore2::globals::DevicesMap<T>[TraitClause0]}::devices::
{closure}<'_0, T>}::call_mut`**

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
  have hdev_spec : binder.Strong.Insts.CoreCloneClone.clone inst dev
      ⦃ (dev' : binder.Strong T) => issued dev' ∧ ident dev' = ident dev ⦄ :=
    Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hdev.1 dev hp hweak)
  unfold call_mut
  step*

end CoreOpsFunctionFnMutTupleShared0PairStrongKeyMintHardwareInfoPairStrongSecurityLevel
end keystore2.globals.DevicesMap.devices.closure.Insts
