/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Globals.Devices
import Keystore2Verify.Proofs.Externals.Satisfiable

/-!
# Regression test: `StrongCloneAssumption` is forward-only

`StrongCloneAssumption` constrains only the clone of an issued handle whose weak count is at most
`0xfffff`. It states no converse on the runs that return: a `clone` that returns `ok d` for an
unissued handle, or for a handle over the count limit, still satisfies it, so that `devices_spec`
and the other users of `StrongCloneSpec` need no premise about handles that are not issued.

This file checks:
1. A returning `clone` satisfies the assumption for an over-limit handle and for an unissued one.
2. `devices_spec` applies under the forward-only `StrongCloneSpec`, with no converse.
3. The assumption is satisfiable for every `issued`, `ident` and `weak`.
-/

namespace Keystore2Verify.Tests.GlobalsStrongCloneForward
open Aeneas Aeneas.Std Result keystore2 keystore2.globals
open Keystore2Verify.Globals

/-- The returning `clone` satisfies the assumption although every handle is over the limit. -/
theorem admits_over_limit_return :
    StrongCloneAssumption (H := Nat) (β := Nat)
      (fun _ => True) id (fun _ => 0x100000) (fun d => ok d) := by
  intro _ _ hw
  dsimp only at hw
  omega

/-- The returning `clone` satisfies the assumption although no handle is issued. -/
theorem admits_unissued_return :
    StrongCloneAssumption (H := Nat) (β := Nat)
      (fun _ => False) id (fun _ => 0x100000) (fun d => ok d) :=
  fun _ hd => hd.elim

/-- `devices_spec` applies under the forward-only `StrongCloneSpec`, with no converse premise. -/
theorem devices_spec_applies {T : Type _} {β : Type} (inst : binder.FromIBinder T)
    (ents : Entries database.Uuid (Device T))
    (elems : Vals database.Uuid (Device T) → List (Device T))
    (hvals : DevicesValuesSpec ents elems) (hnext : DevicesValuesNextSpec elems)
    (hmap : DevicesMapSpec inst) (hmapnext : DevicesMapNextSpec inst)
    (issued : binder.Strong T → Prop) (ident : binder.Strong T → β)
    (weak : binder.Strong T → Nat)
    (self : DevicesMap T) (hlen : (ents self.devices_by_uuid).length ≤ Std.Usize.max)
    (hdev : ents self.devices_by_uuid ≠ [] →
      ∀ d, issued d → weak d ≤ 0xfffff →
        ∃ d', binder.Strong.Insts.CoreCloneClone.clone inst d = ok d' ∧ issued d' ∧
          ident d' = ident d)
    (hp : ∀ e ∈ ents self.devices_by_uuid, issued e.2.1)
    (hweak : ∀ e ∈ ents self.devices_by_uuid, weak e.2.1 ≤ 0xfffff) :
    DevicesMap.devices inst self ⦃ (result : alloc.vec.Vec (binder.Strong T × SecLevel)) =>
      (∀ x ∈ result.val, issued x.1) ∧
      (result.val.map fun x => (ident x.1, x.2)).Perm
        ((ents self.devices_by_uuid).map fun e => (ident e.2.1, e.2.2.securityLevel)) ⦄ :=
  DevicesMap.devices_spec inst ents elems hvals hnext hmap hmapnext issued ident weak self hlen
    hdev hp hweak

/-- The assumption is satisfiable for every `issued`, `ident` and `weak`. -/
theorem premises_consistent (H β : Type) (issued : H → Prop) (ident : H → β) (weak : H → Nat) :
    ∃ clone, StrongCloneAssumption issued ident weak clone :=
  WitnessB2.strong_clone_satisfiable H β issued ident weak

end Keystore2Verify.Tests.GlobalsStrongCloneForward
