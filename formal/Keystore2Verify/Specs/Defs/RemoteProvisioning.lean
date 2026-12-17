/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore

/-!
# Definitions for the statements about `remote_provisioning.rs`

The meaning of a result of a system property read, the key parameters that make a key
asymmetric, and the assumption about the external function `Iterator::any` that
`is_asymmetric_key` calls on a slice iterator. Nothing here is an axiom.
-/

namespace Keystore2Verify.RemoteProvisioning
open Aeneas Aeneas.Std Result keystore2
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- A boolean property read: the value if the read succeeded, and `false` if it failed. -/
def propBool {E : Type} : core.result.Result Bool E → Bool
  | .Ok b => b
  | .Err _ => false

/-- The key parameter is `Tag::ALGORITHM` (268435458) with the value `Algorithm(a)`, and `a` is
RSA (1), EC (3) or ML_DSA (4). These are the numbers that the generated code uses. -/
def IsAsymParam (p : KeyParameter.KeyParameter) : Prop :=
  p.tag = 268435458#i32 ∧
  ∃ a, p.value = KeyParameterValue.KeyParameterValue.Algorithm a ∧
    (a = 1#i32 ∨ a = 3#i32 ∨ a = 4#i32)

/-- Assumption about an external function: `Default::default` of the KeyMint AIDL enum
`SecurityLevel` returns 0, `SecurityLevel::SOFTWARE`. Source: the AIDL stand-in
`declare_binder_enum!` (fvs-harness/binder/src/lib.rs:471, `#[derive(Default)]` on the newtype
over `i32`), as in the real `binder` crate, and SecurityLevel.aidl:38 (`SOFTWARE = 0`).
The call is the derived `Default` of `RemProvState` (remote_provisioning.rs:43).
Domain: the constant; call sites: all translated uses (not restricted). -/
def SecurityLevelDefaultSpec : Prop :=
  ExternalsMore.AidlConstAssumption SecurityLevel.SecurityLevel.Insts.CoreDefaultDefault.default
    (0#i32 : SecurityLevel.SecurityLevel)

/-- The elements that a slice iterator has left: those of its slice from its position on. -/
def remaining {T : Type} (it : core.slice.iter.Iter T) : List T := List.drop it.i it.slice.val

/-- Assumption about an external function, over the function `any` and the closure instance
`inst`: if the closure with the state `c` returns `(p x, c)` for each remaining element `x` (a
predicate `p` that leaves the state unchanged and never fails), then `any it c` never panics, and
it returns `true` exactly when some remaining element satisfies `p`. The returned iterator has
left the elements after the first one that satisfies `p`, or none if no element does. The
predicate must be total and leave the closure state unchanged: a closure that fails or changes its
state is outside this assumption. `any` takes the closure by value and drops it when it returns,
so the assumption is stated only for a closure type in `ExternalsMore.DropSafe`.
Source: `core/src/slice/iter/macros.rs`, `Iterator::any` of a slice iterator (`while let Some(x) =
self.next() { if f(x) { return true; } } false`).
Record `ks2-ext-core-slice-iter-iter-insts-coreitertraitsiteratoriteratorsharedat-any`.
The closures are those of `is_asymmetric_key` (remote_provisioning.rs:76, it captures nothing),
`augment_legacy_characteristics_file_with_key_characteristics` (legacy_importer.rs:906) and
`AuthTokenEntry::satisfies` (database.rs:888); the last two capture shared references.
Domain: total predicates that leave the closure state unchanged, at closure types in `DropSafe`;
call sites: database.rs:888; legacy_importer.rs:906; remote_provisioning.rs:76 (through
`CoreSliceIterAnySpec`). -/
def IterAnyAssumption {T F : Type} (inst : core.ops.function.FnMut F T Bool)
    (any : core.slice.iter.Iter T → F → Result (Bool × core.slice.iter.Iter T)) : Prop :=
  ExternalsMore.DropSafe F → ∀ (it : core.slice.iter.Iter T) (c : F) (p : T → Bool),
    (∀ x ∈ remaining it, inst.call_mut c x = ok (p x, c)) →
    ∃ it', any it c = ok ((remaining it).any p, it') ∧
      remaining it' = ((remaining it).dropWhile (fun x => !p x)).drop 1

/-- The closed instance of `IterAnyAssumption` for `Iter::any` of a slice iterator (record
`ks2-ext-core-slice-iter-iter-insts-coreitertraitsiteratoriteratorsharedat-any`), for every closure
instance `inst`.
Domain: total predicates that leave the closure state unchanged, at closure types in `DropSafe`;
call sites: database.rs:888; legacy_importer.rs:906; remote_provisioning.rs:76. -/
def CoreSliceIterAnySpec {T F : Type} (inst : core.ops.function.FnMut F T Bool) : Prop :=
  IterAnyAssumption inst
    (core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any inst)

/-- The shape of an assumption about `String::is_empty`, over the function `is_empty`: the call
never panics and returns `true` exactly for the empty string.
Domain: every `String`; call sites: remote_provisioning.rs:70 (through `StringIsEmptySpec`). -/
def StringIsEmptyAssumption (is_empty : String → Result Bool) : Prop :=
  ∀ s, is_empty s = ok (decide (s = ""))

/-- Assumption about an external function: `String::is_empty` (record
`ks2-ext-alloc-string-string-is-empty`). It is `StringIsEmptyAssumption` at the extracted symbol.
Source: `alloc/src/string.rs`, `String::is_empty` (`self.len() == 0`: no bytes, which for a Lean
string is the empty string).
Domain: every `String`; call sites: remote_provisioning.rs:70. -/
def StringIsEmptySpec : Prop := StringIsEmptyAssumption alloc.string.String.is_empty

end Keystore2Verify.RemoteProvisioning
