/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Utils.KeyCharacteristicsToInternal

/-!
# Backward-compatibility derivations for strengthened specification theorems

Each theorem in this module restates the previous (weaker) version of a tightened specification
theorem and derives it directly from the strengthened version without unfolding the extracted
function body. This mechanically witnesses that every tightening is strictly stronger than the
statement it replaced.
-/

namespace Keystore2Verify.Compat.PreviousStatements

section UtilsKeyCharacteristicsToInternal
open Aeneas Aeneas.Std Result
open keystore2 keystore2.utils
open Keystore2Verify.Utils
open utils.key_characteristics_to_internal
open core.iter.adapters
open alloc.vec
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open closure.closure.Insts renaming CoreOpsFunctionFnMutTupleKeyParameterKeyParameter → innerFnMut

/-- Previous statement of `keystore2.utils.key_characteristics_to_internal_spec` (with the
unconditional `size_of` / capacity triple), derived directly from the tightened statement whose
capacity guard applies only when the flattened authorizations are non-empty. -/
theorem key_characteristics_to_internal_spec_prev
    (key_characteristics : Vec KeyCharacteristics.KeyCharacteristics)
    (srcI : KcInner → into_iter.IntoIter KeyParameter.KeyParameter)
    (fnI : KcInner → closure.closure)
    (src : KcFlatMap → into_iter.IntoIter KeyCharacteristics.KeyCharacteristics)
    (fn : KcFlatMap → closure) (front : KcFlatMap → Option KcInner) (valid : KcFlatMap → Prop)
    (hmapDef : MapDefaultSpec innerFnMut srcI fnI) (hmapNext : MapNextSpec innerFnMut srcI fnI)
    (hflatDef : FlatMapDefaultSpec src fn front valid)
    (hflatNext : FlatMapNextSpec src fn front valid)
    (hconv : Keystore2Verify.KeyParameter.ValueFromKmParamContract)
    (sz : Std.Usize) (hsz : core.mem.size_of key_parameter.KeyParameter = ok sz)
    (hpos : 0 < sz.val)
    (hbound :
      max 4 (2 * (key_characteristics.val.flatMap (fun kc => kc.authorizations.val)).length) *
        sz.val ≤ Std.Isize.max) :
    key_characteristics_to_internal key_characteristics
      ⦃ (result : Vec key_parameter.KeyParameter) =>
      List.Forall₂ (fun (ckp : KeyCharacteristics.KeyCharacteristics × KeyParameter.KeyParameter)
          (r : key_parameter.KeyParameter) =>
        Keystore2Verify.KeyParameter.DecodesTo ckp.2 r.value ∧
          r.security_level = ckp.1.securityLevel)
        (key_characteristics.val.flatMap
          (fun kc => (kc.authorizations).val.map (fun kp => (kc, kp)))) result.val ⦄ :=
  key_characteristics_to_internal_spec key_characteristics srcI fnI src fn front valid
    hmapDef hmapNext hflatDef hflatNext hconv (fun _ => ⟨sz, hsz, hpos, hbound⟩)

end UtilsKeyCharacteristicsToInternal

end Keystore2Verify.Compat.PreviousStatements
