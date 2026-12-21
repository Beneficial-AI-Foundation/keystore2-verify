/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.SwKeyblob

/-!
# Definitions for the statements about the equality of `sw_keyblob::KeyBlob`

The equality of two key blobs compares the key material and the two lists of key parameters.
The file adds one assumption about an external function (the equality of two `KeyParameter`
values). Nothing here is an axiom.
-/

namespace Keystore2Verify.SwKeyblob
open Aeneas Aeneas.Std Result keystore2
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open KeyParameter.KeyParameter.Insts.CoreCmpPartialEqKeyParameter renaming eq → keyParamEq

/-- Assumption about an external function, over the function `eq`: `eq x y` never panics, and it
returns `true` exactly when `x = y`.
Domain: every two KeyMint parameters; call sites: all translated uses (not restricted). -/
def KeyParameterEqAssumption (eq : KeyParam → KeyParam → Result Bool) : Prop :=
  ∀ x y, ∃ r, eq x y = ok r ∧ (r = true ↔ x = y)

/-- Assumption about an external function: `PartialEq::eq` on two KeyMint AIDL `KeyParameter`
values. It is `KeyParameterEqAssumption` at the extracted symbol. Source: the AIDL stand-in derives
`PartialEq` for `KeyParameter`, and a derived equality compares each field (the tag, an `i32`,
and the value, a union of integers, booleans, AIDL enums and byte vectors, compared variant and
payload).
Domain: every two KeyMint parameters; call sites: all translated uses (not restricted). -/
def KeyParameterEqSpec : Prop :=
  KeyParameterEqAssumption keyParamEq

end Keystore2Verify.SwKeyblob
