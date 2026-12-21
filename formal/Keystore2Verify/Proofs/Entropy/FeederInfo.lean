/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.Globals
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `FeederInfo::default`

The default `FeederInfo` has an empty map `last_feed`, so every security level is fed at its first
call.

Source: "keystore2/src/entropy.rs"
-/

namespace keystore2.entropy.FeederInfo.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

/-- **Spec theorem for
`keystore2::entropy::{impl core::default::Default for keystore2::entropy::FeederInfo}::default`**

conditional: the default `FeederInfo` has an empty map `last_feed`. `ents` observes the entries
of the map. Hypotheses: the assumption about `HashMap::default`, and that the hasher seed is
available.
Intent: the feeder (entropy.rs:46-49) feeds a security level with no entry in `last_feed`, so
at the start every level is fed at its first call. -/
@[step]
theorem default_spec
    (ents : std.collections.hash.map.HashMap SecurityLevel.SecurityLevel std.time.Instant
      std.hash.random.RandomState alloc.alloc.Global →
      List (SecurityLevel.SecurityLevel × std.time.Instant))
    (hdef : Globals.HashMapDefaultEmptySpec SecurityLevel.SecurityLevel std.time.Instant ents)
    (hseed : ExternalsMore.HasherSeeded) :
    default ⦃ (result : FeederInfo) =>
      ∃ hm, result = { last_feed := hm } ∧ ents hm = [] ⦄ := by
  obtain ⟨hm, hhm, hempty⟩ := hdef.2 hseed
  unfold default
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hhm as ⟨x, hx⟩
  subst hx
  exact ⟨x, rfl, hempty⟩

end keystore2.entropy.FeederInfo.Insts.CoreDefaultDefault
