/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `SkmState::default`

The derived `Default` of `SkmState` builds a state with no user keys, an empty key index and no
boot level key cache.

Source: "keystore2/src/super_key.rs"
-/

namespace keystore2.super_key.SkmState.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey
open std.sync.poison.mutex

/-- **Spec theorem for
`keystore2::super_key::{impl core::default::Default for keystore2::super_key::SkmState}::default`**

conditional: the default `SkmState` has no user keys, an empty key index and no boot level
cache. Hypotheses: the assumptions for `Default::default` of the two maps (read through `entsU` and
`entsK`) and for `Option::default` at `Option<Mutex<BootLevelKeyCache>>`.
Premise `HasherSeeded`: the hasher seed of the thread is available.
Intent: the derived `Default` of the Rust type builds empty maps; Rust panics instead when the OS
gives no random seed, so the statement takes `HasherSeeded`. -/
@[step]
theorem default_spec (entsU : UserKeyEntries)
    (entsK : Entries Std.I64 (alloc.sync.Weak SuperKey alloc.alloc.Global))
    (hu : UserKeysEmptySpec entsU) (hk : KeyIndexEmptySpec entsK)
    (hm : OptionDefaultSpec (Mutex boot_level_keys.BootLevelKeyCache))
    (hseed : ExternalsMore.HasherSeeded) :
    «default» ⦃ (result : SkmState) =>
      entsU result.user_keys = [] ∧ entsK result.key_index = [] ∧
      result.boot_level_key_cache = none ⦄ := by
  have := Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hu.2 hseed)
  have := Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hk.2 hseed)
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hm
  unfold «default»
  step*

end keystore2.super_key.SkmState.Insts.CoreDefaultDefault
