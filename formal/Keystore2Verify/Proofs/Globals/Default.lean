/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Globals
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::globals::DevicesMap` (`default`)

The handwritten `Default` of `DevicesMap` builds a map of devices by UUID and a map of UUIDs by
security level, both empty.

Source: "keystore2/src/globals.rs"
-/

namespace keystore2.globals.DevicesMap.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Globals

/-- **Spec theorem for `keystore2::globals::{impl core::default::Default for
keystore2::globals::DevicesMap<T>}::default`**

conditional: the default `DevicesMap` has two maps with no entry. Hypotheses: the assumption for
`HashMap::new`, which makes `devices_by_uuid`, and the assumption for `Default::default`, which
makes `uuid_by_sec_level`.
Premise `HasherSeeded`: the hasher seed of the thread is available. The device type `T` is
universe-polymorphic, so the statement covers keystore2's `dyn IKeyMintDevice` (`KEY_MINT_DEVICES`,
globals.rs:153-155).
Intent: the handwritten `Default` of the Rust type builds empty maps; Rust panics instead when the
OS gives no random seed, so the statement takes `HasherSeeded`. -/
@[step]
theorem default_spec {T : Type _} (inst : binder.FromIBinder T)
    (entsD : Entries database.Uuid (Device T)) (entsS : Entries SecLevel database.Uuid)
    (hD : HashMapNewEmptySpec database.Uuid (Device T) entsD)
    (hS : HashMapDefaultEmptySpec SecLevel database.Uuid entsS)
    (hseed : ExternalsMore.HasherSeeded) :
    default inst ⦃ (result : DevicesMap T) =>
      entsD result.devices_by_uuid = [] ∧ entsS result.uuid_by_sec_level = [] ⦄ := by
  have hD_spec :
      std.collections.hash.map.HashMapKVRandomStateGlobal.new database.Uuid (Device T)
        ⦃ (hm : HMap database.Uuid (Device T)) => entsD hm = [] ⦄ :=
    SpecStyle.spec_iff_ok.mpr (hD.2 hseed)
  have hS_spec :
      std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default SecLevel
        database.Uuid std.hash.random.RandomState.Insts.CoreDefaultDefault
        ⦃ (hm1 : HMap SecLevel database.Uuid) => entsS hm1 = [] ⦄ :=
    SpecStyle.spec_iff_ok.mpr (hS.2 hseed)
  unfold default
  step*

end keystore2.globals.DevicesMap.Insts.CoreDefaultDefault
