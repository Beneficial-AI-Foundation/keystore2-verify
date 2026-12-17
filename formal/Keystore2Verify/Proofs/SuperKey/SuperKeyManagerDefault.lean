import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Proofs.SuperKey.SkmState

/-!
# Spec theorems for `SuperKeyManager::default`

The derived `Default` of `SuperKeyManager` holds the default `SkmState`: no user keys, an empty
key index and no boot level key cache.

Source: "keystore2/src/super_key.rs"
-/

namespace keystore2.super_key.SuperKeyManager.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey
open std.sync.poison.mutex

/-- **Spec theorem for `keystore2::super_key::{impl core::default::Default for keystore2::super_key::SuperKeyManager}::default`**

conditional: the default `SuperKeyManager` holds the default `SkmState`: no user keys, an
empty key index and no boot level cache. Hypotheses: the same as for the default of `SkmState`.
Premise `HasherSeeded`: the hasher seed of the thread is available.
Intent: the derived `Default` of the Rust type builds empty maps; Rust panics instead when the OS
gives no random seed, so the statement takes `HasherSeeded`. -/
@[step]
theorem default_spec (entsU : UserKeyEntries)
    (entsK : Entries Std.I64 (alloc.sync.Weak SuperKey alloc.alloc.Global))
    (hu : UserKeysEmptySpec entsU) (hk : KeyIndexEmptySpec entsK)
    (hm : OptionDefaultSpec (Mutex boot_level_keys.BootLevelKeyCache))
    (hseed : ExternalsMore.HasherSeeded) :
    «default» ⦃ (result : SuperKeyManager) =>
      entsU result.data.user_keys = [] ∧ entsK result.data.key_index = [] ∧
      result.data.boot_level_key_cache = none ⦄ := by
  unfold OptionDefaultSpec OptionDefaultAssumption at hm
  dsimp [UserKeysEmptySpec, HashMapDefaultEmptySpec, ExternalsMore.HashMapDefaultSpec,
    ExternalsMore.EmptyCollectionAssumption] at hu
  dsimp [KeyIndexEmptySpec, HashMapDefaultEmptySpec, ExternalsMore.HashMapDefaultSpec,
    ExternalsMore.EmptyCollectionAssumption] at hk
  obtain ⟨u, hu_eq, hu_emp⟩ := hu.2 hseed
  obtain ⟨k, hk_eq, hk_emp⟩ := hk.2 hseed
  unfold «default» SkmState.Insts.CoreDefaultDefault.default
  simp [hu_eq, hk_eq, hm, hu_emp, hk_emp]

end keystore2.super_key.SuperKeyManager.Insts.CoreDefaultDefault
