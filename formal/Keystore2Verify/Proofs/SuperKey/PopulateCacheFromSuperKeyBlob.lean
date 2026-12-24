/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.SuperKey
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `SuperKeyManager::populate_cache_from_super_key_blob`

`populate_cache_from_super_key_blob` extracts the super key from a key entry that the database
loaded, and installs it as the credential-encrypted key of the user. The statement gives the
success path and the error of the extraction.

Source: "keystore2/src/super_key.rs"
-/

namespace keystore2.super_key.SuperKeyManager
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey

/-! The context texts of the Rust source are
`keystore2/src/super_key.rs:527: Failed to extract super key from key entry` and
`keystore2/src/super_key.rs:529: Failed to install CredentialEncrypted super key for user!`.
`extract_super_key_from_key_entry` and `install_credential_encrypted_key_for_user` are items of
keystore2 that the translation keeps opaque; the statement uses their contracts
(`ExtractSuperKeyContract`, `InstallCredentialKeyContract`). A key that the extraction returns has
the identifier `DatabaseId(entry.id)`, and the installation of such a key returns `Ok` in the runs
in which the drop of the key that it replaces returns, so no such run reaches the error of the
installation. The statement observes the fields of the key through `view`, its key bytes through
`material` (stated by the contract of the extraction in runs without operational failure, `ops`,
with the functions `hkdf`, `kdf` and `gcmOpen`), the entries of the two maps of the manager through
`ukEnts` and `kiEnts`, and the allocation that a weak reference of the key index points at through
`weakTo`. -/

/-- **Spec theorem for
`keystore2::super_key::{keystore2::super_key::SuperKeyManager}::
populate_cache_from_super_key_blob`**

dropped effect: the installation replaces the credential-encrypted key that the user's entry
held before, if any (super_key.rs:387), and drops it; when that was its last strong reference, its
key bytes are zeroed and unlocked (the destructor of `ZVec`, crypto/zvec.rs:74-89); the model does
not represent the drop (idealisation I1).
conditional: if `extract_super_key_from_key_entry(algorithm, entry, pw, None)` returns
`Ok(k)`, the function returns `Ok(k)` and a manager `self1` in which `k` is the
credential-encrypted key of `user` (the other fields of the user's entry and the other users stay,
`CredentialInstalled`), the key index binds the id of `entry` to a weak reference that points at
the allocation behind `k` (`weakTo`) and keeps its other entries, and the boot level cache is
unchanged. The key has the algorithm `algorithm`, the identifier `DatabaseId(entry.id)` and no key
to re-encrypt with, and `entry` has a password-protected blob. If the extraction returns an error
`x`, the function returns an error with the root cause of `x`, and the manager `self` unchanged;
in the Rust source this path returns before `install_credential_encrypted_key_for_user` is
called. Hypotheses: the extraction returns (a panic in it is not stated); its contract (the cause
chain of an error can be walked); the assumptions about `format`, `from_str_nonconst` and
`Result::context` for an `anyhow::Error` whose cause chain can be walked at the first call. Only
when the extraction returns `Ok(k)`: the contract of the installation; the assumptions about
`Arc::clone` and about `Result::context` at the second call; the reference counts of `k` stay at
most `isize::MAX` during the clone (`strong`, the strong count) and during the installation
(`weak`, the weak count that `Arc::downgrade` reads): above it `Arc::clone` aborts and
`Arc::downgrade` panics, runs that are not stated (resource limits, idealisation I5); the drop of
the key that the installation replaces returns (`drops`, the observation of the drops that the
installation makes, which for a key with a database identifier is that drop): the drop of a key
also drops its key to re-encrypt with, one nested drop per key of the chain, and a run in which a
long chain exhausts the stack is not stated.
Intent: the comment super_key.rs:517 (the cache is populated from the super key blob loaded from
the database), the doc comment of `UserSuperKeys::credential_encrypted` (super_key.rs:266-272: once
unlocked the key stays in memory) and `lookup_key` (super_key.rs:391-395: a key is found by its
database id through the key index: `Arc::downgrade` of the installed key, super_key.rs:293-295).
Intent: the `?` at super_key.rs:527 (a failed extraction is passed on with a context, and nothing
is installed). -/
@[step]
theorem populate_cache_from_super_key_blob_spec (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (hc1 : ExternalsMore.AnyWalkedCtxSpec walks root SuperKeyArc)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (view : SuperKeyArc → SuperKeyFields SuperKeyArc) (material : SuperKeyArc → List Std.U8)
    (hkdf kdf : KdfFn) (gcmOpen : GcmOpenFn) (ops : ExtractOps)
    (hxc : ExtractSuperKeyContract view material walks root hkdf kdf gcmOpen ops)
    (strong : SuperKeyArc → Nat) (ukEnts : UserKeyEntries) (kiEnts : KeyIndexEntries)
    (weakTo : WeakToArc) (weak : SuperKeyManager → utils.AndroidUserId → SuperKeyArc → Nat)
    (drops : SuperKeyManager → utils.AndroidUserId → SuperKeyArc → Prop)
    (self : SuperKeyManager) (user : utils.AndroidUserId) (algorithm : SuperEncryptionAlgorithm)
    (entry : database.KeyEntry) (pw : keystore2_crypto.Password)
    (hext : extract_super_key_from_key_entry algorithm entry pw none ⦃ fun _ => True ⦄)
    (hinstall : ∀ k, extract_super_key_from_key_entry algorithm entry pw none = ok (.Ok k) →
      ExternalsMore.AnyWalkedCtxSpec walks root Unit ∧ ArcCloneSpec strong ∧
      InstallCredentialKeyContract view walks root ukEnts kiEnts weakTo weak drops ∧
      (strong k : Int) ≤ Std.Isize.max ∧ (weak self user k : Int) ≤ Std.Isize.max ∧
      drops self user k) :
    populate_cache_from_super_key_blob self user algorithm entry pw ⦃
        ((res : core.result.Result SuperKeyArc anyhow.Error), (self1 : SuperKeyManager)) =>
      match res with
      | .Ok k =>
          extract_super_key_from_key_entry algorithm entry pw none = ok (.Ok k) ∧
          install_credential_encrypted_key_for_user self user k = ok (.Ok (), self1) ∧
          view k = ⟨algorithm, .DatabaseId entry.id, none⟩ ∧ PasswordBlob entry ∧
          self1.data.boot_level_key_cache = self.data.boot_level_key_cache ∧
          (∃ w, MapUpdate kiEnts self.data.key_index self1.data.key_index entry.id w ∧
            weakTo w k) ∧
          CredentialInstalled ukEnts UserSuperKeys.credential_encrypted userKeysRest
            (none, none, none) self.data.user_keys self1.data.user_keys user k
      | .Err e =>
          self1 = self ∧ ∃ x,
            extract_super_key_from_key_entry algorithm entry pw none = ok (.Err x) ∧
            root e = root x ⦄ := by
  unfold populate_cache_from_super_key_blob
  step with Keystore2Verify.StepAdapters.spec_with_eq hext as ⟨rext, hext_eq⟩
  obtain ⟨hext_ok, hext_err, -⟩ := hxc algorithm entry pw none rext hext_eq
  cases rext with
  | Err x =>
    obtain ⟨hwalks, -, -⟩ := hext_err x rfl
    have := fun c => (hc1.2 x c hwalks).elim fun e h =>
      Keystore2Verify.SpecStyle.spec_of_ok
        (p := fun r => ∃ e', r = core.result.Result.Err e' ∧ root e' = root x) h.1 ⟨e, rfl, h.2⟩
    step; step; step; step
    subst r1_post
    step*
    simp_all
  | Ok k =>
    obtain ⟨hpb, hview⟩ := hext_ok k rfl
    obtain ⟨hc2, harc, hinst_c, hstrong, hweak, hdrops⟩ := hinstall k hext_eq
    have := fun c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hc1.1 (Or.inl rfl) k c)
    have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (harc k hstrong)
    have hid : (view k).id = .DatabaseId entry.id := by rw [hview]
    obtain ⟨self1, hinst_eq, hcache, hki, huk⟩ := (hinst_c self user k).1 entry.id hid hweak hdrops
    have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hinst_eq
    have := fun c => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hc2.1 (Or.inl rfl) () c)
    step; step; step; step as ⟨r1, hr1⟩
    subst hr1
    step as ⟨cf, hcf⟩
    subst hcf
    dsimp only
    step as ⟨a1, ha1⟩
    subst ha1
    step as ⟨r2, self1', hr2, hself1'⟩
    subst hr2; subst hself1'
    step; step; step; step as ⟨r3, hr3⟩
    subst hr3
    step*
    exact ⟨hext_eq, hinst_eq, hview, hpb, hcache, hki, huk⟩

end keystore2.super_key.SuperKeyManager
