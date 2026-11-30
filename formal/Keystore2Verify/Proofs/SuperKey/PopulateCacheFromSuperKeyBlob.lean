import Keystore2Verify.Specs.Defs.SuperKey

namespace Keystore2Verify.SuperKey
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals Keystore2Verify.Globals

/-! The context texts of the Rust source are
`keystore2/src/super_key.rs:527: Failed to extract super key from key entry` and
`keystore2/src/super_key.rs:529: Failed to install CredentialEncrypted super key for user!`.
`extract_super_key_from_key_entry` and `install_credential_encrypted_key_for_user` are items of
keystore2 that the translation keeps opaque; the statements use their contracts
(`ExtractSuperKeyContract`, `InstallCredentialKeyContract`). A key that the extraction returns has
the identifier `DatabaseId(entry.id)`, and the installation of such a key returns `Ok`, so no run
reaches the error of the installation. The statements observe the fields of the key through
`view` and the entries of the two maps of the manager through `ukEnts` and `kiEnts`. -/

/-- conditional: if `extract_super_key_from_key_entry(algorithm, entry, pw, None)` returns
`Ok(k)`, the function returns `Ok(k)` and a manager `self'` in which `k` is the
credential-encrypted key of `user` (the other fields of the user's entry and the other users stay,
`CredentialInstalled`), the key index binds the id of `entry` to a weak reference and keeps its
other entries, and the boot level cache is unchanged. The key has the algorithm `algorithm`, the
identifier `DatabaseId(entry.id)` and no key to re-encrypt with, and `entry` has a
password-protected blob. Hypotheses: the outcome of the extraction; the contracts of the two
calls; the assumptions about `Arc::clone`, `format`, `from_str_nonconst` and `Result::context` for
an `anyhow::Error` whose cause chain can be walked at the two calls; the reference counts of `k`
stay at most `isize::MAX` during the clone (`strong`, the strong count) and during the
installation (`weak`, the weak count that `Arc::downgrade` reads): above it `Arc::clone` aborts and
`Arc::downgrade` panics, runs that are not stated (resource limits, idealisation I5).
Intent: the comment super_key.rs:517 (the cache is populated from the super key blob loaded from
the database), the doc comment of `UserSuperKeys::credential_encrypted` (super_key.rs:266-272: once
unlocked the key stays in memory) and `lookup_key` (super_key.rs:391-395: a key is found by its
database id through the key index). -/
theorem SuperKeyManager_populate_cache_from_super_key_blob_ok (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (hc1 : ExternalsMore.AnyWalkedCtxLaw walks root SuperKeyArc)
    (hc2 : ExternalsMore.AnyWalkedCtxLaw walks root Unit) (strong : SuperKeyArc → Nat)
    (harc : ArcCloneSpec strong)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (view : SuperKeyArc → SuperKeyFields SuperKeyArc) (ukEnts : UserKeyEntries)
    (kiEnts : KeyIndexEntries) (hxc : ExtractSuperKeyContract view walks root)
    (weak : super_key.SuperKeyManager → utils.AndroidUserId → SuperKeyArc → Nat)
    (hic : InstallCredentialKeyContract view walks root ukEnts kiEnts weak)
    (self : super_key.SuperKeyManager) (user : utils.AndroidUserId)
    (algorithm : super_key.SuperEncryptionAlgorithm) (entry : database.KeyEntry)
    (pw : keystore2_crypto.Password) (k : SuperKeyArc)
    (hext : super_key.SuperKeyManager.extract_super_key_from_key_entry algorithm entry pw none =
      ok (.Ok k))
    (hstrong : (strong k : Int) ≤ Std.Isize.max)
    (hweak : (weak self user k : Int) ≤ Std.Isize.max) :
    ∃ self', super_key.SuperKeyManager.populate_cache_from_super_key_blob self user algorithm
        entry pw = ok (.Ok k, self') ∧
      view k = ⟨algorithm, .DatabaseId entry.id, none⟩ ∧ PasswordBlob entry ∧
      self'.data.boot_level_key_cache = self.data.boot_level_key_cache ∧
      (∃ w, MapUpdate kiEnts self.data.key_index self'.data.key_index entry.id w) ∧
      CredentialInstalled ukEnts super_key.UserSuperKeys.credential_encrypted userKeysRest
        (none, none, none) self.data.user_keys self'.data.user_keys user k := by
  sorry

/-- conditional: if `extract_super_key_from_key_entry` returns an error `e`, the function returns
an error with the root cause of `e`, and the manager `self` unchanged. In the Rust source this path
returns before `install_credential_encrypted_key_for_user` is called. Hypotheses: the outcome of
the extraction and its contract (the cause chain of `e` can be walked); the assumptions about
`format`, `from_str_nonconst` and `Result::context` for an `anyhow::Error` whose cause chain can be
walked at the first call.
Intent: the `?` at super_key.rs:527 (a failed extraction is passed on with a context, and nothing
is installed). -/
theorem SuperKeyManager_populate_cache_from_super_key_blob_extract_error
    (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (hc1 : ExternalsMore.AnyWalkedCtxLaw walks root SuperKeyArc)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (hxc : ExtractSuperKeyContract view walks root)
    (self : super_key.SuperKeyManager) (user : utils.AndroidUserId)
    (algorithm : super_key.SuperEncryptionAlgorithm) (entry : database.KeyEntry)
    (pw : keystore2_crypto.Password) (e : anyhow.Error)
    (hext : super_key.SuperKeyManager.extract_super_key_from_key_entry algorithm entry pw none =
      ok (.Err e)) :
    ∃ e', super_key.SuperKeyManager.populate_cache_from_super_key_blob self user algorithm entry
        pw = ok (.Err e', self) ∧ root e' = root e := by
  sorry

end Keystore2Verify.SuperKey
