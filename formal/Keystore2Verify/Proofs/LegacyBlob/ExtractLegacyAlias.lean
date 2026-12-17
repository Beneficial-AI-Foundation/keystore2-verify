/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.LegacyBlob.DecodeAlias
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::extract_legacy_alias`

`extract_legacy_alias` gives the alias of a Keystore 1.0 entry from its encoded file name. It
returns `None` for a name with a known prefix and for a name that does not decode, and `Some` of
the decoded alias otherwise.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.LegacyBlob

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::extract_legacy_alias`**

conditional: if the encoded alias starts with one of the four prefixes of Keystore 1.0
(`hasKnownPrefix`), `extract_legacy_alias` returns `None`; in the Rust source this path returns
before `decode_alias` is called. Otherwise `decode_alias` returns `r`: if `r` is `Ok a`,
`extract_legacy_alias` returns `Some a`; if `r` is an error, it returns `None`: the error is
dropped. Hypotheses: the contract for `is_keystore_alias`; the outcome of `decode_alias`, taken
only when the alias has no known prefix, because only that path decodes it.
Intent: the doc comment of the caller `list_legacy_keystore_entries_for_user`
(legacy_blob.rs:892-894: "Only returns entries that do not begin with KNOWN_KEYSTORE_PREFIXES").
Intent: legacy_blob.rs:892-894 and the code of the caller (899-907: the decoded alias is listed).
Intent: legacy_blob.rs:892-894 and the caller (899-907: an entry whose name does not decode is not
listed). -/
@[step]
theorem extract_legacy_alias_spec (hik : IsKeystoreAliasContract) (encoded_alias : Str)
    (r : core.result.Result String anyhow.Error)
    (hdec : hasKnownPrefix encoded_alias.val = false → decode_alias encoded_alias = ok r) :
    extract_legacy_alias encoded_alias ⦃ (result : Option String) =>
      (hasKnownPrefix encoded_alias.val = true → result = none) ∧
      (hasKnownPrefix encoded_alias.val = false →
        (∀ a, r = .Ok a → result = some a) ∧ (∀ e, r = .Err e → result = none)) ⦄ := by
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hik encoded_alias)
  unfold extract_legacy_alias
  step as ⟨b, hb⟩
  subst hb
  split
  · step*
  · rename_i hbf
    have hpf := Bool.eq_false_iff.mpr hbf
    have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hdec hpf)
    step as ⟨r', hr'⟩
    subst hr'
    cases r' <;> step*
    exact ⟨fun h => absurd h hbf,
      fun _ => ⟨fun _ ha => (by cases ha; rfl), fun _ he => (by cases he)⟩⟩

end keystore2.legacy_blob.LegacyBlobLoader
