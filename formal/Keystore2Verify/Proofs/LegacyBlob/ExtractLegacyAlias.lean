import Keystore2Verify.Specs.Defs.LegacyBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open legacy_blob.LegacyBlobLoader

/-- conditional: if the encoded alias starts with one of the four prefixes of Keystore 1.0
(`hasKnownPrefix`), `extract_legacy_alias` returns `None`. In the Rust source this path returns
before `decode_alias` is called. Hypothesis: the contract for `is_keystore_alias`.
Intent: the doc comment of the caller `list_legacy_keystore_entries_for_user`
(legacy_blob.rs:892-894: "Only returns entries that do not begin with KNOWN_KEYSTORE_PREFIXES"). -/
theorem extract_legacy_alias_prefixed (hik : IsKeystoreAliasContract) (enc : Str)
    (hpre : hasKnownPrefix enc.val = true) :
    extract_legacy_alias enc = ok none := by
  sorry

/-- conditional: if the encoded alias does not start with one of the four prefixes and
`decode_alias` returns `Ok a`, `extract_legacy_alias` returns `Some a`. Hypotheses: the contract
for `is_keystore_alias` and the outcome of `decode_alias`.
Intent: legacy_blob.rs:892-894 and the code of the caller (899-907: the decoded alias is listed). -/
theorem extract_legacy_alias_decoded (hik : IsKeystoreAliasContract) (enc : Str) (a : String)
    (hpre : hasKnownPrefix enc.val = false) (hdec : decode_alias enc = ok (.Ok a)) :
    extract_legacy_alias enc = ok (some a) := by
  sorry

/-- conditional: if the encoded alias does not start with one of the four prefixes and
`decode_alias` returns an error, `extract_legacy_alias` returns `None`: the error is dropped.
Hypotheses: the contract for `is_keystore_alias` and the outcome of `decode_alias`.
Intent: legacy_blob.rs:892-894 and the caller (899-907: an entry whose name does not decode is not
listed). -/
theorem extract_legacy_alias_undecodable (hik : IsKeystoreAliasContract) (enc : Str)
    (e : anyhow.Error) (hpre : hasKnownPrefix enc.val = false)
    (hdec : decode_alias enc = ok (.Err e)) :
    extract_legacy_alias enc = ok none := by
  sorry

end Keystore2Verify.LegacyBlob
