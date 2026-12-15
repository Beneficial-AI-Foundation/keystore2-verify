import Keystore2Verify.Specs.Defs.KmCompat

/-!
# Spec theorem for `KeyImportData::new`

`KeyImportData::new` turns an import format and a key slice into `Pkcs8` for the format 1, `Raw`
for the format 3, and a service-specific error `UNSUPPORTED_KEY_FORMAT` for any other format.

Source: "keystore2/src/km_compat.rs"
-/

namespace keystore2.km_compat.KeyImportData
open Aeneas Aeneas.Std Result
open Keystore2Verify

/-- **Spec theorem for `keystore2::km_compat::{keystore2::km_compat::KeyImportData<'a>}::new`**

exact: the import format `PKCS8` (the number 1) gives `Ok (Pkcs8 key_data)`, and the import format
`RAW` (the number 3) gives `Ok (Raw key_data)`; the data slice is stored unchanged.
conditional: any other import format gives `Err s`, where `s` is the binder status that
`new_service_specific_error` makes from the code `UNSUPPORTED_KEY_FORMAT` (-17) and no message: its
service-specific code, as a client reads it (`code`), is -17.
Hypotheses, only for a format that is neither 1 nor 3: the assumptions about the KeyMint
`ErrorCode` constants and about `Status::new_service_specific_error` (stated for codes other than 0,
which -17 is). The formats 1 and 3 call neither.
Intent: the body km_compat.rs:57-63 (an import format other than `PKCS8` and `RAW` is rejected with
the service-specific error `UNSUPPORTED_KEY_FORMAT`). -/
@[step]
theorem new_spec (code : binder.Status → Std.I32) (key_format : Std.I32)
    (key_data : Slice Std.U8)
    (hec : key_format ≠ 1#i32 → key_format ≠ 3#i32 → ExternalsMore.KmErrorCodesSpec)
    (hnew : key_format ≠ 1#i32 → key_format ≠ 3#i32 →
      ExternalsMore.StatusServiceSpecificSpec code) :
    new key_format key_data ⦃ (result : core.result.Result KeyImportData binder.Status) =>
      match result with
      | .Ok v =>
        (key_format = 1#i32 ∧ v = .Pkcs8 key_data) ∨ (key_format = 3#i32 ∧ v = .Raw key_data)
      | .Err s =>
        key_format ≠ 1#i32 ∧ key_format ≠ 3#i32 ∧
        binder.Status.new_service_specific_error (-17)#i32 none = ok s ∧ code s = (-17)#i32 ⦄ := by
  unfold new
  by_cases h1 : key_format = 1#i32
  · subst h1
    split
    · simp
    · exfalso; rename_i h; exact absurd h (by decide)
    · exfalso; rename_i h _; exact h rfl
  · by_cases h3 : key_format = 3#i32
    · subst h3
      split
      · exfalso; rename_i h; exact absurd h (by decide)
      · simp
      · exfalso; rename_i _ h; exact h rfl
    · obtain ⟨_, huf⟩ := hec h1 h3
      unfold ExternalsMore.AidlConstAssumption at huf
      obtain ⟨s, hs, hcode⟩ := hnew h1 h3 (-17)#i32 none (by decide)
      split
      · contradiction
      · contradiction
      · simp [huf, hs, h1, h3, hcode]

end keystore2.km_compat.KeyImportData
