import Keystore2Verify.Specs.Defs.KmCompat

namespace Keystore2Verify.KmCompat
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open keystore2.core.slice.Slice renaming starts_with → sliceStartsWith
open keystore2.Shared0Slice.Insts.CoreCmpPartialEqVec renaming eq → sliceVecEq
open km_compat renaming wrap_keyblob → wrapKeyblob, unwrap_keyblob → unwrapKeyblob

/-- exact: the import format `PKCS8` (the number 1) gives `Ok (Pkcs8 key_data)`; the data slice is
stored unchanged. -/
theorem key_import_data_new_pkcs8 (key_data : Slice Std.U8) :
    km_compat.KeyImportData.new 1#i32 key_data = ok (.Ok (.Pkcs8 key_data)) := by
  sorry

/-- exact: the import format `RAW` (the number 3) gives `Ok (Raw key_data)`; the data slice is
stored unchanged. -/
theorem key_import_data_new_raw (key_data : Slice Std.U8) :
    km_compat.KeyImportData.new 3#i32 key_data = ok (.Ok (.Raw key_data)) := by
  sorry

/-- conditional: any other import format gives `Err s`, where `s` is the binder status that
`new_service_specific_error` makes from the code `UNSUPPORTED_KEY_FORMAT` (-17) and no message: its
service-specific code, as a client reads it (`code`), is -17.
Hypotheses: the format is neither 1 nor 3; the assumptions about the KeyMint `ErrorCode` constants
and about `Status::new_service_specific_error` (stated for codes other than 0, which -17 is).
Intent: the body km_compat.rs:57-63 (an import format other than `PKCS8` and `RAW` is rejected with
the service-specific error `UNSUPPORTED_KEY_FORMAT`). -/
theorem key_import_data_new_err (key_format : Std.I32) (key_data : Slice Std.U8)
    (code : binder.Status → Std.I32)
    (h1 : key_format ≠ 1#i32) (h3 : key_format ≠ 3#i32)
    (hec : ExternalsMore.KmErrorCodesSpec) (hnew : ExternalsMore.StatusServiceSpecificSpec code) :
    ∃ s, km_compat.KeyImportData.new key_format key_data = ok (.Err s) ∧
      binder.Status.new_service_specific_error (-17)#i32 none = ok s ∧ code s = (-17)#i32 := by
  sorry

end Keystore2Verify.KmCompat
