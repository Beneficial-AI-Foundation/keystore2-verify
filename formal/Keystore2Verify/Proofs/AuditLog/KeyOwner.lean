import Keystore2Verify.Specs.Defs.Externals

/-!
# Spec theorems for `keystore2::audit_log::key_owner`

`key_owner` encodes the owner of a key as one `i32`: the `uid` for the domain `APP`, the low 32
bits of `nspace` with bit 31 set for the domain `SELINUX`, and 0 for every other domain.

Source: "keystore2/src/audit_log.rs"
-/

namespace Keystore2Verify.AuditLog
open Aeneas Aeneas.Std Result keystore2
open android_system_keystore2.aidl.android.system.keystore2
open Keystore2Verify.Externals

/-- **Spec theorem for `keystore2::audit_log::key_owner`**

exact: for the domain `APP` (0), `key_owner` returns `uid`. The namespace is ignored. -/
theorem key_owner_app (nspace : Std.I64) (uid : Std.I32) :
    audit_log.key_owner (0#i32 : Domain.Domain) nspace uid
      ⦃ (result : Std.I32) =>
      result = uid ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::audit_log::key_owner`**

exact: for the domain `SELINUX` (2), `key_owner` returns the 32 low bits of `nspace`, with
bit 31 set, read as an `i32`. Rust: `(nspace | 0x80000000) as i32`. The result is negative, and
`uid` is ignored. -/
theorem key_owner_selinux (nspace : Std.I64) (uid : Std.I32) :
    audit_log.key_owner (2#i32 : Domain.Domain) nspace uid
      ⦃ (result : Std.I32) =>
      result.bv = nspace.bv.setWidth 32 ||| 0x80000000#32 ∧ result.val < 0 ⦄ := by
  sorry

/-- **Spec theorem for `keystore2::audit_log::key_owner`**

conditional: for every other domain (`GRANT`, `BLOB`, `KEY_ID` and any other number),
`key_owner` returns 0, and `nspace` and `uid` are ignored. Before returning, the Rust source
calls `info!` (an information log line is written only when `Info` is enabled). Hypotheses: the
logging calls do not fail (`LogLevelPartialCmpSpec`, `LogMaxLevelSpec`, `LogLocSpec`,
`LogPrivateApiLogSpec`). Whether the line is written is not modelled.
Intent: keystore2/src/audit_log.rs:34-43 (every domain other than `APP` and `SELINUX` calls
`info!`, writing an information log line only when `Info` is enabled, and returns `0`). -/
theorem key_owner_other (hcmp : LogLevelPartialCmpSpec) (hmax : LogMaxLevelSpec)
    (hloc : LogLocSpec) (hlog : LogPrivateApiLogSpec)
    (domain : Domain.Domain) (h0 : domain ≠ 0#i32) (h2 : domain ≠ 2#i32)
    (nspace : Std.I64) (uid : Std.I32) :
    audit_log.key_owner domain nspace uid
      ⦃ (result : Std.I32) =>
      result = 0#i32 ⦄ := by
  sorry
