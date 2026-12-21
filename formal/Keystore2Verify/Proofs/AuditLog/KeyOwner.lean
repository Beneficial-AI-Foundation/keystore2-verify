/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::audit_log::key_owner`

`key_owner` encodes the owner of a key as one `i32`: the `uid` for the domain `APP`, the low 32
bits of `nspace` with bit 31 set for the domain `SELINUX`, and 0 for every other domain.

Source: "keystore2/src/audit_log.rs"
-/

namespace keystore2.audit_log
open Aeneas Aeneas.Std Result
open android_system_keystore2.aidl.android.system.keystore2
open Keystore2Verify.Externals

/-- **Spec theorem for `keystore2::audit_log::key_owner`**

conditional: for the domain `APP` (0), `key_owner` returns `uid`. The namespace is ignored.
For the domain `SELINUX` (2), `key_owner` returns the 32 low bits of `nspace`, with bit 31 set,
read as an `i32`. Rust: `(nspace | 0x80000000) as i32`. The result is negative, and `uid` is
ignored. For every other domain (`GRANT`, `BLOB`, `KEY_ID` and any other number), `key_owner`
returns 0, and `nspace` and `uid` are ignored. Before returning, the Rust source calls `info!`
(an information log line is written only when `Info` is enabled).
Hypotheses, only for a domain other than `APP` and `SELINUX`: the logging calls do not fail
(`LogLevelPartialCmpSpec`, `LogMaxLevelSpec`, `LogLocSpec`, `LogPrivateApiLogSpec`). The domains
`APP` and `SELINUX` call no logging function. Whether the line is written is not modelled.
Intent: keystore2/src/audit_log.rs:34-43 (`APP` gives `uid`, `SELINUX` gives `nspace` with the
flag bit 31 set, and every other domain calls `info!`, writing an information log line only when
`Info` is enabled, and returns `0`). -/
@[step]
theorem key_owner_spec (domain : Domain.Domain) (nspace : Std.I64) (uid : Std.I32)
    (hcmp : domain ≠ 0#i32 → domain ≠ 2#i32 → LogLevelPartialCmpSpec)
    (hmax : domain ≠ 0#i32 → domain ≠ 2#i32 → LogMaxLevelSpec)
    (hloc : domain ≠ 0#i32 → domain ≠ 2#i32 → LogLocSpec)
    (hlog : domain ≠ 0#i32 → domain ≠ 2#i32 → LogPrivateApiLogSpec) :
    key_owner domain nspace uid ⦃ (result : Std.I32) =>
      (domain = 0#i32 → result = uid) ∧
      (domain = 2#i32 → result.bv = nspace.bv.setWidth 32 ||| 0x80000000#32 ∧ result.val < 0) ∧
      (domain ≠ 0#i32 → domain ≠ 2#i32 → result = 0#i32) ⦄ := by
  unfold key_owner
  split
  · step*
    exact ⟨fun _ => trivial, fun h => absurd h (by decide), fun h => (h rfl).elim⟩
  · step*
    have hflag : audit_log.FLAG_NAMESPACE = 2147483648#i64 := by
      unfold audit_log.FLAG_NAMESPACE; rfl
    have hbv : (IScalar.cast .I32 i).bv = nspace.bv.setWidth 32 ||| 0x80000000#32 := by
      rw [IScalar.cast_bv_eq]; simp only [i_post1, hflag]
      change (nspace.bv ||| (2147483648#64 : BitVec 64)).signExtend 32 = _
      bv_decide
    have hmsb : (nspace.bv.setWidth 32 ||| 0x80000000#32).msb = true := by bv_decide
    have hval : (IScalar.cast .I32 i).val = (IScalar.cast .I32 i).bv.toInt := rfl
    refine ⟨fun h => absurd h (by decide), fun _ => ⟨hbv, ?_⟩, fun _ h => (h rfl).elim⟩
    rw [hval, hbv]
    exact BitVec.toInt_neg_of_msb_true hmsb
  · rename_i h0 h2
    have := hcmp h0 h2
    have := hmax h0 h2
    have := hloc h0 h2
    have := hlog h0 h2
    step*
    · exact ⟨fun h => (h0 h).elim, fun h => (h2 h).elim, fun _ _ => trivial⟩
    · exact ⟨fun h => (h0 h).elim, fun h => (h2 h).elim, fun _ _ => trivial⟩
    · exact ⟨fun h => (h0 h).elim, fun h => (h2 h).elim, fun _ _ => trivial⟩

end keystore2.audit_log
