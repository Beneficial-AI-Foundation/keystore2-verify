import Keystore2Verify.Specs.Defs.Externals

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

private theorem spec_of_ok' {α : Type} {m : Result α} {v : α} {p : α → Prop}
    (hm : m = ok v) (hp : p v) : m ⦃ p ⦄ := by
  rw [hm, WP.spec_ok]; exact hp

private def argUnit : core.fmt.rt.Argument := ()

private def argsUnit : core.fmt.Arguments := ()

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
  · rw [WP.spec_ok]
    exact ⟨fun _ => rfl, fun h => absurd h (by decide), fun h _ => False.elim (h rfl)⟩
  · have hflag : audit_log.FLAG_NAMESPACE = 2147483648#i64 := by
      unfold audit_log.FLAG_NAMESPACE; rfl
    have hbv : (IScalar.cast .I32 (nspace ||| 2147483648#i64)).bv =
        nspace.bv.setWidth 32 ||| 0x80000000#32 := by
      rw [IScalar.cast_bv_eq]
      have h2 : (nspace ||| 2147483648#i64).bv = nspace.bv ||| (2147483648#64 : BitVec 64) := by
        simp
      rw [h2]
      change (nspace.bv ||| (2147483648#64 : BitVec 64)).signExtend 32 = _
      rw [BitVec.signExtend_eq_setWidth_of_le _ (by omega), BitVec.setWidth_or]
      rfl
    have hlt : (IScalar.cast .I32 (nspace ||| 2147483648#i64)).val < 0 := by
      have hval : (IScalar.cast .I32 (nspace ||| 2147483648#i64)).val =
          (nspace.bv.setWidth 32 ||| 0x80000000#32).toInt := by
        simpa [IScalar.val] using congrArg BitVec.toInt hbv
      rw [hval, BitVec.toInt_eq_msb_cond]
      have hmsb : (nspace.bv.setWidth 32 ||| 0x80000000#32).msb = true := by
        simp [BitVec.msb_or]; exact Or.inr rfl
      have hnat := (nspace.bv.setWidth 32 ||| 0x80000000#32).isLt
      simp only [hmsb, ↓reduceIte]
      omega
    have heq : (do
        let i ← lift (nspace ||| audit_log.FLAG_NAMESPACE)
        ok (IScalar.cast .I32 i)) = ok (IScalar.cast .I32 (nspace ||| 2147483648#i64)) := by
      simp [hflag, lift]
    rw [heq, WP.spec_ok]
    exact ⟨fun h => absurd h (by decide), fun _ => ⟨hbv, hlt⟩, fun _ h => False.elim (h rfl)⟩
  · rename_i x h0 h2
    have hcmp' := hcmp h0 h2
    obtain ⟨c1, hc1⟩ := hcmp' log.Level.Info log.STATIC_MAX_LEVEL
    have hle1 : ∃ b, core.cmp.PartialOrd.le.trait_default
        log.Level.Insts.CoreCmpPartialOrdLevelFilter log.Level.Info log.STATIC_MAX_LEVEL = ok b := by
      simp only [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
        core.cmp.PartialOrd.le_body, hc1, bind_tc_ok]
      exact ⟨_, rfl⟩
    obtain ⟨b1, hb1⟩ := hle1
    obtain ⟨lf, hlf⟩ := hmax h0 h2
    obtain ⟨c2, hc2⟩ := hcmp' log.Level.Info lf
    have hle2 : ∃ b, core.cmp.PartialOrd.le.trait_default
        log.Level.Insts.CoreCmpPartialOrdLevelFilter log.Level.Info lf = ok b := by
      simp only [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
        core.cmp.PartialOrd.le_body, hc2, bind_tc_ok]
      exact ⟨_, rfl⟩
    obtain ⟨b2, hb2⟩ := hle2
    obtain ⟨l, hl⟩ := hloc h0 h2
    have hlog' := hlog h0 h2
    have hargs : ∀ a, core.fmt.Arguments.new
        (Array.make 47#usize [
          44#u8, 78#u8, 111#u8, 116#u8, 32#u8, 108#u8, 111#u8, 103#u8,
          103#u8, 105#u8, 110#u8, 103#u8, 32#u8, 97#u8, 117#u8, 100#u8,
          105#u8, 116#u8, 32#u8, 101#u8, 118#u8, 101#u8, 110#u8, 116#u8,
          32#u8, 102#u8, 111#u8, 114#u8, 32#u8, 107#u8, 101#u8, 121#u8,
          32#u8, 119#u8, 105#u8, 116#u8, 104#u8, 32#u8, 100#u8, 111#u8,
          109#u8, 97#u8, 105#u8, 110#u8, 32#u8, 192#u8, 0#u8
          ]) (Array.make 1#usize [ a ]) = ok argsUnit := fun _ => rfl
    have hnd : core.fmt.rt.Argument.new_debug
        android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug
        domain = ok argUnit := rfl
    apply spec_of_ok' (v := 0#i32)
    · cases b1 <;> cases b2 <;> simp [hb1, hlf, hb2, hl, hnd, hargs]
      rw [hlog']
      simp
    · exact ⟨fun h => False.elim (h0 h), fun h => False.elim (h2 h), fun _ _ => rfl⟩

end keystore2.audit_log
