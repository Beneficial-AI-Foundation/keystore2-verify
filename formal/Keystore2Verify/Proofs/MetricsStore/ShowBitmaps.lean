/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.MetricsStore
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `show_purpose`, `show_padding`, `show_digest`, and `show_blockmode`

These four helpers expand `show_enum_bitmask!` to render KeyMint metrics bitmaps as diagnostic
strings, appending a hexadecimal fallback `(full:0x...)` when bits outside the displayed mask are
set. Because `core::fmt::Arguments` is erased to `Unit` in extraction (idealisation I10) and
diagnostic formatting text is not specified (idealisation I6), these specs establish termination
and absence of shift or arithmetic overflow for all `i32` inputs, with `ToStringSpec` required
only when no undisplayed bits are set.

Source: "keystore2/src/metrics_store.rs"
-/

namespace keystore2.metrics_store
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.StepAdapters

private theorem ite_ok_spec {α : Type} (p : Prop) [Decidable p] (a b : α) :
    (if p then ok a else ok b) ⦃ (_ : α) => True ⦄ := by
  split <;> simp only [WP.spec_ok]

private theorem add_zero_i32_spec (k : Std.I32) :
    k + 0#i32 ⦃ (r : Std.I32) => r = k ⦄ := by
  step*

private theorem cast_i32_self_spec (k : Std.I32) :
    lift (IScalar.cast .I32 k) ⦃ (r : Std.I32) => r = k ⦄ := by
  step*

private theorem shl_one_i32_spec (k : Std.I32) (hk : 0 ≤ k.val ∧ k.val < 32) :
    (1#i32 <<< k) ⦃ (x : Std.I32) => x.bv = 1#32 <<< k.val.toNat ⦄ := by
  step*

private theorem bit_branch_step (v k : Std.I32) (hk : 0 ≤ k.val ∧ k.val < 32)
    (a b : Str) (cont : Str → Result String) (hcont : ∀ s, cont s ⦃ (_ : String) => True ⦄) :
    (do
      let i1 ← lift (IScalar.cast .I32 k)
      let i2 ← 1#i32 <<< i1
      let i3 ← lift (v &&& i2)
      let s ← if i3 != 0#i32 then ok a else ok b
      cont s) ⦃ (_ : String) => True ⦄ := by
  step with cast_i32_self_spec k as ⟨i1, hi1⟩
  subst hi1
  step*
  step with ite_ok_spec as ⟨s⟩
  exact hcont s

private theorem extra_branch_spec (v undisplayed : Std.I32) (mask : BitVec 32)
    (h_undisp : undisplayed.bv = v.bv &&& ~~~mask)
    (h_tostr : (v.bv &&& ~~~mask) = 0#32 → ExternalsMore.ToStringSpec)
    (h_fmt : AllocFmtFormatSpec) :
    (if undisplayed = 0#i32
      then alloc.string.ToString.Blanket.to_string Str.Insts.CoreFmtDisplay (toStr "")
      else do
        let a ← core.fmt.rt.Argument.new_lower_hex I32.Insts.CoreFmtLowerHex v
        let a1 ← core.fmt.Arguments.new
          (Array.make 17#usize [
            6#u8, 40#u8, 102#u8, 117#u8, 108#u8, 108#u8, 58#u8, 195#u8, 32#u8,
            0#u8, 128#u8, 105#u8, 10#u8, 0#u8, 1#u8, 41#u8, 0#u8])
          (Array.make 1#usize [a])
        let s ← alloc.fmt.format a1
        core.hint.must_use s) ⦃ (_ : String) => True ⦄ := by
  split
  · rename_i hzero
    have hmask : (v.bv &&& ~~~mask) = 0#32 := by
      rw [← h_undisp, hzero]
      rfl
    have _ht : ExternalsMore.ToStringSpec := h_tostr hmask
    step*
  · step*

/-- **Spec theorem for `keystore2::metrics_store::show_purpose`**

termination only: `show_purpose` formats a key-purpose bitmap (displayed bits 1..7, mask `0xfe`:
`E`, `D`, `S`, `V`, `W`, `G`, `A`), appending `(full:{v:#010x})` when any undisplayed bit is set.
In extraction, `core::fmt::Arguments` is erased to `Unit` (idealisation I10) and diagnostic
formatting text is not specified (idealisation I6), so the output string text is not constrained.
This theorem guarantees that all bit-position shifts and mask checks terminate without overflow or
panic for every `i32` input `v`.
Hypotheses: `ExternalsMore.ToStringSpec` for `"".to_string()` only when `(v.bv &&& ~~~0xfe#32) =
0#32` (no undisplayed bits set), and `AllocFmtFormatSpec` for `alloc::fmt::format`.
Domain: all `v : i32`; call sites: metrics_store.rs:1103, 1105, 1107.
Intent: metrics_store.rs:1118-1128. -/
@[step]
theorem show_purpose_spec (v : Std.I32)
    (h_tostr : (v.bv &&& ~~~0xfe#32) = 0#32 → ExternalsMore.ToStringSpec)
    (h_fmt : AllocFmtFormatSpec) :
    show_purpose v ⦃ (_ : String) =>
      True ⦄ := by
  unfold show_purpose
  step with add_zero_i32_spec as ⟨i, hi⟩; subst hi
  step with cast_i32_self_spec as ⟨i1, hi1⟩; subst hi1
  step with shl_one_i32_spec 7#i32 (by decide) as ⟨i2, hi2⟩
  step as ⟨displayed_mask, _, hdm⟩
  step with add_zero_i32_spec as ⟨i3, hi3⟩; subst hi3
  step with cast_i32_self_spec as ⟨i4, hi4⟩; subst hi4
  step with shl_one_i32_spec 6#i32 (by decide) as ⟨i5, hi5⟩
  step as ⟨displayed_mask1, _, hdm1⟩
  step with add_zero_i32_spec as ⟨i6, hi6⟩; subst hi6
  step with cast_i32_self_spec as ⟨i7, hi7⟩; subst hi7
  step with shl_one_i32_spec 5#i32 (by decide) as ⟨i8, hi8⟩
  step as ⟨displayed_mask2, _, hdm2⟩
  step with add_zero_i32_spec as ⟨i9, hi9⟩; subst hi9
  step with cast_i32_self_spec as ⟨i10, hi10⟩; subst hi10
  step with shl_one_i32_spec 4#i32 (by decide) as ⟨i11, hi11⟩
  step as ⟨displayed_mask3, _, hdm3⟩
  step with add_zero_i32_spec as ⟨i12, hi12⟩; subst hi12
  step with cast_i32_self_spec as ⟨i13, hi13⟩; subst hi13
  step with shl_one_i32_spec 3#i32 (by decide) as ⟨i14, hi14⟩
  step as ⟨displayed_mask4, _, hdm4⟩
  step with add_zero_i32_spec as ⟨i15, hi15⟩; subst hi15
  step with cast_i32_self_spec as ⟨i16, hi16⟩; subst hi16
  step with shl_one_i32_spec 2#i32 (by decide) as ⟨i17, hi17⟩
  step as ⟨displayed_mask5, _, hdm5⟩
  step with add_zero_i32_spec as ⟨i18, hi18⟩; subst hi18
  step with cast_i32_self_spec as ⟨i19, hi19⟩; subst hi19
  step with shl_one_i32_spec 1#i32 (by decide) as ⟨i20, hi20⟩
  step as ⟨displayed_mask6, _, hdm6⟩
  step as ⟨undisplayed_mask, hum⟩
  step as ⟨undisplayed, _, hu⟩
  have h_undisp : undisplayed.bv = v.bv &&& ~~~0xfe#32 := by
    have humbv : undisplayed_mask.bv = ~~~displayed_mask6.bv := by rw [hum]; rfl
    simp only [hu, humbv, hdm6, hdm5, hdm4, hdm3, hdm2, hdm1, hdm, hi20, hi17, hi14, hi11, hi8,
      hi5, hi2]
    rfl
  step with extra_branch_spec v undisplayed 0xfe#32 h_undisp h_tostr h_fmt as ⟨extra⟩
  apply bit_branch_step v 7#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 6#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 5#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 4#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 3#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 2#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 1#i32 (by decide) _ _ _; intro _
  step*

/-- **Spec theorem for `keystore2::metrics_store::show_padding`**

termination only: `show_padding` formats a padding-mode bitmap (displayed bits 0..5, mask `0x3f`:
`N`, `O`, `P`, `E`, `S`, `7`), appending `(full:{v:#010x})` when any undisplayed bit is set.
In extraction, `core::fmt::Arguments` is erased to `Unit` (idealisation I10) and diagnostic
formatting text is not specified (idealisation I6), so the output string text is not constrained.
This theorem guarantees that all bit-position shifts and mask checks terminate without overflow or
panic for every `i32` input `v`.
Hypotheses: `ExternalsMore.ToStringSpec` for `"".to_string()` only when `(v.bv &&& ~~~0x3f#32) =
0#32` (no undisplayed bits set), and `AllocFmtFormatSpec` for `alloc::fmt::format`.
Domain: all `v : i32`; call sites: metrics_store.rs:1103, 1105, 1107.
Intent: metrics_store.rs:1130-1139. -/
@[step]
theorem show_padding_spec (v : Std.I32)
    (h_tostr : (v.bv &&& ~~~0x3f#32) = 0#32 → ExternalsMore.ToStringSpec)
    (h_fmt : AllocFmtFormatSpec) :
    show_padding v ⦃ (_ : String) =>
      True ⦄ := by
  unfold show_padding
  step with add_zero_i32_spec as ⟨i, hi⟩; subst hi
  step with cast_i32_self_spec as ⟨i1, hi1⟩; subst hi1
  step with shl_one_i32_spec 5#i32 (by decide) as ⟨i2, hi2⟩
  step as ⟨displayed_mask, _, hdm⟩
  step with add_zero_i32_spec as ⟨i3, hi3⟩; subst hi3
  step with cast_i32_self_spec as ⟨i4, hi4⟩; subst hi4
  step with shl_one_i32_spec 4#i32 (by decide) as ⟨i5, hi5⟩
  step as ⟨displayed_mask1, _, hdm1⟩
  step with add_zero_i32_spec as ⟨i6, hi6⟩; subst hi6
  step with cast_i32_self_spec as ⟨i7, hi7⟩; subst hi7
  step with shl_one_i32_spec 3#i32 (by decide) as ⟨i8, hi8⟩
  step as ⟨displayed_mask2, _, hdm2⟩
  step with add_zero_i32_spec as ⟨i9, hi9⟩; subst hi9
  step with cast_i32_self_spec as ⟨i10, hi10⟩; subst hi10
  step with shl_one_i32_spec 2#i32 (by decide) as ⟨i11, hi11⟩
  step as ⟨displayed_mask3, _, hdm3⟩
  step with add_zero_i32_spec as ⟨i12, hi12⟩; subst hi12
  step with cast_i32_self_spec as ⟨i13, hi13⟩; subst hi13
  step with shl_one_i32_spec 1#i32 (by decide) as ⟨i14, hi14⟩
  step as ⟨displayed_mask4, _, hdm4⟩
  step with add_zero_i32_spec as ⟨i15, hi15⟩; subst hi15
  step with cast_i32_self_spec as ⟨i16, hi16⟩; subst hi16
  step with shl_one_i32_spec 0#i32 (by decide) as ⟨i17, hi17⟩
  step as ⟨displayed_mask5, _, hdm5⟩
  step as ⟨undisplayed_mask, hum⟩
  step as ⟨undisplayed, _, hu⟩
  have h_undisp : undisplayed.bv = v.bv &&& ~~~0x3f#32 := by
    have humbv : undisplayed_mask.bv = ~~~displayed_mask5.bv := by rw [hum]; rfl
    simp only [hu, humbv, hdm5, hdm4, hdm3, hdm2, hdm1, hdm, hi17, hi14, hi11, hi8, hi5, hi2]
    rfl
  step with extra_branch_spec v undisplayed 0x3f#32 h_undisp h_tostr h_fmt as ⟨extra⟩
  apply bit_branch_step v 5#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 4#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 3#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 2#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 1#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 0#i32 (by decide) _ _ _; intro _
  step*

/-- **Spec theorem for `keystore2::metrics_store::show_digest`**

termination only: `show_digest` formats a digest bitmap (displayed bits 0..6, mask `0x7f`: `N`,
`M`, `1`, `4`, `2`, `3`, `5`), appending `(full:{v:#010x})` when any undisplayed bit is set.
In extraction, `core::fmt::Arguments` is erased to `Unit` (idealisation I10) and diagnostic
formatting text is not specified (idealisation I6), so the output string text is not constrained.
This theorem guarantees that all bit-position shifts and mask checks terminate without overflow or
panic for every `i32` input `v`.
Hypotheses: `ExternalsMore.ToStringSpec` for `"".to_string()` only when `(v.bv &&& ~~~0x7f#32) =
0#32` (no undisplayed bits set), and `AllocFmtFormatSpec` for `alloc::fmt::format`.
Domain: all `v : i32`; call sites: metrics_store.rs:1103, 1105, 1107.
Intent: metrics_store.rs:1141-1151. -/
@[step]
theorem show_digest_spec (v : Std.I32)
    (h_tostr : (v.bv &&& ~~~0x7f#32) = 0#32 → ExternalsMore.ToStringSpec)
    (h_fmt : AllocFmtFormatSpec) :
    show_digest v ⦃ (_ : String) =>
      True ⦄ := by
  unfold show_digest
  step with add_zero_i32_spec as ⟨i, hi⟩; subst hi
  step with cast_i32_self_spec as ⟨i1, hi1⟩; subst hi1
  step with shl_one_i32_spec 6#i32 (by decide) as ⟨i2, hi2⟩
  step as ⟨displayed_mask, _, hdm⟩
  step with add_zero_i32_spec as ⟨i3, hi3⟩; subst hi3
  step with cast_i32_self_spec as ⟨i4, hi4⟩; subst hi4
  step with shl_one_i32_spec 5#i32 (by decide) as ⟨i5, hi5⟩
  step as ⟨displayed_mask1, _, hdm1⟩
  step with add_zero_i32_spec as ⟨i6, hi6⟩; subst hi6
  step with cast_i32_self_spec as ⟨i7, hi7⟩; subst hi7
  step with shl_one_i32_spec 4#i32 (by decide) as ⟨i8, hi8⟩
  step as ⟨displayed_mask2, _, hdm2⟩
  step with add_zero_i32_spec as ⟨i9, hi9⟩; subst hi9
  step with cast_i32_self_spec as ⟨i10, hi10⟩; subst hi10
  step with shl_one_i32_spec 3#i32 (by decide) as ⟨i11, hi11⟩
  step as ⟨displayed_mask3, _, hdm3⟩
  step with add_zero_i32_spec as ⟨i12, hi12⟩; subst hi12
  step with cast_i32_self_spec as ⟨i13, hi13⟩; subst hi13
  step with shl_one_i32_spec 2#i32 (by decide) as ⟨i14, hi14⟩
  step as ⟨displayed_mask4, _, hdm4⟩
  step with add_zero_i32_spec as ⟨i15, hi15⟩; subst hi15
  step with cast_i32_self_spec as ⟨i16, hi16⟩; subst hi16
  step with shl_one_i32_spec 1#i32 (by decide) as ⟨i17, hi17⟩
  step as ⟨displayed_mask5, _, hdm5⟩
  step with add_zero_i32_spec as ⟨i18, hi18⟩; subst hi18
  step with cast_i32_self_spec as ⟨i19, hi19⟩; subst hi19
  step with shl_one_i32_spec 0#i32 (by decide) as ⟨i20, hi20⟩
  step as ⟨displayed_mask6, _, hdm6⟩
  step as ⟨undisplayed_mask, hum⟩
  step as ⟨undisplayed, _, hu⟩
  have h_undisp : undisplayed.bv = v.bv &&& ~~~0x7f#32 := by
    have humbv : undisplayed_mask.bv = ~~~displayed_mask6.bv := by rw [hum]; rfl
    simp only [hu, humbv, hdm6, hdm5, hdm4, hdm3, hdm2, hdm1, hdm, hi20, hi17, hi14, hi11, hi8,
      hi5, hi2]
    rfl
  step with extra_branch_spec v undisplayed 0x7f#32 h_undisp h_tostr h_fmt as ⟨extra⟩
  apply bit_branch_step v 6#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 5#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 4#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 3#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 2#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 1#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 0#i32 (by decide) _ _ _; intro _
  step*

/-- **Spec theorem for `keystore2::metrics_store::show_blockmode`**

termination only: `show_blockmode` formats a block-mode bitmap (displayed bits 1..4, mask `0x1e`:
`E`, `C`, `T`, `G`), appending `(full:{v:#010x})` when any undisplayed bit is set.
In extraction, `core::fmt::Arguments` is erased to `Unit` (idealisation I10) and diagnostic
formatting text is not specified (idealisation I6), so the output string text is not constrained.
This theorem guarantees that all bit-position shifts and mask checks terminate without overflow or
panic for every `i32` input `v`.
Hypotheses: `ExternalsMore.ToStringSpec` for `"".to_string()` only when `(v.bv &&& ~~~0x1e#32) =
0#32` (no undisplayed bits set), and `AllocFmtFormatSpec` for `alloc::fmt::format`.
Domain: all `v : i32`; call sites: metrics_store.rs:1103, 1105, 1107.
Intent: metrics_store.rs:1153-1160. -/
@[step]
theorem show_blockmode_spec (v : Std.I32)
    (h_tostr : (v.bv &&& ~~~0x1e#32) = 0#32 → ExternalsMore.ToStringSpec)
    (h_fmt : AllocFmtFormatSpec) :
    show_blockmode v ⦃ (_ : String) =>
      True ⦄ := by
  unfold show_blockmode
  step with add_zero_i32_spec as ⟨i, hi⟩; subst hi
  step with cast_i32_self_spec as ⟨i1, hi1⟩; subst hi1
  step with shl_one_i32_spec 4#i32 (by decide) as ⟨i2, hi2⟩
  step as ⟨displayed_mask, _, hdm⟩
  step with add_zero_i32_spec as ⟨i3, hi3⟩; subst hi3
  step with cast_i32_self_spec as ⟨i4, hi4⟩; subst hi4
  step with shl_one_i32_spec 3#i32 (by decide) as ⟨i5, hi5⟩
  step as ⟨displayed_mask1, _, hdm1⟩
  step with add_zero_i32_spec as ⟨i6, hi6⟩; subst hi6
  step with cast_i32_self_spec as ⟨i7, hi7⟩; subst hi7
  step with shl_one_i32_spec 2#i32 (by decide) as ⟨i8, hi8⟩
  step as ⟨displayed_mask2, _, hdm2⟩
  step with add_zero_i32_spec as ⟨i9, hi9⟩; subst hi9
  step with cast_i32_self_spec as ⟨i10, hi10⟩; subst hi10
  step with shl_one_i32_spec 1#i32 (by decide) as ⟨i11, hi11⟩
  step as ⟨displayed_mask3, _, hdm3⟩
  step as ⟨undisplayed_mask, hum⟩
  step as ⟨undisplayed, _, hu⟩
  have h_undisp : undisplayed.bv = v.bv &&& ~~~0x1e#32 := by
    have humbv : undisplayed_mask.bv = ~~~displayed_mask3.bv := by rw [hum]; rfl
    simp only [hu, humbv, hdm3, hdm2, hdm1, hdm, hi11, hi8, hi5, hi2]
    rfl
  step with extra_branch_spec v undisplayed 0x1e#32 h_undisp h_tostr h_fmt as ⟨extra⟩
  apply bit_branch_step v 4#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 3#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 2#i32 (by decide) _ _ _; intro _
  apply bit_branch_step v 1#i32 (by decide) _ _ _; intro _
  step*

end keystore2.metrics_store
