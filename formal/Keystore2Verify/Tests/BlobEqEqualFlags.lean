/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.LegacyBlob.BlobEq
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Regression test: `Blob::eq` equal-flags coverage

The previous `@[step]` statement of `Blob.Insts.CoreCmpPartialEqBlob.eq_spec`
required `self.flags ≠ other.flags`, excluding all comparisons between blobs
with matching flags.

This file checks:
1. The previous precondition rejects equal-flags blobs (`flags = 0x80` and
   `flags = 0x00`).
2. The updated `eq_spec` accepts equal-flags blobs and proves `true` for equal
   payloads, `false` for mismatched payload variants, and field-wise equality
   for `Encrypted` payloads directly from the spec.
-/

namespace Keystore2Verify.Tests.BlobEqEqualFlags
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.LegacyBlob

private def v7 : alloc.vec.Vec Std.U8 := alloc.vec.Vec.from [7#u8] (by scalar_tac)
private def b80 : legacy_blob.Blob := ⟨128#u8, .Generic v7⟩
private def b0Generic : legacy_blob.Blob := ⟨0#u8, .Generic v7⟩
private def b0Chars : legacy_blob.Blob := ⟨0#u8, .Characteristics v7⟩

/-- Against the previous statement: equal flags (`0x80 = 0x80`) violate the old
precondition `self.flags ≠ other.flags`. -/
theorem old_pre_rejects_equal_flags : ¬ (b80.flags ≠ b80.flags) :=
  fun h => h rfl

/-- Against the updated statement: equal flags with equal `Generic` payloads
return `true`, and equal flags with distinct payload variants (`Generic` vs
`Characteristics`) return `false`, proved directly from `eq_spec`. -/
theorem new_spec_accepts_equal_flags :
    legacy_blob.Blob.Insts.CoreCmpPartialEqBlob.eq b80 b80 ⦃ fun r => r = true ⦄ ∧
    legacy_blob.Blob.Insts.CoreCmpPartialEqBlob.eq b0Generic b0Chars ⦃ fun r => r = false ⦄ := by
  refine ⟨?_, ?_⟩
  · exact WP.spec_mono
      (legacy_blob.Blob.Insts.CoreCmpPartialEqBlob.eq_spec b80 b80 (fun _ => ())
        (fun _ _ _ h1 _ => nomatch h1))
      fun r hr => by simpa [b80] using (hr.2 rfl).2.1 v7 v7 rfl rfl
  · exact WP.spec_mono
      (legacy_blob.Blob.Insts.CoreCmpPartialEqBlob.eq_spec b0Generic b0Chars (fun _ => ())
        (fun _ _ _ h1 _ => nomatch h1))
      fun r hr => (hr.2 rfl).1 (by decide)

/-- Against the updated statement: two `Encrypted` blobs with equal flags (`4`)
compare equal iff their `iv`, `tag`, and `data` byte vectors match, proved
directly from `eq_spec`. -/
theorem new_spec_encrypted_fields (iv tag data iv' tag' data' : alloc.vec.Vec Std.U8) :
    let a : legacy_blob.Blob := ⟨4#u8, .Encrypted iv tag data⟩
    let b : legacy_blob.Blob := ⟨4#u8, .Encrypted iv' tag' data'⟩
    legacy_blob.Blob.Insts.CoreCmpPartialEqBlob.eq a b
      ⦃ fun r => r = decide (iv.val = iv'.val ∧ tag.val = tag'.val ∧ data.val = data'.val) ⦄ :=
  WP.spec_mono
    (legacy_blob.Blob.Insts.CoreCmpPartialEqBlob.eq_spec
      ⟨4#u8, .Encrypted iv tag data⟩ ⟨4#u8, .Encrypted iv' tag' data'⟩ (fun _ => ())
      (fun _ _ _ h1 _ => nomatch h1))
    fun _ hr => (hr.2 rfl).2.2.2.2.2.2.1 iv tag data iv' tag' data' rfl rfl

end Keystore2Verify.Tests.BlobEqEqualFlags
