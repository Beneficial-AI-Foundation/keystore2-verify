/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.LegacyBlob.BlobValueEq
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `PartialEq` of `keystore2::legacy_blob::Blob`

The derived `eq` of `Blob` never fails. It compares the flag bytes first: two blobs with
different flags are not equal, and two blobs with the same flags are equal exactly when their
values are.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.Blob.Insts.CoreCmpPartialEqBlob
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::legacy_blob::{impl core::cmp::PartialEq<keystore2::legacy_blob::Blob>
for keystore2::legacy_blob::Blob}::eq`**

exact: two blobs with different flags are not equal. The comparison returns `false` and
looks at no value. Two blobs with the same flags compare as their values
(`blob_eq_flags_eq`). -/
@[step]
theorem eq_spec (self other : legacy_blob.Blob) (h : self.flags ≠ other.flags) :
    eq self other ⦃ (result : Bool) =>
      result = false ⦄ := by
  unfold eq
  split
  · contradiction
  · step*

end keystore2.legacy_blob.Blob.Insts.CoreCmpPartialEqBlob

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open legacy_blob.Blob.Insts renaming CoreCmpPartialEqBlob.eq → blobEq
open legacy_blob.BlobValue.Insts renaming CoreCmpPartialEqBlobValue.eq → blobValueEq

/-- exact: two blobs with the same flags are equal exactly when their values are: the result is
that of the comparison of the two values. -/
theorem blob_eq_flags_eq (a b : legacy_blob.Blob) (h : a.flags = b.flags) :
    blobEq a b = blobValueEq a.value b.value := by
  unfold blobEq
  simp only [h, ite_true]

end Keystore2Verify.LegacyBlob
