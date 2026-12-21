/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore

/-!
# Definitions for the statements about `km_compat.rs`

The bytes that `unwrap_keyblob` looks at, and two assumptions about external functions: the
prefix test `starts_with` and the comparison of a slice with a vector. Nothing here is an
axiom.
-/

namespace Keystore2Verify.KmCompat
open Aeneas Aeneas.Std Result keystore2
open keystore2.core.slice.Slice renaming starts_with → sliceStartsWith
open keystore2.Shared0Slice.Insts.CoreCmpPartialEqVec renaming eq → sliceVecEq

/-- The bytes of `keyblob` after the wrapper prefix `KEYBLOB_PREFIX`. -/
def unwrapRest (keyblob : Slice Std.U8) : List Std.U8 :=
  keyblob.val.drop km_compat.KEYBLOB_PREFIX.length

/-- The inner key blob of a wrapped blob: the bytes after the prefix, without the last `n`
bytes. Here `n` is the length of an HMAC-SHA256 tag. -/
def unwrapInner (keyblob : Slice Std.U8) (n : Nat) : List Std.U8 :=
  (unwrapRest keyblob).take ((unwrapRest keyblob).length - n)

/-- The tag of a wrapped blob: the last `n` bytes after the prefix. -/
def unwrapTag (keyblob : Slice Std.U8) (n : Nat) : List Std.U8 :=
  (unwrapRest keyblob).drop ((unwrapRest keyblob).length - n)

/-- Assumption about an external function: `<[T]>::starts_with` (register record
`ks2-ext-core-slice-slice-starts-with`). For bytes: `f s p` never panics, and it returns `true`
exactly when the bytes `p` are a prefix of the bytes `s`.
Domain: every two byte slices; call sites: all translated uses (not restricted). -/
def CoreSliceStartsWithAssumption (f : Slice Std.U8 → Slice Std.U8 → Result Bool) : Prop :=
  ∀ s p : Slice Std.U8, ∃ b, f s p = ok b ∧ (b = true ↔ p.val <+: s.val)

/-- The assumption `CoreSliceStartsWithAssumption` at the extracted `starts_with` for bytes.
Source: `core/src/slice/mod.rs`, `starts_with` (`self.len() >= n && needle == &self[..n]` with
`n = needle.len()`: no index can be out of range).
Domain: every two byte slices; call sites: all translated uses (not restricted). -/
def CoreSliceStartsWithSpec : Prop :=
  CoreSliceStartsWithAssumption (sliceStartsWith core.cmp.PartialEqU8)

/-- Assumption about an external function: the equality `&[u8] == Vec<u8>` (register record
`ks2-ext-shared0slice-insts-corecmppartialeqvec-eq`). `f s v` never panics, and it returns `true`
exactly when the two byte sequences are equal.
Domain: every byte slice and byte vector; call sites: all translated uses (not restricted). -/
def Shared0SliceEqAssumption (f : Slice Std.U8 → alloc.vec.Vec Std.U8 → Result Bool) : Prop :=
  ∀ (s : Slice Std.U8) (v : alloc.vec.Vec Std.U8),
    ∃ b, f s v = ok b ∧ (b = true ↔ s.val = v.val)

/-- The assumption `Shared0SliceEqAssumption` at the extracted equality, with the global
allocator. Source: `alloc/src/vec/partial_eq.rs:25`, `PartialEq<Vec<U, A>> for &[T]`
(`__impl_slice_eq1!`: `self[..] == other[..]`, the length and then the elements).
Domain: every byte slice and byte vector; call sites: all translated uses (not restricted). -/
def Shared0SliceEqSpec : Prop :=
  Shared0SliceEqAssumption (sliceVecEq alloc.alloc.Global core.cmp.PartialEqU8)

/-- Assumption about an external constant: `keystore2_crypto::HMAC_SHA256_LEN` (record
`ks2-ext-keystore2-crypto-hmac-sha256-len`) is 32. Source: keystore2/src/crypto/lib.rs:43
(`pub const HMAC_SHA256_LEN: usize = 32;`).
Domain: the constant; call sites: km_compat.rs:92, 108, 111. -/
def HmacSha256LenSpec : Prop :=
  ExternalsMore.AidlConstAssumption keystore2_crypto.HMAC_SHA256_LEN 32#usize

/-- The shape of an assumption about an external function, over a function `hmac` with the
signature of `keystore2_crypto::hmac_sha256`: the call never panics, an `Ok` tag has 32 bytes, and
an error is `HmacSha256Failed`.
The closed instance `HmacSha256Spec` fixes `hmac` to the extracted symbol; another function with
this signature (for example one that truncates the tag, as sw_keyblob.rs:269-271 does after the
call) is no instance that a statement uses. Idealisation: allocation never fails (the call
allocates the 32-byte tag buffer).
Domain: the closed instance; call sites: km_compat.rs:95, 112 (through `HmacSha256Spec`). -/
def HmacSha256Assumption
    (hmac : Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result (alloc.vec.Vec Std.U8) keystore2_crypto.error.Error)) : Prop :=
  ∀ key msg, ∃ r, hmac key msg = ok r ∧ (∀ tag, r = .Ok tag → tag.val.length = 32) ∧
    ∀ x, r = .Err x → x = keystore2_crypto.error.Error.HmacSha256Failed

/-- Assumption about an external function: `keystore2_crypto::hmac_sha256` never panics, an `Ok`
tag has 32 bytes, and an error is `HmacSha256Failed`. It is `HmacSha256Assumption` at the
extracted symbol. Its record is the one of the fixed `Externals.KeystoreCryptoHmacSha256Spec`,
which states only the length of an `Ok` tag; this assumption adds that the call returns and which
error it gives. Source: keystore2/src/crypto/lib.rs:84-96: the
tag buffer is `vec![0; HMAC_SHA256_LEN]` (32 bytes), and the BoringSSL call `hmacSha256` returns
a `bool`, mapped to `Ok(tag)` or `Err(Error::HmacSha256Failed)`; nothing in the function panics.
Idealisation: allocation never fails. The calls are those of `unwrap_keyblob` (km_compat.rs:95,
112) and that of `KeyBlob::compute_hmac` (sw_keyblob.rs:269).
Domain: every key and message; call sites: all translated uses (not restricted). -/
def HmacSha256Spec : Prop := HmacSha256Assumption keystore2_crypto.hmac_sha256

/-- The `error!` on an HMAC error returns (km_compat.rs:113-118). -/
def HmacErrorLogContract : Prop :=
  Externals.LogLevelPartialCmpSpec ∧
  (core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
      log.Level.Error log.STATIC_MAX_LEVEL = ok true →
    Externals.LogMaxLevelSpec ∧
    ∀ lf, log.max_level = ok lf →
      core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
        log.Level.Error lf = ok true →
      Externals.LogLocSpec ∧ Externals.LogPrivateApiLogSpec)

/-- On a wrapped `keyblob`, `hmac_sha256` of the inner blob, then `==` or `error!`, return. -/
def KeyblobHmacContract (keyblob : Slice Std.U8) : Prop :=
  km_compat.KEYBLOB_PREFIX.val <+: keyblob.val → 32 ≤ (unwrapRest keyblob).length →
    ∀ inner : Slice Std.U8, inner.val = unwrapInner keyblob 32 →
      keystore2_crypto.hmac_sha256 km_compat.KEYBLOB_HMAC_KEY inner ⦃ fun _ => True ⦄ ∧
      (∀ tag, keystore2_crypto.hmac_sha256 km_compat.KEYBLOB_HMAC_KEY inner = ok (.Ok tag) →
        Shared0SliceEqSpec) ∧
      (∀ x, keystore2_crypto.hmac_sha256 km_compat.KEYBLOB_HMAC_KEY inner = ok (.Err x) →
        HmacErrorLogContract)

end Keystore2Verify.KmCompat
