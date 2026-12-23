/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.EcCrypto.AgreeKey

/-!
# Regression tests for `ECDHPrivateKey::agree_key_spec`

Tests contrasting the previous and strengthened specifications of `agree_key`:
1. Wrong-answer rejection: an `Ok` key when peer point decoding fails, a mismatched
   error from an unreached step, and an unlinked 32-byte key on full success.
2. Precondition coverage: an early sender-extract failure when unreached `ecdh_compute_key`
   fails at the Aeneas `Result` level.
3. Parametric witness showing the test premises are jointly satisfiable.
-/

namespace Keystore2Verify.Tests.EcCrypto.AgreeKey
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.EcCrypto
open keystore2.ec_crypto.ECDHPrivateKey

/-- Previous postcondition of `agree_key_spec`. -/
private def oldPost (root : anyhow.Error → ErrRoot) (self : ec_crypto.ECDHPrivateKey)
    (other : Slice Std.U8) (version : keystore2_crypto.EcdhComputeKeyVersion)
    (result : core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) : Prop :=
  match result with
  | .Ok key => ∃ s, zvecDeref key = ok s ∧ s.length = 32
  | .Err e' =>
    ∃ ce, root e' = ErrRoot.crypto ce ∧
      ((∃ a b, keystore2_crypto.hkdf_extract a b = ok (.Err ce)) ∨
       keystore2_crypto.ec_point_oct_to_point other = ok (.Err ce) ∨
       (∃ eps, keystore2_crypto.ecdh_compute_key eps self version = ok (.Err ce)) ∨
       (∃ prk, keystore2_crypto.hkdf_expand keystore2_crypto.AES_256_KEY_LENGTH prk aesKeyInfo =
         ok (.Err ce)))

/-- Strengthened postcondition of `agree_key_spec`. -/
private def newPost (root : anyhow.Error → ErrRoot) (self : ec_crypto.ECDHPrivateKey)
    (salt other sender recipient : Slice Std.U8)
    (version : keystore2_crypto.EcdhComputeKeyVersion)
    (result : core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) : Prop :=
  match result with
  | .Ok key =>
    (∃ k1 s1 k2 pt eps sec ss s2 prk s3,
      keystore2_crypto.hkdf_extract sender salt = ok (.Ok k1) ∧ zvecDeref k1 = ok s1 ∧
      keystore2_crypto.hkdf_extract recipient s1 = ok (.Ok k2) ∧
      keystore2_crypto.ec_point_oct_to_point other = ok (.Ok pt) ∧
      keystore2_crypto.OwnedECPoint.get_point pt = ok eps ∧
      keystore2_crypto.ecdh_compute_key eps self version = ok (.Ok sec) ∧
      zvecDeref sec = ok ss ∧ zvecDeref k2 = ok s2 ∧
      keystore2_crypto.hkdf_extract ss s2 = ok (.Ok prk) ∧ zvecDeref prk = ok s3 ∧
      keystore2_crypto.hkdf_expand keystore2_crypto.AES_256_KEY_LENGTH s3 aesKeyInfo =
        ok (.Ok key)) ∧
    ∃ s, zvecDeref key = ok s ∧ s.length = 32
  | .Err e' =>
    ∃ ce, root e' = ErrRoot.crypto ce ∧
      (keystore2_crypto.hkdf_extract sender salt = ok (.Err ce) ∨
       (∃ k1 s1, keystore2_crypto.hkdf_extract sender salt = ok (.Ok k1) ∧ zvecDeref k1 = ok s1 ∧
         keystore2_crypto.hkdf_extract recipient s1 = ok (.Err ce)) ∨
       (∃ k1 s1 k2, keystore2_crypto.hkdf_extract sender salt = ok (.Ok k1) ∧
         zvecDeref k1 = ok s1 ∧ keystore2_crypto.hkdf_extract recipient s1 = ok (.Ok k2) ∧
         keystore2_crypto.ec_point_oct_to_point other = ok (.Err ce)) ∨
       (∃ k1 s1 k2 pt eps, keystore2_crypto.hkdf_extract sender salt = ok (.Ok k1) ∧
         zvecDeref k1 = ok s1 ∧ keystore2_crypto.hkdf_extract recipient s1 = ok (.Ok k2) ∧
         keystore2_crypto.ec_point_oct_to_point other = ok (.Ok pt) ∧
         keystore2_crypto.OwnedECPoint.get_point pt = ok eps ∧
         keystore2_crypto.ecdh_compute_key eps self version = ok (.Err ce)) ∨
       (∃ k1 s1 k2 pt eps sec ss s2, keystore2_crypto.hkdf_extract sender salt = ok (.Ok k1) ∧
         zvecDeref k1 = ok s1 ∧ keystore2_crypto.hkdf_extract recipient s1 = ok (.Ok k2) ∧
         keystore2_crypto.ec_point_oct_to_point other = ok (.Ok pt) ∧
         keystore2_crypto.OwnedECPoint.get_point pt = ok eps ∧
         keystore2_crypto.ecdh_compute_key eps self version = ok (.Ok sec) ∧
         zvecDeref sec = ok ss ∧ zvecDeref k2 = ok s2 ∧
         keystore2_crypto.hkdf_extract ss s2 = ok (.Err ce)) ∨
       (∃ k1 s1 k2 pt eps sec ss s2 prk s3,
         keystore2_crypto.hkdf_extract sender salt = ok (.Ok k1) ∧ zvecDeref k1 = ok s1 ∧
         keystore2_crypto.hkdf_extract recipient s1 = ok (.Ok k2) ∧
         keystore2_crypto.ec_point_oct_to_point other = ok (.Ok pt) ∧
         keystore2_crypto.OwnedECPoint.get_point pt = ok eps ∧
         keystore2_crypto.ecdh_compute_key eps self version = ok (.Ok sec) ∧
         zvecDeref sec = ok ss ∧ zvecDeref k2 = ok s2 ∧
         keystore2_crypto.hkdf_extract ss s2 = ok (.Ok prk) ∧ zvecDeref prk = ok s3 ∧
         keystore2_crypto.hkdf_expand keystore2_crypto.AES_256_KEY_LENGTH s3 aesKeyInfo =
           ok (.Err ce)))

/-- Against the old specification: even when peer point decoding fails, `oldPost`
accepts an `Ok` result carrying any 32-byte `ZVec`. -/
theorem old_post_accepts_ok_on_invalid_peer (root : anyhow.Error → ErrRoot)
    (self : ec_crypto.ECDHPrivateKey) (other : Slice Std.U8)
    (version : keystore2_crypto.EcdhComputeKeyVersion)
    (fakeKey : keystore2_crypto.zvec.ZVec) (s : Slice Std.U8)
    (hd : zvecDeref fakeKey = ok s) (hl : s.length = 32) :
    oldPost root self other version (.Ok fakeKey) :=
  ⟨s, hd, hl⟩

/-- Against the new specification: when peer point decoding returns `Err`, `newPost`
rejects every `Ok` result. -/
theorem new_post_rejects_ok_on_invalid_peer (root : anyhow.Error → ErrRoot)
    (self : ec_crypto.ECDHPrivateKey) (salt other sender recipient : Slice Std.U8)
    (version : keystore2_crypto.EcdhComputeKeyVersion)
    (fakeKey : keystore2_crypto.zvec.ZVec)
    (hoct : keystore2_crypto.ec_point_oct_to_point other =
      ok (.Err keystore2_crypto.error.Error.ECPoint2OctFailed)) :
    ¬ newPost root self salt other sender recipient version (.Ok fakeKey) := by
  rintro ⟨⟨_, _, _, pt, _, _, _, _, _, _, _, _, _, hpt, _⟩, _⟩
  rw [hoct] at hpt
  cases Result.ok_injective hpt

/-- Against the old specification: when `ec_point_oct_to_point` fails with
`ECPoint2OctFailed` while `ecdh_compute_key` returns `ECDHComputeKeyFailed` on
some point, `oldPost` accepts an error whose root is `ECDHComputeKeyFailed`. -/
theorem old_post_accepts_wrong_err_on_invalid_peer (root : anyhow.Error → ErrRoot)
    (self : ec_crypto.ECDHPrivateKey) (other : Slice Std.U8)
    (version : keystore2_crypto.EcdhComputeKeyVersion)
    (eps : keystore2_crypto_bindgen.ec_point_st) (eWrong : anyhow.Error)
    (hr : root eWrong = ErrRoot.crypto keystore2_crypto.error.Error.ECDHComputeKeyFailed)
    (hecdh : keystore2_crypto.ecdh_compute_key eps self version =
      ok (.Err keystore2_crypto.error.Error.ECDHComputeKeyFailed)) :
    oldPost root self other version (.Err eWrong) :=
  ⟨keystore2_crypto.error.Error.ECDHComputeKeyFailed, hr,
    Or.inr (Or.inr (Or.inl ⟨eps, hecdh⟩))⟩

/-- Against the new specification: when the first two extracts succeed and peer
point decoding fails with `ECPoint2OctFailed`, `newPost` rejects an error whose
root is `ECDHComputeKeyFailed`. -/
theorem new_post_rejects_wrong_err_on_invalid_peer (root : anyhow.Error → ErrRoot)
    (self : ec_crypto.ECDHPrivateKey) (salt other sender recipient : Slice Std.U8)
    (version : keystore2_crypto.EcdhComputeKeyVersion)
    (k1 k2 : keystore2_crypto.zvec.ZVec) (s1 : Slice Std.U8) (eWrong : anyhow.Error)
    (he1 : keystore2_crypto.hkdf_extract sender salt = ok (.Ok k1))
    (hd1 : zvecDeref k1 = ok s1)
    (he2 : keystore2_crypto.hkdf_extract recipient s1 = ok (.Ok k2))
    (hoct : keystore2_crypto.ec_point_oct_to_point other =
      ok (.Err keystore2_crypto.error.Error.ECPoint2OctFailed))
    (hr : root eWrong = ErrRoot.crypto keystore2_crypto.error.Error.ECDHComputeKeyFailed) :
    ¬ newPost root self salt other sender recipient version (.Err eWrong) := by
  rintro ⟨ce, hce, hcases⟩
  rw [hr] at hce
  injection hce with hce
  subst hce
  rcases hcases with
    h1 | ⟨k1', s1', h1, hd1', h2⟩ | ⟨_, _, _, _, _, _, h3⟩ |
    ⟨_, _, _, _, _, _, _, _, h3, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, h3, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h3, _⟩
  · rw [he1] at h1; cases Result.ok_injective h1
  · rw [he1] at h1; cases Result.ok_injective h1
    rw [hd1] at hd1'; have := Result.ok_injective hd1'; subst this
    rw [he2] at h2; cases Result.ok_injective h2
  · rw [hoct] at h3; cases Result.ok_injective h3
  · rw [hoct] at h3; cases Result.ok_injective h3
  · rw [hoct] at h3; cases Result.ok_injective h3
  · rw [hoct] at h3; cases Result.ok_injective h3

/-- Against the old specification: requiring totality of `ecdh_compute_key` on all
points rejects an early sender-extract failure when `ecdh_compute_key` fails. -/
theorem old_pre_rejects_unreached_ecdh_fail (self : ec_crypto.ECDHPrivateKey)
    (version : keystore2_crypto.EcdhComputeKeyVersion)
    (eps : keystore2_crypto_bindgen.ec_point_st)
    (hfail : keystore2_crypto.ecdh_compute_key eps self version = fail Error.panic) :
    ¬ (∀ e, ∃ r, keystore2_crypto.ecdh_compute_key e self version = ok r) := by
  intro hall
  obtain ⟨r, hr⟩ := hall eps
  rw [hfail] at hr
  simp only [Result.fail, vis_not_ok] at hr

/-- Against the new specification: when the first `hkdf_extract` returns `Err`, the
reachability-guarded `ecdh_compute_key` hypothesis holds vacuously even if
`ecdh_compute_key` fails. -/
theorem new_pre_accepts_unreached_ecdh_fail (self : ec_crypto.ECDHPrivateKey)
    (salt other sender recipient : Slice Std.U8)
    (version : keystore2_crypto.EcdhComputeKeyVersion)
    (ce : keystore2_crypto.error.Error)
    (he1 : keystore2_crypto.hkdf_extract sender salt = ok (.Err ce)) :
    ∀ k1 s1 k2 pt eps,
      keystore2_crypto.hkdf_extract sender salt = ok (.Ok k1) →
      zvecDeref k1 = ok s1 →
      keystore2_crypto.hkdf_extract recipient s1 = ok (.Ok k2) →
      keystore2_crypto.ec_point_oct_to_point other = ok (.Ok pt) →
      keystore2_crypto.OwnedECPoint.get_point pt = ok eps →
      ∃ r, keystore2_crypto.ecdh_compute_key eps self version = ok r := by
  intro k1 _ _ _ _ h1
  rw [he1] at h1
  cases Result.ok_injective h1

/-- Parametric witness showing that the test premises (two succeeding extracts,
a failing peer point decode with `ECPoint2OctFailed`, an unreached `ecdh_compute_key`
error `ECDHComputeKeyFailed`, a 32-byte key slice, and a failing unreached call)
are jointly satisfiable. -/
theorem agree_key_test_premises_satisfiable :
    ∃ (hkdfExtract : List Std.U8 → List Std.U8 →
        Result (core.result.Result (List Std.U8) keystore2_crypto.error.Error))
      (octToPoint : List Std.U8 →
        Result (core.result.Result Unit keystore2_crypto.error.Error))
      (ecdhErr : Unit → Result (core.result.Result (List Std.U8) keystore2_crypto.error.Error))
      (ecdhFail : Unit → Result (core.result.Result (List Std.U8) keystore2_crypto.error.Error))
      (fakeKey : List Std.U8),
      fakeKey.length = 32 ∧
      hkdfExtract [1#u8] [2#u8] = ok (.Ok [3#u8]) ∧
      hkdfExtract [4#u8] [3#u8] = ok (.Ok [5#u8]) ∧
      octToPoint [0#u8] = ok (.Err keystore2_crypto.error.Error.ECPoint2OctFailed) ∧
      ecdhErr () = ok (.Err keystore2_crypto.error.Error.ECDHComputeKeyFailed) ∧
      ecdhFail () = fail Error.panic :=
  ⟨fun a _ => ok (.Ok (if a = [1#u8] then [3#u8] else [5#u8])),
   fun _ => ok (.Err keystore2_crypto.error.Error.ECPoint2OctFailed),
   fun _ => ok (.Err keystore2_crypto.error.Error.ECDHComputeKeyFailed),
   fun _ => fail Error.panic,
   List.replicate 32 7#u8,
   by simp only [List.length_replicate], rfl, rfl, rfl, rfl, rfl⟩

end Keystore2Verify.Tests.EcCrypto.AgreeKey
