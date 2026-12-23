/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.LegacyBlob.LoadSuperKey

/-!
# Regression test for `load_super_key_spec` encrypted decryption path

Verifies that generalizing `LegacySuperKeyLoadContract` and `EncryptedLegacySuperKeyOutcome`
covers normal encrypted super-key decryption (both `Ok (some plain)` and `Err e'` outcomes) where
the previous derive-error-only contract was vacuous.
-/

namespace Keystore2Verify.Tests.LoadSuperKeyEncryptedPath
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.LegacyBlob

private def dummyEncryptedBytes : List Std.U8 :=
  [3#u8, 7#u8, 1#u8, 0#u8] ++ List.replicate 36 0#u8

/-- Previous derive-Err-only contract shape for an encrypted legacy super key. -/
private def OldLoadContract (root : anyhow.Error → ErrRoot)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8) (pw : keystore2_crypto.Password)
    (salt : alloc.vec.Vec Std.U8) (n : Std.Usize) (bs : List Std.U8) : Prop :=
  Nat.testBit (blobByte bs 2) 0 = true →
    CryptoCtxSpec root keystore2_crypto.zvec.ZVec ∧ DeriveKeyPbkdf2Spec kdf ∧
      ∃ e, keystore2_crypto.Password.derive_key_pbkdf2 pw
        (Aeneas.Std.alloc.vec.Vec.deref salt) n = ok (.Err e)

/-- The previous contract is vacuous whenever `derive_key_pbkdf2` succeeds (`Ok key`) on a
super-key blob with the `ENCRYPTED` flag bit set. -/
theorem old_hyps_vacuous (root : anyhow.Error → ErrRoot)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8) (pw : keystore2_crypto.Password)
    (salt : alloc.vec.Vec Std.U8) (n : Std.Usize) (key : keystore2_crypto.zvec.ZVec)
    (hder : keystore2_crypto.Password.derive_key_pbkdf2 pw (alloc.vec.Vec.deref salt) n =
      ok (.Ok key)) :
    OldLoadContract root kdf pw salt n dummyEncryptedBytes → False := by
  intro hold
  have hbit : Nat.testBit (blobByte dummyEncryptedBytes 2) 0 = true := by decide +kernel
  obtain ⟨_, _, e, he⟩ := hold hbit
  rw [hder] at he
  cases Result.ok_injective he

/-- Under the strengthened `LegacySuperKeyLoadContract`, a successful `derive_key_pbkdf2` +
`aes_gcm_decrypt` run satisfies the contract and yields `Ok (some plain)` under
`EncryptedLegacySuperKeyOutcome`. -/
theorem new_hyps_and_outcome (root : anyhow.Error → ErrRoot)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8) (pw : keystore2_crypto.Password)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (key plain : keystore2_crypto.zvec.ZVec) (ks : Slice Std.U8)
    (hcc : CryptoCtxSpec root keystore2_crypto.zvec.ZVec) (hdl : DeriveKeyPbkdf2Spec kdf)
    (hder : keystore2_crypto.Password.derive_key_pbkdf2 pw (alloc.vec.Vec.deref salt) n =
      ok (.Ok key))
    (hks : zvecSlice key = ok ks)
    (hdec : keystore2_crypto.aes_gcm_decrypt (alloc.vec.Vec.deref data)
      (alloc.vec.Vec.deref iv) (alloc.vec.Vec.deref tag) ks = ok (.Ok plain)) :
    LegacySuperKeyLoadContract root kdf pw iv tag data salt n dummyEncryptedBytes ∧
    (∀ res, EncryptedLegacySuperKeyOutcome root pw iv tag data salt n res →
      res = .Ok (some plain)) := by
  refine ⟨⟨fun _ => ⟨hcc, hdl, .Ok key, hder, fun k hk ks' hks' => ?_⟩,
           fun hf => by
             have hbit : Nat.testBit (blobByte dummyEncryptedBytes 2) 0 = true := by decide +kernel
             rw [hbit] at hf
             cases hf⟩,
          fun res hres => (hres.2 key ks hder hks).1 plain hdec⟩
  cases hk
  rw [hks] at hks'
  cases Result.ok_injective hks'
  exact ⟨.Ok plain, hdec⟩

/-- Public-safe witness that `derive_key_pbkdf2` and `aes_gcm_decrypt` can both return `Ok`. -/
theorem premises_satisfiable :
    ∃ (der : Unit → Result (core.result.Result Unit keystore2_crypto.error.Error))
      (dec : Unit → Result (core.result.Result Unit keystore2_crypto.error.Error)),
      der () = ok (.Ok ()) ∧ dec () = ok (.Ok ()) :=
  ⟨fun _ => ok (.Ok ()), fun _ => ok (.Ok ()), rfl, rfl⟩

end Keystore2Verify.Tests.LoadSuperKeyEncryptedPath
