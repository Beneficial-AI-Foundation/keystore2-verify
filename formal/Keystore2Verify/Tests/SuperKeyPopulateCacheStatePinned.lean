/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.SuperKey.PopulateCacheFromSuperKeyBlob

/-!
# Regression test for `SuperKeyManager::populate_cache_from_super_key_blob` post-state pinning

Verifies that:
1. The previous postcondition omitted `install_credential_encrypted_key_for_user self user k =
   ok (.Ok (), self1)`, so two distinct post-states `s1 ≠ s2` (for example under duplicate map
   observations or distinct weak handles pointing to the same key) could both satisfy `OldPost`.
2. The strengthened postcondition pins `self1` directly to the return value of
   `install_credential_encrypted_key_for_user`, rejecting `s2` (`¬ NewPost`) and making the
   postcondition uniquely determine `(res, self1)`.
-/

namespace Keystore2Verify.Tests.SuperKeyPopulateCacheStatePinned
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.Globals Keystore2Verify.SuperKey

/-- Parametric copy of the previous `.Ok` postcondition (omitting `install = ok (.Ok (), self1)`).
-/
private def OldOkPostP {S UK KI C V W K R : Type}
    (userKeys : S → UK) (keyIndex : S → KI) (cache : S → C)
    (ukEnts : UK → List (utils.AndroidUserId × V)) (cred : V → Option K)
    (rest : V → R) (restEmpty : R) (kiEnts : KI → List (Std.I64 × W))
    (weakTo : W → K → Prop) (self : S) (user : utils.AndroidUserId)
    (entryId : Std.I64) (k : K) (self1 : S) : Prop :=
  cache self1 = cache self ∧
  (∃ w, MapUpdate kiEnts (keyIndex self) (keyIndex self1) entryId w ∧ weakTo w k) ∧
  CredentialInstalled ukEnts cred rest restEmpty (userKeys self) (userKeys self1) user k

/-- Parametric copy of the strengthened `.Ok` postcondition (pinning `install self user k`). -/
private def NewOkPostP {S UK KI C V W K R Err : Type}
    (userKeys : S → UK) (keyIndex : S → KI) (cache : S → C)
    (ukEnts : UK → List (utils.AndroidUserId × V)) (cred : V → Option K)
    (rest : V → R) (restEmpty : R) (kiEnts : KI → List (Std.I64 × W))
    (weakTo : W → K → Prop)
    (install : S → utils.AndroidUserId → K → Result (core.result.Result Unit Err × S))
    (self : S) (user : utils.AndroidUserId) (entryId : Std.I64) (k : K) (self1 : S) : Prop :=
  install self user k = ok (.Ok (), self1) ∧
  OldOkPostP userKeys keyIndex cache ukEnts cred rest restEmpty kiEnts weakTo self user entryId
    k self1

/-- Concrete model state where `W = Nat` (two distinct weak handles `0` and `1` both satisfy
`weakTo _ k = True`) and `install` returns state `s1` (with handle `0`), not `s2` (handle `1`). -/
private structure MockState where
  uk : List (utils.AndroidUserId × (Option Unit × Bool))
  ki : List (Std.I64 × Nat)

private def sInit : MockState := ⟨[], []⟩
private def s1 : MockState := ⟨[(7#i32, (some (), false))], [(41#i64, 0)]⟩
private def s2 : MockState := ⟨[(7#i32, (some (), false))], [(41#i64, 1)]⟩

private def installM :
    MockState → utils.AndroidUserId → Unit → Result (core.result.Result Unit Unit × MockState) :=
  fun _ _ _ => ok (.Ok (), s1)

/-- Against the previous postcondition: `s1 ≠ s2`, yet BOTH `s1` and `s2` satisfy `OldOkPostP`. -/
theorem old_accepts_distinct_post_states :
    s1 ≠ s2 ∧
    OldOkPostP MockState.uk MockState.ki (fun _ => ()) id Prod.fst Prod.snd false id
      (fun _ _ => True) sInit 7#i32 41#i64 () s1 ∧
    OldOkPostP MockState.uk MockState.ki (fun _ => ()) id Prod.fst Prod.snd false id
      (fun _ _ => True) sInit 7#i32 41#i64 () s2 := by
  refine ⟨?_, ⟨rfl, ⟨0, ?_, trivial⟩, ?_⟩, ⟨rfl, ⟨1, ?_, trivial⟩, ?_⟩⟩
  · intro h
    have hki := congrArg MockState.ki h
    simp only [s1, s2, List.cons.injEq, Prod.mk.injEq, and_true] at hki
    exact absurd hki.2 (by decide)
  · exact ⟨fun e => by simp only [s1, sInit, id_eq, List.mem_singleton, List.not_mem_nil,
      false_and, or_false], by simp only [s1, id_eq, NodupKeys, List.map_cons, List.map_nil,
      List.nodup_singleton]⟩
  · refine ⟨(some (), false), rfl, Or.inr ⟨(fun _ h => nomatch h), rfl⟩, ?_⟩
    exact ⟨fun e => by simp only [s1, sInit, id_eq, List.mem_singleton, List.not_mem_nil,
      false_and, or_false], by simp only [s1, id_eq, NodupKeys, List.map_cons, List.map_nil,
      List.nodup_singleton]⟩
  · exact ⟨fun e => by simp only [s2, sInit, id_eq, List.mem_singleton, List.not_mem_nil,
      false_and, or_false], by simp only [s2, id_eq, NodupKeys, List.map_cons, List.map_nil,
      List.nodup_singleton]⟩
  · refine ⟨(some (), false), rfl, Or.inr ⟨(fun _ h => nomatch h), rfl⟩, ?_⟩
    exact ⟨fun e => by simp only [s2, sInit, id_eq, List.mem_singleton, List.not_mem_nil,
      false_and, or_false], by simp only [s2, id_eq, NodupKeys, List.map_cons, List.map_nil,
      List.nodup_singleton]⟩

/-- Against the strengthened postcondition: `s1` is accepted, `s2` is rejected, and at the real
symbols `populate_cache_from_super_key_blob_spec`'s postcondition uniquely pins `self1`. -/
theorem new_rejects_second_state_and_pins_real_post
    (view : SuperKeyArc → SuperKeyFields SuperKeyArc)
    (ukEnts : UserKeyEntries) (kiEnts : KeyIndexEntries) (weakTo : WeakToArc)
    (self : super_key.SuperKeyManager) (user : utils.AndroidUserId)
    (algorithm : super_key.SuperEncryptionAlgorithm)
    (entry : database.KeyEntry) (pw : keystore2_crypto.Password)
    (k1 k2 : SuperKeyArc) (m1 m2 : super_key.SuperKeyManager)
    (h1 : super_key.SuperKeyManager.extract_super_key_from_key_entry
        algorithm entry pw none = ok (.Ok k1) ∧
      super_key.SuperKeyManager.install_credential_encrypted_key_for_user
        self user k1 = ok (.Ok (), m1) ∧
      view k1 = ⟨algorithm, .DatabaseId entry.id, none⟩ ∧ PasswordBlob entry ∧
      m1.data.boot_level_key_cache = self.data.boot_level_key_cache ∧
      (∃ w, MapUpdate kiEnts self.data.key_index m1.data.key_index entry.id w ∧ weakTo w k1) ∧
      CredentialInstalled ukEnts super_key.UserSuperKeys.credential_encrypted userKeysRest
        (none, none, none) self.data.user_keys m1.data.user_keys user k1)
    (h2 : super_key.SuperKeyManager.extract_super_key_from_key_entry
        algorithm entry pw none = ok (.Ok k2) ∧
      super_key.SuperKeyManager.install_credential_encrypted_key_for_user
        self user k2 = ok (.Ok (), m2) ∧
      view k2 = ⟨algorithm, .DatabaseId entry.id, none⟩ ∧ PasswordBlob entry ∧
      m2.data.boot_level_key_cache = self.data.boot_level_key_cache ∧
      (∃ w, MapUpdate kiEnts self.data.key_index m2.data.key_index entry.id w ∧ weakTo w k2) ∧
      CredentialInstalled ukEnts super_key.UserSuperKeys.credential_encrypted userKeysRest
        (none, none, none) self.data.user_keys m2.data.user_keys user k2) :
    ¬ NewOkPostP MockState.uk MockState.ki (fun _ => ()) id Prod.fst Prod.snd false id
        (fun _ _ => True) installM sInit 7#i32 41#i64 () s2 ∧
    k1 = k2 ∧ m1 = m2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨hinst, _⟩
    have hEq := (Prod.mk.inj (Result.ok_injective hinst)).2
    exact old_accepts_distinct_post_states.1 hEq
  · have he := h1.1.symm.trans h2.1
    exact core.result.Result.Ok.inj (Result.ok_injective he)
  · have hk : k1 = k2 := core.result.Result.Ok.inj (Result.ok_injective (h1.1.symm.trans h2.1))
    subst hk
    exact (Prod.mk.inj (Result.ok_injective (h1.2.1.symm.trans h2.2.1))).2

end Keystore2Verify.Tests.SuperKeyPopulateCacheStatePinned
