/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `keystore2::legacy_blob::LegacyBlobLoader::make_user_path_name`

`make_user_path_name` never fails. It returns the path `<root>/user_<user>` of the directory of a
user.

Source: "keystore2/src/legacy_blob.rs"
-/

namespace keystore2.legacy_blob.LegacyBlobLoader
open Aeneas Aeneas.Std Result
open Keystore2Verify.LegacyBlob

private lemma digitChar_utf8Encode_size (d : Nat) (hd : d < 10) :
    [Nat.digitChar d].utf8Encode.size = 1 := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => decide
  | _ + 10 => omega

private lemma nat_toDigitsCore_len_lt (k fuel m : Nat) (acc : List Char)
    (hm : m < 10 ^ (k + 1)) :
    (Nat.toDigitsCore 10 fuel m acc).length ≤ acc.length + k + 1 := by
  induction k generalizing fuel m acc with
  | zero =>
    cases fuel with
    | zero => simp [Nat.toDigitsCore]
    | succ f =>
      unfold Nat.toDigitsCore
      dsimp only
      have hdiv : m / 10 = 0 := by omega
      simp [hdiv]
  | succ k ih =>
    cases fuel with
    | zero => simp [Nat.toDigitsCore]; omega
    | succ f =>
      unfold Nat.toDigitsCore
      dsimp only
      split_ifs with hdiv
      · simp
      · have hsub : m / 10 < 10 ^ (k + 1) := by
          have : 10 ^ (k + 2) = 10 ^ (k + 1) * 10 := Nat.pow_succ _ _
          omega
        have h := ih f (m / 10) (Nat.digitChar (m % 10) :: acc) hsub
        simp only [List.length_cons] at h
        omega

private lemma nat_toDigitsCore_utf8_one (fuel n : Nat) (acc : List Char)
    (hacc : ∀ c ∈ acc, [c].utf8Encode.size = 1) :
    ∀ c ∈ Nat.toDigitsCore 10 fuel n acc, [c].utf8Encode.size = 1 := by
  induction fuel generalizing n acc with
  | zero => exact hacc
  | succ f ih =>
    unfold Nat.toDigitsCore
    dsimp only
    have hd : [Nat.digitChar (n % 10)].utf8Encode.size = 1 :=
      digitChar_utf8Encode_size (n % 10) (Nat.mod_lt n (by decide))
    split_ifs
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hd
      · exact hacc c hc'
    · apply ih
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact hd
      · exact hacc c hc'

private lemma utf8Encode_size_of_one (cs : List Char)
    (h : ∀ c ∈ cs, [c].utf8Encode.size = 1) :
    cs.utf8Encode.size = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have hc : [c].utf8Encode.size = 1 := h c List.mem_cons_self
    have hcs : cs.utf8Encode.size = cs.length :=
      ih (fun x hx => h x (List.mem_cons_of_mem c hx))
    have hcons : (c :: cs).utf8Encode = [c].utf8Encode ++ cs.utf8Encode := by
      simpa using @List.utf8Encode_append [c] cs
    rw [hcons, ByteArray.size_append, hc, hcs, List.length_cons, Nat.add_comm]

private lemma utf8Bytes_len_of_one (cs : List Char)
    (h : ∀ c ∈ cs, [c].utf8Encode.size = 1) :
    (Keystore2Verify.ExternalsMore.utf8Bytes (String.ofList cs)).length = cs.length := by
  unfold Keystore2Verify.ExternalsMore.utf8Bytes
  have h1 : (String.ofList cs).toByteArray.data.toList.length = cs.utf8Encode.size := by
    simp
  simp only [List.length_map, h1]
  exact utf8Encode_size_of_one cs h

private lemma utf8Bytes_append (a b : String) :
    Keystore2Verify.ExternalsMore.utf8Bytes (a ++ b) =
      Keystore2Verify.ExternalsMore.utf8Bytes a ++ Keystore2Verify.ExternalsMore.utf8Bytes b := by
  unfold Keystore2Verify.ExternalsMore.utf8Bytes
  simp [String.toByteArray_append]

private lemma i32_decimal_utf8_len_le_usize (user : utils.AndroidUserId) :
    (Keystore2Verify.ExternalsMore.utf8Bytes
      (Keystore2Verify.ExternalsMore.decimal user.val)).length ≤ Std.Usize.max := by
  have hmax : 16 ≤ Std.Usize.max := by
    rcases System.Platform.numBits_eq with h | h <;> simp [Usize.max, Usize.numBits, h]
  have habs : user.val.natAbs ≤ 2147483648 := by
    have h1 := user.hBounds
    simp only [IScalarTy.numBits] at h1
    omega
  have hnat_bound : ∀ m : Nat, m ≤ 2147483648 →
      (Keystore2Verify.ExternalsMore.utf8Bytes (Nat.repr m)).length ≤ 10 := by
    intro m hm
    have hrepr : Nat.repr m = String.ofList (Nat.toDigitsCore 10 (m + 1) m []) := rfl
    rw [hrepr, utf8Bytes_len_of_one _ (nat_toDigitsCore_utf8_one _ _ [] (fun _ h => by cases h))]
    have hlt : m < 10 ^ (9 + 1) := by omega
    have hlen := nat_toDigitsCore_len_lt 9 (m + 1) m [] hlt
    simp only [List.length_nil, Nat.zero_add] at hlen
    exact hlen
  unfold Keystore2Verify.ExternalsMore.decimal
  cases hval : user.val with
  | ofNat n =>
    have hn : n ≤ 2147483648 := by rw [hval] at habs; exact habs
    have hts : toString (Int.ofNat n) = Nat.repr n := rfl
    rw [hts]
    exact Nat.le_trans (hnat_bound n hn) (by omega)
  | negSucc n =>
    have hn : n + 1 ≤ 2147483648 := by rw [hval] at habs; exact habs
    have hts : toString (Int.negSucc n) = "-" ++ Nat.repr (n + 1) := rfl
    rw [hts, utf8Bytes_append, List.length_append]
    have hminus : (Keystore2Verify.ExternalsMore.utf8Bytes "-").length = 1 := by decide +kernel
    have := hnat_bound (n + 1) hn
    omega

/-- **Spec theorem for
`keystore2::legacy_blob::{keystore2::legacy_blob::LegacyBlobLoader}::make_user_path_name`**

conditional: `make_user_path_name` never fails. It returns the path of the loader with the
component `user_<user>` pushed, the user in decimal: its bytes are `userDirBytes` of the bytes of
the root. Hypotheses: the assumptions about the external functions that build and view paths
(`PathSpecs`, with the observations `pview` and `view` of the bytes of paths).
Intent: the doc comments of `make_legacy_keystore_entry_filename`, `make_blob_filename` and
`make_chr_filename` (legacy_blob.rs:918-919, 938-939, 948-949: the files of a user are in
`user_<android user id>`) and the test `test_move_keystore_entry` (legacy_blob/tests.rs:639-690),
which puts the files of user 0 in `user_0`. -/
@[step]
theorem make_user_path_name_spec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (hps : PathSpecs pview view)
    (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId) :
    make_user_path_name self user ⦃ (result : std.path.PathBuf) =>
      view result = userDirBytes (view self.path) user ⦄ := by
  obtain ⟨hclone, hpushS, -, -, -, hto, hpstr, hsderef, hts⟩ := hps
  have hl := i32_decimal_utf8_len_le_usize user
  have := Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hclone self.path)
  have := fun p s => Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hpushS p s)
  unfold make_user_path_name
  step*
  step with Keystore2Verify.StepAdapters.string_push_str_spec hpstr dir
    (Keystore2Verify.ExternalsMore.decimal user.val) s1 (by rw [s1_post, s_post])
  step*
  rw [result_post, path_post, dir1_post, dir_post]
  rfl

end keystore2.legacy_blob.LegacyBlobLoader
