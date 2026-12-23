/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore

/-!
# Definitions for the statements about `boot_level_keys`

The cache of boot level keys keeps its keys in a `VecDeque`, which the translation leaves opaque.
The statements below look at it through the `List` view of the shared assumptions in `Externals`.
-/

namespace Keystore2Verify.BootLevelKeys
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals

/-- The `List` view of a cache queue, front first (the shared observation of `VecDeque`). -/
abbrev View := ZVecQueue → List keystore2_crypto.zvec.ZVec

/-- The bytes `b` spell the ASCII text `text`. -/
def BytesAre (b : List Std.U8) (text : String) : Prop :=
  b.map (fun x => x.val) = text.toList.map Char.toNat

/-- The walked-context assumption `AnyWalkedCtxSpec` for the call `Result::context` that the cache
uses on the result of `get_hkdf_key` and of `expand_key`: an `Ok (Option ZVec)` of `anyhow::Error`
stays `Ok` for any `String` context, and an `Err e` with a stable returning cause walk (`walks e`)
keeps its root cause. The message type is `String`. -/
def ContextKeySpec (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot) : Prop :=
  ExternalsMore.AnyWalkedCtxSpec walks root (Option keystore2_crypto.zvec.ZVec)

/-- The shared assumption `ResultContextAssumption` for the call `Result::context` that `expand_key`
uses on the result of `hkdf_expand`: an `Ok` stays `Ok`, and an `Err x` of
`keystore2_crypto::error::Error` becomes an error whose root cause is `x`. The message type is
`String`. -/
def ContextCryptoSpec (root : anyhow.Error → ErrRoot) : Prop :=
  CryptoCtxSpec root (Option keystore2_crypto.zvec.ZVec)

open keystore2.boot_level_keys keystore2.boot_level_keys.BootLevelKeyCache
open keystore2.keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8 renaming
  deref → zvecDeref

/-- `HkdfAdvanceChain deref expand prev n extra` says `extra` has length `n` and each element is
derived from the previous key by `hkdf_expand HKDF_KEY_SIZE _ HKDF_ADVANCE`. -/
inductive HkdfAdvanceChain {Z : Type}
    (deref : Z → Result (Slice Std.U8))
    (expand : Std.Usize → Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result Z keystore2_crypto.error.Error)) :
    Z → Nat → List Z → Prop where
  | zero (prev : Z) : HkdfAdvanceChain deref expand prev 0 []
  | succ {prev next : Z} {sl : Slice Std.U8} {n : Nat} {rest : List Z} :
      deref prev = ok sl →
      expand HKDF_KEY_SIZE sl HKDF_ADVANCE = ok (.Ok next) →
      HkdfAdvanceChain deref expand next n rest →
      HkdfAdvanceChain deref expand prev (n + 1) (next :: rest)

/-- `HkdfAdvanceFail deref expand prev limit extra ce` says that after `extra.length < limit`
succeeding `HKDF_ADVANCE` steps from `prev`, the next `hkdf_expand` step returns `Err ce`. -/
def HkdfAdvanceFail {Z : Type}
    (deref : Z → Result (Slice Std.U8))
    (expand : Std.Usize → Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result Z keystore2_crypto.error.Error))
    (prev : Z) (limit : Nat) (extra : List Z) (ce : keystore2_crypto.error.Error) : Prop :=
  extra.length < limit ∧
  HkdfAdvanceChain deref expand prev extra.length extra ∧
  ∃ sl, deref ((prev :: extra).getLast (List.cons_ne_nil _ _)) = ok sl ∧
    expand HKDF_KEY_SIZE sl HKDF_ADVANCE = ok (.Err ce)

/-- Unproved assumption about keystore2 code: `BootLevelKeyCache::get_hkdf_key`
(boot_level_keys.rs:217-237), parameterised over cache accessors, queue view, error observation,
`ZVec` deref, and `hkdf_expand`. Inaccessible levels always return `Ok None` leaving the cache
unchanged (no loop iteration, no allocation, no overflow). Accessible returning runs preserve
`current`, grow the queue by deterministic `HKDF_ADVANCE` steps (`HkdfAdvanceChain`), return
`Ok (some k)` at index `boot_level - current`, never return `Ok none`, and on a failing advance
step return `Err e` with `walks e`, `root e = ErrRoot.crypto ce`, and earlier pushed keys
retained in the queue (`HkdfAdvanceFail`).
Intent: boot_level_keys.rs:215-237.
Domain: every cache and boot level (inaccessible always returns; accessible returning runs);
call sites: boot_level_keys.rs:253 (`advance_boot_level`), 278 (`expand_key`). -/
def GetHkdfKeyAssumption {C Q Z Err : Type}
    (current : C → BootLevel) (cache : C → Q) (view : Q → List Z)
    (walks : Err → Prop) (root : Err → ErrRoot)
    (deref : Z → Result (Slice Std.U8))
    (expand : Std.Usize → Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result Z keystore2_crypto.error.Error))
    (getKey : C → BootLevel → Result (core.result.Result (Option Z) Err × C)) : Prop :=
  (∀ s L, ¬ ((current s).val ≤ L.val ∧ view (cache s) ≠ []) → getKey s L = ok (.Ok none, s)) ∧
  (∀ s L r s1, getKey s L = ok (r, s1) →
    (current s).val ≤ L.val → ∀ last, (view (cache s)).getLast? = some last →
      let need := L.val + 1 - (current s).val - (view (cache s)).length
      current s1 = current s ∧
      match r with
      | .Ok (some k) =>
        ∃ extra, HkdfAdvanceChain deref expand last need extra ∧
          view (cache s1) = view (cache s) ++ extra ∧
          (view (cache s1))[L.val - (current s).val]? = some k
      | .Ok none => False
      | .Err e =>
        walks e ∧ ∃ extra ce, HkdfAdvanceFail deref expand last need extra ce ∧
          view (cache s1) = view (cache s) ++ extra ∧
          root e = ErrRoot.crypto ce)

/-- Unproved assumption about keystore2 code: `BootLevelKeyCache::get_hkdf_key` at the
extracted symbol.
Intent: boot_level_keys.rs:215-237.
Domain: every cache and boot level (inaccessible always returns; accessible returning runs);
call sites: boot_level_keys.rs:253, 278. -/
def GetHkdfKeyContract (view : View) (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot) : Prop :=
  GetHkdfKeyAssumption BootLevelKeyCache.current BootLevelKeyCache.cache view walks root
    zvecDeref keystore2_crypto.hkdf_expand get_hkdf_key

/-- The list of keys produced by `HkdfAdvanceChain` has length equal to the step count `n`. -/
theorem HkdfAdvanceChain_length {Z : Type} {deref expand} {prev : Z} {n : Nat} {extra : List Z}
    (h : HkdfAdvanceChain deref expand prev n extra) : extra.length = n := by
  induction h with
  | zero _ => rfl
  | succ _ _ _ ih => simp only [List.length_cons, ih]

/-- `HkdfAdvanceChain` is deterministic for a given starting key `prev` and step count `n`. -/
theorem HkdfAdvanceChain_det {Z : Type} {deref expand} {prev : Z} {n : Nat} {e1 e2 : List Z}
    (h1 : HkdfAdvanceChain deref expand prev n e1)
    (h2 : HkdfAdvanceChain deref expand prev n e2) : e1 = e2 := by
  induction h1 generalizing e2 with
  | zero _ => cases h2; rfl
  | succ hd1 he1 _ ih =>
    cases h2 with
    | succ hd2 he2 hrest2 =>
      rw [hd1] at hd2; have := Result.ok_injective hd2; subst this
      rw [he1] at he2; cases Result.ok_injective he2
      rw [ih hrest2]

private theorem HkdfAdvanceChain_step_at {Z : Type} {deref expand}
    {prev : Z} {n : Nat} {extra : List Z}
    (h : HkdfAdvanceChain deref expand prev n extra) :
    ∀ {m : Nat} {pref : List Z} {ce : keystore2_crypto.error.Error},
      m < n → HkdfAdvanceChain deref expand prev m pref →
      ∀ sl, deref ((prev :: pref).getLast (List.cons_ne_nil _ _)) = ok sl →
        expand HKDF_KEY_SIZE sl HKDF_ADVANCE = ok (.Err ce) → False := by
  induction h with
  | zero _ => intro m _ _ hm; omega
  | succ hd he _ ih =>
    intro m pref ce hm hp sl hsl herr
    cases hp with
    | zero _ =>
      simp only [List.getLast_singleton] at hsl
      rw [hd] at hsl; have := Result.ok_injective hsl; subst this
      rw [he] at herr; cases Result.ok_injective herr
    | succ hd' he' hrest' =>
      rw [hd] at hd'; have := Result.ok_injective hd'; subst this
      rw [he] at he'; cases Result.ok_injective he'
      simp only [List.getLast_cons (List.cons_ne_nil _ _)] at hsl
      exact ih (by omega) hrest' sl hsl herr

/-- A full `HkdfAdvanceChain` and an `HkdfAdvanceFail` at the same `(prev, n)` are mutually
exclusive. -/
theorem HkdfAdvanceChain_not_fail {Z : Type} {deref expand}
    {prev : Z} {n : Nat} {e1 e2 : List Z} {ce : keystore2_crypto.error.Error}
    (hc : HkdfAdvanceChain deref expand prev n e1)
    (hf : HkdfAdvanceFail deref expand prev n e2 ce) : False := by
  obtain ⟨hlt, hch, sl, hsl, herr⟩ := hf
  exact HkdfAdvanceChain_step_at hc hlt hch sl hsl herr

/-- `HkdfAdvanceFail` uniquely determines both the pushed prefix `extra` and the error `ce`. -/
theorem HkdfAdvanceFail_det {Z : Type} {deref expand}
    {prev : Z} {n : Nat} {e1 e2 : List Z} {ce1 ce2 : keystore2_crypto.error.Error}
    (h1 : HkdfAdvanceFail deref expand prev n e1 ce1)
    (h2 : HkdfAdvanceFail deref expand prev n e2 ce2) : e1 = e2 ∧ ce1 = ce2 := by
  obtain ⟨_, hc1, sl1, hsl1, he1⟩ := h1
  obtain ⟨_, hc2, sl2, hsl2, he2⟩ := h2
  rcases Nat.lt_trichotomy e1.length e2.length with hlt | heq | hgt
  · exact (HkdfAdvanceChain_step_at hc2 hlt hc1 sl1 hsl1 he1).elim
  · rw [heq] at hc1
    have he : e1 = e2 := HkdfAdvanceChain_det hc1 hc2
    subst he
    rw [hsl1] at hsl2; have := Result.ok_injective hsl2; subst this
    rw [he1] at he2; cases Result.ok_injective he2
    exact ⟨rfl, rfl⟩
  · exact (HkdfAdvanceChain_step_at hc1 hgt hc2 sl2 hsl2 he2).elim

end Keystore2Verify.BootLevelKeys
