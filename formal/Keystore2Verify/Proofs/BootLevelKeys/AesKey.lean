/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.BootLevelKeys
import Keystore2Verify.Proofs.BootLevelKeys.ExpandKey
import Keystore2Verify.Proofs.Lemmas.BootLevelKeysBind
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `BootLevelKeyCache::aes_key`

Specifications for deriving an AES key at a target boot level.

Source: "keystore2/src/boot_level_keys.rs"
-/

namespace Keystore2Verify.BootLevelKeys
open Aeneas Aeneas.Std Result keystore2 keystore2.boot_level_keys Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open keystore2.boot_level_keys.BootLevel.Insts
open CoreCloneClone renaming clone → bootLevelClone
open CoreCmpPartialEqBootLevel renaming eq → bootLevelEq
open CoreCmpOrd renaming cmp → bootLevelCmp
open CoreCmpPartialOrdBootLevel renaming partial_cmp → bootLevelPartialCmp
open keystore2.keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8 renaming
  deref → zvecDeref
open core.result.Result.Insts.CoreOpsTry renaming branch → resultBranch

/-- conditional: if `expand_key` (called with the length `AES_256_KEY_LENGTH` and the info string
`HKDF_AES`) returned the cache `s1`, then `aes_key` returns the cache `s1`: `aes_key` itself
changes nothing. Hypotheses: the call outcome `expand_key s L AES_256_KEY_LENGTH HKDF_AES =
ok (r0, s1)` (`hexp`), where `r0` and `s1` are otherwise arbitrary; and that `aes_key` returned
`ok (r, s')` (`h`). -/
theorem BootLevelKeyCache_aes_key_state
    (s s1 s' : BootLevelKeyCache) (L : BootLevel)
    (r0 r : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error)
    (hexp : BootLevelKeyCache.expand_key s L keystore2_crypto.AES_256_KEY_LENGTH
      BootLevelKeyCache.HKDF_AES = ok (r0, s1))
    (h : BootLevelKeyCache.aes_key s L = ok (r, s')) : s' = s1 := by
  unfold BootLevelKeyCache.aes_key at h
  simp only [hexp, core.hint.must_use, bind_ok, uncurry_apply_pair, bind_eq_ok_iff, ok.injEq,
    Prod.mk.injEq, ↓existsAndEq, true_and] at h
  obtain ⟨a, -, str, -, -, h⟩ := h
  exact h.symm

/-- conditional: if `expand_key` (called with `AES_256_KEY_LENGTH` and `HKDF_AES`) returned
`Err e` with the cache `s1`, then `aes_key` returns an `Err` with the same root cause and the
cache `s1`. Hypotheses: the outcome of `expand_key` (`hexp`); `ContextKeySpec`; the assumptions
`format` and `from_str_nonconst`. -/
theorem BootLevelKeyCache_aes_key_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hctx : ContextKeySpec walks root) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (s s1 : BootLevelKeyCache) (L : BootLevel) (e : anyhow.Error) (hwe : walks e)
    (hexp : BootLevelKeyCache.expand_key s L keystore2_crypto.AES_256_KEY_LENGTH
      BootLevelKeyCache.HKDF_AES = ok (RErr e, s1)) :
    ∃ e', BootLevelKeyCache.aes_key s L = ok (RErr e', s1) ∧
      root e' = root e := by
  obtain ⟨a, ha⟩ := hargs (toStr "keystore2/src/boot_level_keys.rs:288: expand_key failed")
  obtain ⟨str, hs⟩ := hfmt a
  obtain ⟨e', he', hr⟩ := hctx.2 e str hwe
  refine ⟨e', ?_, hr⟩
  unfold BootLevelKeyCache.aes_key
  simp [hexp, ha, hs, he', core.hint.must_use]

/-- conditional: if `expand_key` (called with `AES_256_KEY_LENGTH` and `HKDF_AES`) returned
`Ok v` with the cache `s1`, then `aes_key` returns the same `Ok v` and the cache `s1`. This
covers `Ok None` (level not accessible) and `Ok (some key)`. Hypotheses: the outcome of
`expand_key` (`hexp`); `ContextKeySpec`; the assumptions `format` and `from_str_nonconst`. -/
theorem BootLevelKeyCache_aes_key_ok (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hctx : ContextKeySpec walks root) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (s s1 : BootLevelKeyCache) (L : BootLevel) (v : Option keystore2_crypto.zvec.ZVec)
    (hexp : BootLevelKeyCache.expand_key s L keystore2_crypto.AES_256_KEY_LENGTH
      BootLevelKeyCache.HKDF_AES = ok (ROk v, s1)) :
    BootLevelKeyCache.aes_key s L = ok (ROk v, s1) := by
  obtain ⟨a, ha⟩ := hargs (toStr "keystore2/src/boot_level_keys.rs:288: expand_key failed")
  obtain ⟨str, hs⟩ := hfmt a
  unfold BootLevelKeyCache.aes_key
  simp [hexp, ha, hs, hctx.1 (Or.inl rfl) v str, core.hint.must_use]

/-- conditional: if `aes_key` returns `Ok (some z)`, then `z` has exactly 32 bytes.
Hypotheses: the shared assumption for the length of `hkdf_expand` (`KeystoreCryptoHkdfExpandSpec`);
`ContextKeySpec` and `ContextCryptoSpec`. -/
theorem BootLevelKeyCache_aes_key_len (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hhkdf : KeystoreCryptoHkdfExpandSpec) (hctx : ContextKeySpec walks root)
    (herr : ExternalsMore.AnyCtxPreservesErrSpec (Option keystore2_crypto.zvec.ZVec))
    (hcc : ContextCryptoSpec root)
    (s s' : BootLevelKeyCache) (L : BootLevel) (z : keystore2_crypto.zvec.ZVec)
    (h : BootLevelKeyCache.aes_key s L = ok (ROk (some z), s')) :
    ∃ sl, zvecDeref z = ok sl ∧ sl.length = 32 := by
  unfold BootLevelKeyCache.aes_key at h
  simp only [core.hint.must_use, bind_ok, bind_eq_ok_iff, Prod.exists, uncurry_apply_pair,
    ok.injEq, Prod.mk.injEq, ↓existsAndEq, true_and, and_true, exists_and_left] at h
  obtain ⟨r, hexp, a, -, str, -, h⟩ := h
  rcases r with v | e
  · rw [hctx.1 (Or.inl rfl)] at h
    simp only [ok.injEq, core.result.Result.Ok.injEq] at h
    subst h
    obtain ⟨sl, hsl, hl⟩ := BootLevelKeyCache_expand_key_len root hhkdf hcc s s' L _ _ z hexp
    exact ⟨sl, hsl, by simpa [keystore2_crypto.AES_256_KEY_LENGTH] using hl⟩
  · exact absurd h (herr e str (some z))

/-- conditional: if `expand_key` (called with `AES_256_KEY_LENGTH` and `HKDF_AES`) fails
(returns `fail x`), then `aes_key` fails with the same `x`. Hypothesis: the outcome of
`expand_key` (`hexp`). No shared assumption is needed. -/
theorem BootLevelKeyCache_aes_key_fail_expand_key
    (s : BootLevelKeyCache) (L : BootLevel) (x : Error)
    (hexp : BootLevelKeyCache.expand_key s L keystore2_crypto.AES_256_KEY_LENGTH
      BootLevelKeyCache.HKDF_AES = fail x) :
    BootLevelKeyCache.aes_key s L = fail x := by
  unfold BootLevelKeyCache.aes_key
  simp [hexp]

/-- conditional: if `get_hkdf_key` fails (returns `fail x`), then `aes_key` fails with the same
`x`. Hypothesis: the outcome of `get_hkdf_key` (`hget`). No shared assumption is needed. -/
theorem BootLevelKeyCache_aes_key_fail_get_hkdf_key
    (s : BootLevelKeyCache) (L : BootLevel) (x : Error)
    (hget : BootLevelKeyCache.get_hkdf_key s L = fail x) :
    BootLevelKeyCache.aes_key s L = fail x := by
  exact BootLevelKeyCache_aes_key_fail_expand_key s L x
    (BootLevelKeyCache_expand_key_fail_get_hkdf_key s L _ _ x hget)


end Keystore2Verify.BootLevelKeys

namespace keystore2.boot_level_keys.BootLevelKeyCache
open Aeneas Aeneas.Std Result keystore2 keystore2.boot_level_keys
open Keystore2Verify.Externals Keystore2Verify.BootLevelKeys Keystore2Verify.SpecStyle
open Keystore2Verify.StepAdapters
open keystore2.keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8 renaming
  deref → zvecDeref

/-- **Spec theorem for `keystore2::boot_level_keys::BootLevelKeyCache::aes_key`**

Derives the 32-byte AES-256-GCM key for `boot_level` by delegating to `expand_key` with
`AES_256_KEY_LENGTH` and `HKDF_AES` (`h_exp`), leaving the cache equal to `self1`. On `Ok none`,
returns `Ok none`; on `Ok (some z)`, returns `Ok (some z)` where `z` has length 32 bytes under
`KeystoreCryptoHkdfExpandSpec` (`h_hkdf`) and `ContextCryptoSpec` (`h_cc`); on `Err e`, wraps `e`
preserving `root e` via `ContextKeySpec` (`h_ctx`).
Intent: boot_level_keys.rs:286-289. -/
@[step]
theorem aes_key_spec (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_ctx : ContextKeySpec walks root)
    (h_cc : ContextCryptoSpec root)
    (h_hkdf : KeystoreCryptoHkdfExpandSpec)
    (h_fmt : AllocFmtFormatSpec)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (self self1 : BootLevelKeyCache)
    (boot_level : BootLevel)
    (r0 : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error)
    (h_exp : expand_key self boot_level keystore2_crypto.AES_256_KEY_LENGTH HKDF_AES =
      ok (r0, self1))
    (h_err : ∀ e, r0 = .Err e → walks e) :
    aes_key self boot_level
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error ×
          BootLevelKeyCache) =>
      result.2 = self1 ∧
      match r0 with
      | .Ok none => result.1 = .Ok none
      | .Ok (some z) =>
        result.1 = .Ok (some z) ∧
        ∃ sl, zvecDeref z = ok sl ∧ sl.length = 32
      | .Err e =>
        ∃ e', result.1 = .Err e' ∧ root e' = root e ⦄ := by
  unfold aes_key
  step with of_eq_ok h_exp as ⟨r, s1, hr, hs1⟩
  subst hr
  subst hs1
  step*
  cases r with
  | Ok o =>
    have hctx_ok := h_ctx.1 (Or.inl rfl) o s1
    step with of_eq_ok hctx_ok as ⟨r1, hr1⟩
    subst hr1
    cases o with
    | none => step*
    | some z =>
      step*
      obtain ⟨sl, hsl, hlen⟩ := BootLevelKeyCache_expand_key_len root h_hkdf h_cc self _
        boot_level keystore2_crypto.AES_256_KEY_LENGTH HKDF_AES z h_exp
      refine ⟨sl, hsl, ?_⟩
      rw [keystore2_crypto.AES_256_KEY_LENGTH] at hlen
      exact hlen
  | Err e =>
    obtain ⟨e', he', hroot⟩ := h_ctx.2 e s1 (h_err e rfl)
    step with of_eq_ok he' as ⟨r1, hr1⟩
    subst hr1
    step*

end keystore2.boot_level_keys.BootLevelKeyCache
