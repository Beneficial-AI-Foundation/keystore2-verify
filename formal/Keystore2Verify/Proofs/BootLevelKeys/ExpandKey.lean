/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.BootLevelKeys
import Keystore2Verify.Proofs.Lemmas.BootLevelKeysBind
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `BootLevelKeyCache::expand_key`

Specifications for expanding a cached boot-level key with HKDF.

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
open BootLevelKeyCache.expand_key.closure.Insts
open Aeneas.Std.core.option.Option renaming map → optionMap
open keystore2.core.option.OptionResult renaming transpose → optionTranspose
open core.result.Result.Insts.CoreOpsTry renaming branch → resultBranch
open core.result.Result.Insts.CoreOpsTry_traitFromResidualResult renaming
  from_residual → resultFromResidual

/-- conditional: if `get_hkdf_key` returned the cache `s1`, then `expand_key` returns the cache
`s1`, whatever its result: `expand_key` itself changes nothing. Hypotheses: the call outcome
`get_hkdf_key s L = ok (r0, s1)` (`hget`), where `r0` and `s1` are otherwise arbitrary; and that
`expand_key` returned `ok (r, s')` (`h`). -/
theorem BootLevelKeyCache_expand_key_state
    (s s1 s' : BootLevelKeyCache) (L : BootLevel) (n : Std.Usize) (info : Slice Std.U8)
    (r0 : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error)
    (r : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error)
    (hget : BootLevelKeyCache.get_hkdf_key s L = ok (r0, s1))
    (h : BootLevelKeyCache.expand_key s L n info = ok (r, s')) : s' = s1 := by
  unfold BootLevelKeyCache.expand_key at h
  simp only [hget, core.hint.must_use, resultBranch, bind_ok, uncurry_apply_pair,
    bind_eq_ok_iff] at h
  obtain ⟨a, -, str, -, r1, -, h⟩ := h
  rcases r1 with v | e
  · simp only [ok.injEq, exists_eq_left', bind_eq_ok_iff, Prod.mk.injEq, ↓existsAndEq,
      true_and] at h
    grind
  · simp only [ok.injEq, resultFromResidual, core.convert.FromSame.from, bind_tc_ok,
      exists_eq_left', bind_ok, Prod.mk.injEq] at h
    exact h.2.symm

/-- conditional: if `get_hkdf_key` returned `Err e` with the cache `s1`, then `expand_key`
returns an `Err` with the same root cause and the cache `s1`. In the Rust source this path
returns before `hkdf_expand` is called; the statement does not say that. Hypotheses: the
outcome of `get_hkdf_key` (`hget`); the shared assumption `ResultContextAssumption` for
`Result::context` (`ContextKeySpec`); the assumptions `format` and `from_str_nonconst`. -/
theorem BootLevelKeyCache_expand_key_err_lookup (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hctx : ContextKeySpec walks root) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (s s1 : BootLevelKeyCache) (L : BootLevel) (n : Std.Usize) (info : Slice Std.U8)
    (e : anyhow.Error) (hwe : walks e)
    (hget : BootLevelKeyCache.get_hkdf_key s L = ok (RErr e, s1)) :
    ∃ e', BootLevelKeyCache.expand_key s L n info = ok (RErr e', s1) ∧
      root e' = root e := by
  obtain ⟨a, ha⟩ := hargs (toStr "keystore2/src/boot_level_keys.rs:279: Looking up HKDF key")
  obtain ⟨str, hs⟩ := hfmt a
  obtain ⟨e', he', hr⟩ := hctx.2 e str hwe
  refine ⟨e', ?_, hr⟩
  unfold BootLevelKeyCache.expand_key
  simp [hget, ha, hs, he', core.hint.must_use, resultBranch, resultFromResidual]

/-- conditional: if `get_hkdf_key` returned `Ok None` with cache `s1`, then `expand_key` returns
`Ok None` and cache `s1`. In the Rust source the lookup returns `Ok(None)` when the level is not
accessible, and the `Option::map` of this path has no key to pass to `hkdf_expand`; the statement
does not say either. Hypotheses: the outcome of `get_hkdf_key` (`hget`); `ContextKeySpec` and
`ContextCryptoSpec` (an `Ok` stays `Ok`); the assumptions `format` and `from_str_nonconst`. -/
theorem BootLevelKeyCache_expand_key_none (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hctx : ContextKeySpec walks root) (hcc : ContextCryptoSpec root) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (s s1 : BootLevelKeyCache) (L : BootLevel) (n : Std.Usize) (info : Slice Std.U8)
    (hget : BootLevelKeyCache.get_hkdf_key s L = ok (ROk none, s1)) :
    BootLevelKeyCache.expand_key s L n info = ok (ROk none, s1) := by
  obtain ⟨a, ha⟩ := hargs (toStr "keystore2/src/boot_level_keys.rs:279: Looking up HKDF key")
  obtain ⟨str, hs⟩ := hfmt a
  obtain ⟨a1, ha1⟩ := hargs (toStr "keystore2/src/boot_level_keys.rs:282: Calling hkdf_expand")
  obtain ⟨str1, hs1⟩ := hfmt a1
  unfold BootLevelKeyCache.expand_key
  simp [hget, ha, hs, ha1, hs1, hctx.1 (Or.inl rfl) _ str, core.hint.must_use, resultBranch,
    resultFromResidual, optionMap,
    CoreOpsFunctionFnOnceTupleShared0ZVecResultZVecError.call_once,
    optionTranspose, hcc.1 _ str1]

/-- conditional: if `get_hkdf_key` returned `Ok (some k)` with the cache `s1`, and
`hkdf_expand n k info` returned `Ok z`, then `expand_key` returns `Ok (some z)` and the cache
`s1`. Hypotheses: the outcome of `get_hkdf_key` (`hget`); the view of `k` as a slice `sl`
(`hderef`) and the outcome of `hkdf_expand` on it (`hexp`); `ContextKeySpec` and
`ContextCryptoSpec`; the assumptions `format` and `from_str_nonconst`. -/
theorem BootLevelKeyCache_expand_key_some (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hctx : ContextKeySpec walks root) (hcc : ContextCryptoSpec root) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (s s1 : BootLevelKeyCache) (L : BootLevel) (n : Std.Usize) (info sl : Slice Std.U8)
    (k z : keystore2_crypto.zvec.ZVec)
    (hget : BootLevelKeyCache.get_hkdf_key s L = ok (ROk (some k), s1))
    (hderef : zvecDeref k = ok sl)
    (hexp : keystore2_crypto.hkdf_expand n sl info = ok (ROk z)) :
    BootLevelKeyCache.expand_key s L n info = ok (ROk (some z), s1) := by
  obtain ⟨a, ha⟩ := hargs (toStr "keystore2/src/boot_level_keys.rs:279: Looking up HKDF key")
  obtain ⟨str, hs⟩ := hfmt a
  obtain ⟨a1, ha1⟩ := hargs (toStr "keystore2/src/boot_level_keys.rs:282: Calling hkdf_expand")
  obtain ⟨str1, hs1⟩ := hfmt a1
  unfold BootLevelKeyCache.expand_key
  simp [hget, ha, hs, ha1, hs1, hctx.1 (Or.inl rfl) _ str, core.hint.must_use, resultBranch,
    resultFromResidual, optionMap,
    CoreOpsFunctionFnOnceTupleShared0ZVecResultZVecError.call_once,
    optionTranspose, hderef, hexp, hcc.1 _ str1]

/-- conditional: if `get_hkdf_key` returned `Ok (some k)` with the cache `s1`, and
`hkdf_expand n k info` returned `Err ce`, then `expand_key` returns an `Err` whose root cause is
the crypto error `ce`, and the cache `s1`. Hypotheses: as in `expand_key_some`, with the outcome
`Err ce` of `hkdf_expand`. -/
theorem BootLevelKeyCache_expand_key_err_expand (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hctx : ContextKeySpec walks root) (hcc : ContextCryptoSpec root) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (s s1 : BootLevelKeyCache) (L : BootLevel) (n : Std.Usize) (info sl : Slice Std.U8)
    (k : keystore2_crypto.zvec.ZVec) (ce : keystore2_crypto.error.Error)
    (hget : BootLevelKeyCache.get_hkdf_key s L = ok (ROk (some k), s1))
    (hderef : zvecDeref k = ok sl)
    (hexp : keystore2_crypto.hkdf_expand n sl info = ok (RErr ce)) :
    ∃ e, BootLevelKeyCache.expand_key s L n info = ok (RErr e, s1) ∧
      root e = ErrRoot.crypto ce := by
  obtain ⟨a, ha⟩ := hargs (toStr "keystore2/src/boot_level_keys.rs:279: Looking up HKDF key")
  obtain ⟨str, hs⟩ := hfmt a
  obtain ⟨a1, ha1⟩ := hargs (toStr "keystore2/src/boot_level_keys.rs:282: Calling hkdf_expand")
  obtain ⟨str1, hs1⟩ := hfmt a1
  obtain ⟨e, he, hr⟩ := hcc.2 ce str1
  refine ⟨e, ?_, hr⟩
  unfold BootLevelKeyCache.expand_key
  simp [hget, ha, hs, ha1, hs1, hctx.1 (Or.inl rfl) _ str, core.hint.must_use, resultBranch,
    resultFromResidual, optionMap,
    CoreOpsFunctionFnOnceTupleShared0ZVecResultZVecError.call_once,
    optionTranspose, hderef, hexp, he]

/-- conditional: if `expand_key` returns `Ok (some z)`, then `z` has exactly `n` bytes.
Hypotheses: the shared assumption for the length of `hkdf_expand` (`KeystoreCryptoHkdfExpandSpec`);
`ContextCryptoSpec` for the final call to `context`. -/
theorem BootLevelKeyCache_expand_key_len (root : anyhow.Error → ErrRoot)
    (hhkdf : KeystoreCryptoHkdfExpandSpec) (hcc : ContextCryptoSpec root)
    (s s' : BootLevelKeyCache) (L : BootLevel) (n : Std.Usize) (info : Slice Std.U8)
    (z : keystore2_crypto.zvec.ZVec)
    (h : BootLevelKeyCache.expand_key s L n info = ok (ROk (some z), s')) :
    ∃ sl, zvecDeref z = ok sl ∧ sl.length = n.val := by
  unfold BootLevelKeyCache.expand_key at h
  simp only [core.hint.must_use, resultBranch, bind_ok, bind_eq_ok_iff, Prod.exists,
    uncurry_apply_pair] at h
  obtain ⟨r, s1, -, a, -, str, -, r1, -, h⟩ := h
  rcases r1 with v | e
  · cases v with
    | none =>
      simp only [ok.injEq, optionMap, optionTranspose, exists_eq_left', bind_ok, bind_eq_ok_iff,
        Prod.mk.injEq, ↓existsAndEq, true_and] at h
      obtain ⟨a1, -, str1, -, r3, hr3, h⟩ := h
      rw [hcc.1] at r3
      simp at r3
    | some k =>
      simp only [ok.injEq, optionMap,
        CoreOpsFunctionFnOnceTupleShared0ZVecResultZVecError.call_once, uncurry_apply_pair,
        optionTranspose, exists_eq_left', bind_eq_ok_iff, Prod.mk.injEq, ↓existsAndEq,
        true_and] at h
      obtain ⟨o, ho, m, hm, a1, -, str1, -, hc, -⟩ := h
      obtain ⟨mp, hmp, hmo⟩ := bind_eq_ok_iff.1 ho
      obtain ⟨sl, hsl, hx⟩ := bind_eq_ok_iff.1 hmp
      obtain rfl : o = some mp := by simpa using hmo.symm
      rcases mp with w | e
      · simp only [ok.injEq] at hm
        subst hm
        rw [hcc.1] at hc
        simp only [ok.injEq, core.result.Result.Ok.injEq, Option.some.injEq] at hc
        subst hc
        exact hhkdf n sl info w hx
      · simp only [ok.injEq] at hm
        subst hm
        obtain ⟨e', he', -⟩ := hcc.2 e str1
        rw [he'] at hc
        simp at hc
  · simp [resultFromResidual] at h

/-- conditional: if `get_hkdf_key` fails (returns `fail x`), then `expand_key` fails with the same
`x`. Hypothesis: the outcome of `get_hkdf_key` (`hget`). No shared assumption is needed. -/
theorem BootLevelKeyCache_expand_key_fail_get_hkdf_key
    (s : BootLevelKeyCache) (L : BootLevel) (n : Std.Usize) (info : Slice Std.U8) (x : Error)
    (hget : BootLevelKeyCache.get_hkdf_key s L = fail x) :
    BootLevelKeyCache.expand_key s L n info = fail x := by
  unfold BootLevelKeyCache.expand_key
  simp [hget]


end Keystore2Verify.BootLevelKeys

namespace keystore2.boot_level_keys.BootLevelKeyCache
open Aeneas Aeneas.Std Result keystore2 keystore2.boot_level_keys
open Keystore2Verify.Externals Keystore2Verify.BootLevelKeys Keystore2Verify.SpecStyle
open Keystore2Verify.StepAdapters
open keystore2.keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8 renaming
  deref → zvecDeref

private theorem getLast?_of_ne_nil {α : Type} {l : List α} (hne : l ≠ []) :
    ∃ x, l.getLast? = some x := by
  cases h : l.getLast? with
  | some x => exact ⟨x, rfl⟩
  | none =>
    simp only [List.getLast?_eq_none_iff] at h
    exact (hne h).elim

/-- **Spec theorem for `keystore2::boot_level_keys::BootLevelKeyCache::expand_key`, without
`GetHkdfKeyContract`**

Expands the cached HKDF key for `boot_level` to `out_len` bytes with context `info`, leaving the
cache state equal to the state `self1` returned by untranslated `BootLevelKeyCache::get_hkdf_key`
(`h_get`). If lookup returns `Err e`, wraps `e` preserving `root e` via `ContextKeySpec` (`h_ctx`).
If lookup returns `Ok none`, returns `Ok none`. If lookup returns `Ok (some k)`, dereferences `k`
and calls external `keystore2_crypto::hkdf_expand` (`h_exp`): on `Ok z`, returns `Ok (some z)` of
exact length `out_len.val` under `KeystoreCryptoHkdfExpandSpec` (`h_hkdf`); on `Err ce`, returns an
error with `ErrRoot.crypto ce` via `ContextCryptoSpec` (`h_cc`).
Intent: boot_level_keys.rs:272-283. -/
theorem expand_key_spec_raw (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_ctx : ContextKeySpec walks root)
    (h_cc : ContextCryptoSpec root)
    (h_hkdf : KeystoreCryptoHkdfExpandSpec)
    (h_fmt : AllocFmtFormatSpec)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (self self1 : BootLevelKeyCache)
    (boot_level : BootLevel) (out_len : Std.Usize) (info : Slice Std.U8)
    (r0 : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error)
    (h_get : get_hkdf_key self boot_level = ok (r0, self1))
    (h_err : ∀ e, r0 = .Err e → walks e)
    (h_exp : ∀ k, r0 = .Ok (some k) →
      ∃ sl r_exp, zvecDeref k = ok sl ∧ keystore2_crypto.hkdf_expand out_len sl info = ok r_exp) :
    expand_key self boot_level out_len info
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error ×
          BootLevelKeyCache) =>
      result.2 = self1 ∧
      match r0 with
      | .Err e => ∃ e', result.1 = .Err e' ∧ root e' = root e
      | .Ok none => result.1 = .Ok none
      | .Ok (some k) =>
        ∃ sl, zvecDeref k = ok sl ∧
          match result.1 with
          | .Ok (some z) =>
            keystore2_crypto.hkdf_expand out_len sl info = ok (.Ok z) ∧
            ∃ s, zvecDeref z = ok s ∧ s.length = out_len.val
          | .Ok none => False
          | .Err e' =>
            ∃ ce, keystore2_crypto.hkdf_expand out_len sl info = ok (.Err ce) ∧
              root e' = ErrRoot.crypto ce ⦄ := by
  unfold expand_key
  step with of_eq_ok h_get as ⟨r, s1, hr, hs1⟩
  subst hr
  subst hs1
  step*
  cases r with
  | Err e =>
    obtain ⟨e', he', hroot⟩ := h_ctx.2 e s1 (h_err e rfl)
    step with of_eq_ok he' as ⟨r1, hr1⟩
    subst hr1
    have hbr : core.result.Result.Insts.CoreOpsTry.branch (.Err e' :
        core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) =
        ok (.Break (.Err e')) := rfl
    step with of_eq_ok hbr as ⟨cf, hcf⟩
    subst hcf
    have hfr : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
        (Option keystore2_crypto.zvec.ZVec) (core.convert.FromSame anyhow.Error) (.Err e') =
        ok (.Err e') := by
      simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_tc_ok]
    step with of_eq_ok hfr as ⟨r2, hr2⟩
    subst hr2
    step*
  | Ok o =>
    have hctx_ok := h_ctx.1 (Or.inl rfl) o s1
    step with of_eq_ok hctx_ok as ⟨r1, hr1⟩
    subst hr1
    have hbr : core.result.Result.Insts.CoreOpsTry.branch (.Ok o :
        core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) =
        ok (.Continue o) := rfl
    step with of_eq_ok hbr as ⟨cf, hcf⟩
    subst hcf
    cases o with
    | none =>
      have hmap : core.option.Option.map
          expand_key.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ZVecResultZVecError
          none (out_len, info) = ok none := rfl
      step with of_eq_ok hmap as ⟨om, hom⟩
      subst hom
      have htr : core.option.OptionResult.transpose (none :
          Option (core.result.Result keystore2_crypto.zvec.ZVec keystore2_crypto.error.Error)) =
          ok (.Ok none) := rfl
      step with of_eq_ok htr as ⟨r2, hr2⟩
      subst hr2
      step*
      have hcc_ok := h_cc.1 none s3
      step with of_eq_ok hcc_ok as ⟨r3, hr3⟩
      subst hr3
      step*
    | some k =>
      obtain ⟨sl, r_exp, hsl, hrexp⟩ := h_exp k rfl
      have hmap : core.option.Option.map
          expand_key.closure.Insts.CoreOpsFunctionFnOnceTupleShared0ZVecResultZVecError
          (some k) (out_len, info) = ok (some r_exp) := by
        change (do
          let mapped ← (do let s1 ← zvecDeref k; keystore2_crypto.hkdf_expand out_len s1 info)
          ok (some mapped)) = ok (some r_exp)
        rw [hsl, bind_ok, hrexp, bind_ok]
      step with of_eq_ok hmap as ⟨om, hom⟩
      subst hom
      cases r_exp with
      | Ok z =>
        have htr : core.option.OptionResult.transpose (some (.Ok z) :
            Option (core.result.Result keystore2_crypto.zvec.ZVec keystore2_crypto.error.Error)) =
            ok (.Ok (some z)) := rfl
        step with of_eq_ok htr as ⟨r2, hr2⟩
        subst hr2
        step*
        have hcc_ok := h_cc.1 (some z) s3
        step with of_eq_ok hcc_ok as ⟨r3, hr3⟩
        subst hr3
        step*
        exact ⟨sl, hsl, hrexp, h_hkdf out_len sl info z hrexp⟩
      | Err ce =>
        have htr : core.option.OptionResult.transpose (some (.Err ce) :
            Option (core.result.Result keystore2_crypto.zvec.ZVec keystore2_crypto.error.Error)) =
            ok (.Err ce) := rfl
        step with of_eq_ok htr as ⟨r2, hr2⟩
        subst hr2
        step*
        obtain ⟨e', he', hroot⟩ := h_cc.2 ce s3
        step with of_eq_ok he' as ⟨r3, hr3⟩
        subst hr3
        step*

/-- **Spec theorem for `keystore2::boot_level_keys::BootLevelKeyCache::expand_key`**

Expands the cached HKDF key for `boot_level` to `out_len` bytes with context `info` under
`GetHkdfKeyContract`. When `boot_level` is inaccessible (`boot_level < self.current` or empty
cache), returns `(Ok none, self)`. When accessible, grows the cache by deterministic
`HKDF_ADVANCE` steps (`HkdfAdvanceChain`) and returns `Ok (some z)` of exact length `out_len`
pinned to `hkdf_expand`, or `Err e'` with `root e' = ErrRoot.crypto ce` tracing either a failing
advance step (`HkdfAdvanceFail`, retaining earlier pushed keys) or a failing final `hkdf_expand`.
Intent: boot_level_keys.rs:272-283. -/
@[step]
theorem expand_key_spec (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_get_c : GetHkdfKeyContract view walks root)
    (h_ctx : ContextKeySpec walks root)
    (h_cc : ContextCryptoSpec root)
    (h_hkdf : KeystoreCryptoHkdfExpandSpec)
    (h_fmt : AllocFmtFormatSpec)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (self : BootLevelKeyCache)
    (boot_level : BootLevel) (out_len : Std.Usize) (info : Slice Std.U8)
    (h_get : self.current.val ≤ boot_level.val → view self.cache ≠ [] →
      ∃ r0 self1, get_hkdf_key self boot_level = ok (r0, self1))
    (h_exp : ∀ k self1, get_hkdf_key self boot_level = ok (.Ok (some k), self1) →
      ∃ sl r_exp, zvecDeref k = ok sl ∧ keystore2_crypto.hkdf_expand out_len sl info = ok r_exp) :
    expand_key self boot_level out_len info
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error ×
          BootLevelKeyCache) =>
      (¬ (self.current.val ≤ boot_level.val ∧ view self.cache ≠ []) →
        result = (.Ok none, self)) ∧
      (self.current.val ≤ boot_level.val ∧ view self.cache ≠ [] →
        (∃ r0, get_hkdf_key self boot_level = ok (r0, result.2)) ∧
        result.2.current = self.current ∧
        match result.1 with
        | .Ok none => False
        | .Ok (some z) =>
          ∃ last extra k sl, (view self.cache).getLast? = some last ∧
            HkdfAdvanceChain zvecDeref keystore2_crypto.hkdf_expand last
              (boot_level.val + 1 - self.current.val - (view self.cache).length) extra ∧
            view result.2.cache = view self.cache ++ extra ∧
            (view result.2.cache)[boot_level.val - self.current.val]? = some k ∧
            zvecDeref k = ok sl ∧
            keystore2_crypto.hkdf_expand out_len sl info = ok (.Ok z) ∧
            ∃ s, zvecDeref z = ok s ∧ s.length = out_len.val
        | .Err e' =>
          (∃ last extra ce, (view self.cache).getLast? = some last ∧
            HkdfAdvanceFail zvecDeref keystore2_crypto.hkdf_expand last
              (boot_level.val + 1 - self.current.val - (view self.cache).length) extra ce ∧
            view result.2.cache = view self.cache ++ extra ∧
            root e' = ErrRoot.crypto ce) ∨
          (∃ last extra k sl ce, (view self.cache).getLast? = some last ∧
            HkdfAdvanceChain zvecDeref keystore2_crypto.hkdf_expand last
              (boot_level.val + 1 - self.current.val - (view self.cache).length) extra ∧
            view result.2.cache = view self.cache ++ extra ∧
            (view result.2.cache)[boot_level.val - self.current.val]? = some k ∧
            zvecDeref k = ok sl ∧
            keystore2_crypto.hkdf_expand out_len sl info = ok (.Err ce) ∧
            root e' = ErrRoot.crypto ce)) ⦄ := by
  by_cases hacc : self.current.val ≤ boot_level.val ∧ view self.cache ≠ []
  · obtain ⟨hle, hne⟩ := hacc
    obtain ⟨last, hlast⟩ := getLast?_of_ne_nil hne
    obtain ⟨r0, self1, hget⟩ := h_get hle hne
    obtain ⟨hcur, hbody⟩ := h_get_c.2 self boot_level r0 self1 hget hle last hlast
    cases r0 with
    | Err e =>
      obtain ⟨hwe, extra, ce, hfail, hview, hroot⟩ := hbody
      refine WP.spec_mono (expand_key_spec_raw walks root h_ctx h_cc h_hkdf h_fmt h_args
        self self1 boot_level out_len info (.Err e) hget
        (fun e' he' => by cases he'; exact hwe)
        (fun _ h => by cases h)) ?_
      rintro ⟨r1, s1⟩ ⟨hs1, e', hr1, hrroot⟩
      subst hs1; subst hr1
      refine ⟨fun h => (h ⟨hle, hne⟩).elim, fun _ => ⟨⟨.Err e, hget⟩, hcur, ?_⟩⟩
      exact Or.inl ⟨last, extra, ce, hlast, hfail, hview, hrroot.trans hroot⟩
    | Ok opt =>
      cases opt with
      | none => exact hbody.elim
      | some k =>
        obtain ⟨extra, hchain, hview, hk⟩ := hbody
        refine WP.spec_mono (expand_key_spec_raw walks root h_ctx h_cc h_hkdf h_fmt h_args
          self self1 boot_level out_len info (.Ok (some k)) hget
          (fun _ h => by cases h)
          (fun k' hk' => by cases hk'; exact h_exp k self1 hget)) ?_
        rintro ⟨r1, s1⟩ ⟨hs1, sl, hsl, hr1⟩
        subst hs1
        refine ⟨fun h => (h ⟨hle, hne⟩).elim, fun _ => ⟨⟨.Ok (some k), hget⟩, hcur, ?_⟩⟩
        cases r1 with
        | Ok o1 =>
          cases o1 with
          | none => exact hr1
          | some z =>
            obtain ⟨hexp, s, hs, hlen⟩ := hr1
            exact ⟨last, extra, k, sl, hlast, hchain, hview, hk, hsl, hexp, s, hs, hlen⟩
        | Err e' =>
          obtain ⟨ce, hexp, hroot⟩ := hr1
          exact Or.inr ⟨last, extra, k, sl, ce, hlast, hchain, hview, hk, hsl, hexp, hroot⟩
  · have hget := h_get_c.1 self boot_level hacc
    refine WP.spec_mono (expand_key_spec_raw walks root h_ctx h_cc h_hkdf h_fmt h_args
      self self boot_level out_len info (.Ok none) hget
      (fun _ h => by cases h) (fun _ h => by cases h)) ?_
    rintro ⟨r1, s1⟩ ⟨hs1, hr1⟩
    subst hs1; subst hr1
    exact ⟨fun _ => rfl, fun h => (hacc h).elim⟩

end keystore2.boot_level_keys.BootLevelKeyCache
