/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.KmCompat
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `unwrap_keyblob`

`unwrap_keyblob` returns `Wrapped inner` when the blob starts with the prefix and its last 32
bytes are the HMAC tag of the rest, and `Raw` (the blob unchanged) in every other case.

Source: "keystore2/src/km_compat.rs"
-/

namespace keystore2.km_compat
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.KmCompat Keystore2Verify.SpecStyle
open Keystore2Verify.StepAdapters

/-- **Spec theorem for `keystore2::km_compat::unwrap_keyblob`**

conditional: a blob that does not start with the prefix is `Raw`, unchanged. In the Rust source
this path returns before `HMAC_SHA256_LEN` is read. A blob that starts with the prefix but has
fewer than 32 bytes (`HMAC_SHA256_LEN`) after it is `Raw`, unchanged. In the Rust source this path
returns before `hmac_sha256` is called. When the prefix matches and at least 32 bytes follow it, the
inner blob `inner` is the bytes after the prefix without the last 32 (`unwrapInner`), and the wanted
tag is those last 32 bytes (`unwrapTag`). If `hmac_sha256` over `inner` returns a tag equal to the
wanted tag, the blob is wrapped and `unwrap_keyblob` returns the inner blob (a part of the input);
if the tag differs from the wanted tag, the result is `Raw`, unchanged; if `hmac_sha256` returns an
error, the result is `Raw`, unchanged, and the Rust source emits an error log only when the level
`Error` passes both the static maximum level (`STATIC_MAX_LEVEL`) and the runtime maximum level
that `log::max_level` returns.
Hypotheses: the assumption `CoreSliceStartsWithSpec`. Only when the prefix matches: the assumption
that `HMAC_SHA256_LEN` is 32. Only when, in addition, at least 32 bytes follow the prefix:
`hmac_sha256` on `inner` returns (it does not panic). Only when, in addition, it returns a tag: the
assumption `Shared0SliceEqSpec`; only when it returns an error: the assumption
`LogLevelPartialCmpSpec` for the level comparisons. Only when, in addition, `Error` passes
`STATIC_MAX_LEVEL`: the assumption `LogMaxLevelSpec` for the read of the runtime level. Only when,
in addition, `Error` passes the level `lf` that this read returns: the assumptions `LogLocSpec` and
`LogPrivateApiLogSpec` for the logging call.
Intent: the doc comment and body of `unwrap_keyblob` (km_compat.rs:101-125) with
`HMAC_SHA256_LEN` = 32 (keystore2/src/crypto/lib.rs:43): the last 32 bytes after the prefix are
the tag. -/
@[step]
theorem unwrap_keyblob_spec (keyblob : Slice Std.U8)
    (hstart : CoreSliceStartsWithSpec)
    (hn : KEYBLOB_PREFIX.val <+: keyblob.val → HmacSha256LenSpec)
    (hmac : KeyblobHmacContract keyblob) :
    unwrap_keyblob keyblob ⦃ (result : KeyBlob) =>
      (¬ KEYBLOB_PREFIX.val <+: keyblob.val → result = .Raw keyblob) ∧
      (KEYBLOB_PREFIX.val <+: keyblob.val → (unwrapRest keyblob).length < 32 →
        result = .Raw keyblob) ∧
      (KEYBLOB_PREFIX.val <+: keyblob.val → 32 ≤ (unwrapRest keyblob).length →
        ∀ inner : Slice Std.U8, inner.val = unwrapInner keyblob 32 →
          (∀ tag, keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY inner = ok (.Ok tag) →
            (unwrapTag keyblob 32 = tag.val → result = .Wrapped inner) ∧
            (unwrapTag keyblob 32 ≠ tag.val → result = .Raw keyblob)) ∧
          (∀ x, keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY inner = ok (.Err x) →
            result = .Raw keyblob)) ⦄ := by
  have hstart_spec :
      core.slice.Slice.starts_with core.cmp.PartialEqU8 keyblob KEYBLOB_PREFIX
        ⦃ (b : Bool) => b = true ↔ KEYBLOB_PREFIX.val <+: keyblob.val ⦄ :=
    spec_iff_ok.mpr (hstart keyblob KEYBLOB_PREFIX)
  unfold unwrap_keyblob
  step as ⟨b, hb_iff⟩
  cases b with
  | false =>
    step*
  | true =>
    have hpre : KEYBLOB_PREFIX.val <+: keyblob.val := hb_iff.mp rfl
    have hplen : KEYBLOB_PREFIX.length ≤ keyblob.length := List.IsPrefix.length_le hpre
    have hn_spec : keystore2_crypto.HMAC_SHA256_LEN ⦃ (n : Std.Usize) => n = 32#usize ⦄ :=
      spec_eq_iff_ok.mpr (hn hpre)
    simp only [↓reduceIte]
    step as ⟨rest, hrest_val, hrest_len⟩
    have hrest_eq : rest.val = unwrapRest keyblob := by
      simpa [unwrapRest, Slice.len_val] using hrest_val
    have hrest_len_eq : rest.length = (unwrapRest keyblob).length := by
      simp only [Slice.length, hrest_eq]
    step as ⟨i2, hi2⟩
    subst hi2
    split
    · rename_i hlt'
      have hlt : (unwrapRest keyblob).length < 32 := by rw [← hrest_len_eq]; scalar_tac
      step*
    · rename_i hnlt
      have hge : 32 ≤ (unwrapRest keyblob).length := by rw [← hrest_len_eq]; scalar_tac
      step as ⟨i4, hi4v⟩
      step as ⟨inner, want_tag, _, _, hinner_val, htag_val⟩
      have hi4_eq : i4.val = (unwrapRest keyblob).length - 32 := by
        rw [hi4v, Slice.len_val, hrest_len_eq]
      have hinner_eq : inner.val = unwrapInner keyblob 32 := by
        rw [hinner_val, hrest_eq, hi4_eq, unwrapInner]
      have htag_eq : want_tag.val = unwrapTag keyblob 32 := by
        rw [htag_val, hrest_eq, hi4_eq, unwrapTag]
      obtain ⟨hret, hok_eq, herr_log⟩ := hmac hpre hge inner hinner_eq
      step with spec_with_eq hret as ⟨r, hr⟩
      cases r with
      | Ok tag =>
        have heq_spec :
            Shared0Slice.Insts.CoreCmpPartialEqVec.eq alloc.alloc.Global core.cmp.PartialEqU8
              want_tag tag ⦃ (b1 : Bool) => b1 = true ↔ want_tag.val = tag.val ⦄ :=
          spec_iff_ok.mpr (hok_eq tag hr want_tag tag)
        step as ⟨b1, hb1_iff⟩
        cases b1 with
        | true =>
          step*
          have hteq : unwrapTag keyblob 32 = tag.val := by rw [← htag_eq]; exact hb1_iff.mp rfl
          refine ⟨fun h => absurd hpre h, fun _ hlt2 => by omega, fun _ _ inner' hinner' => ?_⟩
          have heq_inner : inner' = inner := Slice.ext inner' inner (hinner'.trans hinner_eq.symm)
          subst heq_inner
          refine ⟨fun tag' htag' => ?_, fun x hx => nomatch Result.ok_injective (hr.symm.trans hx)⟩
          rw [hr] at htag'
          obtain rfl := Result.ok_injective htag' |> core.result.Result.Ok.inj
          exact ⟨fun _ => rfl, fun hne => absurd hteq hne⟩
        | false =>
          step*
          have htne : unwrapTag keyblob 32 ≠ tag.val := fun h => by
            rw [← htag_eq] at h; have := hb1_iff.mpr h; cases this
          refine ⟨fun h => absurd hpre h, fun _ hlt2 => by omega, fun _ _ inner' hinner' => ?_⟩
          have heq_inner : inner' = inner := Slice.ext inner' inner (hinner'.trans hinner_eq.symm)
          subst heq_inner
          refine ⟨fun tag' htag' => ?_, fun x hx => nomatch Result.ok_injective (hr.symm.trans hx)⟩
          rw [hr] at htag'
          obtain rfl := Result.ok_injective htag' |> core.result.Result.Ok.inj
          exact ⟨fun heq => absurd heq htne, fun _ => trivial⟩
      | Err x =>
        obtain ⟨hcmp, hlog⟩ := herr_log x hr
        have hpost :
            ∀ inner' : Slice Std.U8, inner'.val = unwrapInner keyblob 32 →
              (∀ tag, keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY inner' = ok (.Ok tag) →
                (unwrapTag keyblob 32 = tag.val → KeyBlob.Raw keyblob = .Wrapped inner') ∧
                (unwrapTag keyblob 32 ≠ tag.val → True)) ∧
              (∀ x', keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY inner' = ok (.Err x') →
                True) := by
          intro inner' hinner'
          have heq_inner : inner' = inner := Slice.ext inner' inner (hinner'.trans hinner_eq.symm)
          subst heq_inner
          exact ⟨fun tag htag => (nomatch Result.ok_injective (hr.symm.trans htag)),
            fun _ _ => trivial⟩
        step with spec_with_eq (le_level_spec hcmp log.Level.Error log.STATIC_MAX_LEVEL)
          as ⟨b1, hb1⟩
        cases b1 with
        | false =>
          step*
        | true =>
          obtain ⟨hmax, hlog2⟩ := hlog hb1
          simp only [↓reduceIte]
          step with spec_with_eq (max_level_spec hmax) as ⟨lf, hlf⟩
          step with spec_with_eq (le_level_spec hcmp log.Level.Error lf) as ⟨b2, hb2⟩
          cases b2 with
          | false =>
            step*
          | true =>
            obtain ⟨hloc, hapi⟩ := hlog2 lf hlf hb2
            step*

end keystore2.km_compat
