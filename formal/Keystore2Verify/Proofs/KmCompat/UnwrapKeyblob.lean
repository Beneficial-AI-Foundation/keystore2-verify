import Keystore2Verify.Specs.Defs.KmCompat
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorem for `unwrap_keyblob`

`unwrap_keyblob` returns `Wrapped inner` when the blob starts with the prefix and its last 32
bytes are the HMAC tag of the rest, and `Raw` (the blob unchanged) in every other case.

Source: "keystore2/src/km_compat.rs"
-/

namespace keystore2.km_compat
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.KmCompat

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
  obtain ⟨b, hb, hb_iff⟩ := hstart keyblob KEYBLOB_PREFIX
  unfold unwrap_keyblob
  simp only [hb, bind_ok]
  cases b with
  | false =>
    have hnot : ¬ KEYBLOB_PREFIX.val <+: keyblob.val := fun h => by simp [h] at hb_iff
    simp [hnot]
  | true =>
    have hpre : KEYBLOB_PREFIX.val <+: keyblob.val := hb_iff.mp rfl
    have hplen : KEYBLOB_PREFIX.length ≤ keyblob.length := List.IsPrefix.length_le hpre
    have hidx : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8) keyblob
        { start := Slice.len KEYBLOB_PREFIX } =
        ok (Slice.drop keyblob (Slice.len KEYBLOB_PREFIX)) := by
      simp [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
        Slice.len, hplen]
    have hn' : keystore2_crypto.HMAC_SHA256_LEN = ok 32#usize := hn hpre
    simp only [↓reduceIte, hidx, bind_ok, hn']
    set rest := Slice.drop keyblob (Slice.len KEYBLOB_PREFIX) with hrest_def
    have hrest_val : rest.val = unwrapRest keyblob := by
      simp [hrest_def, Slice.drop, unwrapRest]
    have hrest_len : rest.length = (unwrapRest keyblob).length := by
      simp [Slice.length, hrest_val]
    by_cases hlt : (unwrapRest keyblob).length < 32
    · have hlt' : rest.len < 32#usize := by scalar_tac
      simp [hlt', hpre]
      omega
    · have hge : 32 ≤ (unwrapRest keyblob).length := by omega
      have hnlt : ¬ (rest.len < 32#usize) := by scalar_tac
      simp only [hnlt, ↓reduceIte]
      obtain ⟨i4, hi4, hi4v⟩ : ∃ i4, rest.len - 32#usize = ok i4 ∧
          i4.val = (unwrapRest keyblob).length - 32 := by
        have hsub := UScalar.sub_spec (x := rest.len) (y := 32#usize) (by scalar_tac)
        cases hx : rest.len - 32#usize <;> rw [hx] at hsub <;> simp_all [Slice.len]
      simp only [hi4, bind_ok]
      have hsplit_spec := core.slice.Slice.split_at.spec rest i4
        (by rw [hi4v, hrest_len]; omega)
      obtain ⟨⟨inner, want_tag⟩, hsplit, _, _, hinner_val, htag_val⟩ :=
        Keystore2Verify.SpecStyle.spec_iff_ok.mp hsplit_spec
      have hinner_eq : inner.val = unwrapInner keyblob 32 := by
        rw [hinner_val, hrest_val, hi4v, unwrapInner]
      have htag_eq : want_tag.val = unwrapTag keyblob 32 := by
        rw [htag_val, hrest_val, hi4v, unwrapTag]
      simp only [hsplit, bind_ok, uncurry_apply_pair]
      obtain ⟨hret, hok_eq, herr_log⟩ := hmac hpre hge inner hinner_eq
      obtain ⟨r, hr, -⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hret
      simp only [hr, bind_ok]
      cases r with
      | Ok tag =>
        obtain ⟨b1, hb1, hb1_iff⟩ := hok_eq tag hr want_tag tag
        simp only [hb1, bind_ok]
        cases b1 with
        | true =>
          have hteq : unwrapTag keyblob 32 = tag.val := by rw [← htag_eq]; exact hb1_iff.mp rfl
          simp only [↓reduceIte]
          refine Keystore2Verify.SpecStyle.spec_of_ok rfl
            ⟨fun h => absurd hpre h, fun _ hlt2 => by omega, fun _ _ inner' hinner' => ?_⟩
          have heq_inner : inner' = inner := Slice.ext inner' inner (hinner'.trans hinner_eq.symm)
          subst heq_inner
          refine ⟨fun tag' htag' => ?_, fun x hx => nomatch Result.ok_injective (hr.symm.trans hx)⟩
          rw [hr] at htag'
          obtain rfl := Result.ok_injective htag' |> core.result.Result.Ok.inj
          exact ⟨fun _ => rfl, fun hne => absurd hteq hne⟩
        | false =>
          have htne : unwrapTag keyblob 32 ≠ tag.val := fun h => by
            rw [← htag_eq] at h; simp [h] at hb1_iff
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine Keystore2Verify.SpecStyle.spec_of_ok rfl
            ⟨fun h => absurd hpre h, fun _ hlt2 => by omega, fun _ _ inner' hinner' => ?_⟩
          have heq_inner : inner' = inner := Slice.ext inner' inner (hinner'.trans hinner_eq.symm)
          subst heq_inner
          refine ⟨fun tag' htag' => ?_, fun x hx => nomatch Result.ok_injective (hr.symm.trans hx)⟩
          rw [hr] at htag'
          obtain rfl := Result.ok_injective htag' |> core.result.Result.Ok.inj
          exact ⟨fun heq => absurd heq htne, fun _ => rfl⟩
      | Err x =>
        obtain ⟨hcmp, hlog⟩ := herr_log x hr
        obtain ⟨b1, hb1⟩ : ∃ b1, core.cmp.PartialOrd.le.trait_default
            log.Level.Insts.CoreCmpPartialOrdLevelFilter log.Level.Error log.STATIC_MAX_LEVEL = ok b1 := by
          obtain ⟨o, ho⟩ := hcmp log.Level.Error log.STATIC_MAX_LEVEL
          unfold core.cmp.PartialOrd.le.trait_default core.cmp.PartialOrd.le.default core.cmp.PartialOrd.le_body
          exact ⟨decide (o = some .lt ∨ o = some .eq), by simp [ho]⟩
        simp only [hb1, bind_ok]
        have hpost : (¬ KEYBLOB_PREFIX.val <+: keyblob.val → KeyBlob.Raw keyblob = .Raw keyblob) ∧
            (KEYBLOB_PREFIX.val <+: keyblob.val → (unwrapRest keyblob).length < 32 →
              KeyBlob.Raw keyblob = .Raw keyblob) ∧
            (KEYBLOB_PREFIX.val <+: keyblob.val → 32 ≤ (unwrapRest keyblob).length →
              ∀ inner' : Slice Std.U8, inner'.val = unwrapInner keyblob 32 →
                (∀ tag, keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY inner' = ok (.Ok tag) →
                  (unwrapTag keyblob 32 = tag.val → KeyBlob.Raw keyblob = .Wrapped inner') ∧
                  (unwrapTag keyblob 32 ≠ tag.val → KeyBlob.Raw keyblob = .Raw keyblob)) ∧
                (∀ x', keystore2_crypto.hmac_sha256 KEYBLOB_HMAC_KEY inner' = ok (.Err x') →
                  KeyBlob.Raw keyblob = .Raw keyblob)) := by
          refine ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ inner' hinner' => ?_⟩
          have heq_inner : inner' = inner := Slice.ext inner' inner (hinner'.trans hinner_eq.symm)
          subst heq_inner
          exact ⟨fun tag htag => (nomatch Result.ok_injective (hr.symm.trans htag)), fun _ _ => rfl⟩
        cases b1 with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact Keystore2Verify.SpecStyle.spec_of_ok rfl hpost
        | true =>
          obtain ⟨hmax, hlog2⟩ := hlog hb1
          obtain ⟨lf, hlf⟩ := hmax
          obtain ⟨b2, hb2⟩ : ∃ b2, core.cmp.PartialOrd.le.trait_default
              log.Level.Insts.CoreCmpPartialOrdLevelFilter log.Level.Error lf = ok b2 := by
            obtain ⟨o, ho⟩ := hcmp log.Level.Error lf
            unfold core.cmp.PartialOrd.le.trait_default core.cmp.PartialOrd.le.default core.cmp.PartialOrd.le_body
            exact ⟨decide (o = some .lt ∨ o = some .eq), by simp [ho]⟩
          simp only [↓reduceIte, hlf, bind_ok, hb2]
          cases b2 with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact Keystore2Verify.SpecStyle.spec_of_ok rfl hpost
          | true =>
            obtain ⟨hloc, hapi⟩ := hlog2 lf hlf hb2
            obtain ⟨l, hl⟩ := hloc
            have hnew_dbg : core.fmt.rt.Argument.new_debug
                keystore2_crypto.error.Error.Insts.CoreFmtDebug x = ok () := rfl
            have hnew_args : ∀ (s : Std.Array Std.U8 53#usize)
                (a : Std.Array core.fmt.rt.Argument 1#usize),
                core.fmt.Arguments.new s a = ok () := fun _ _ => rfl
            have hapi' := hapi () () log.Level.Error
              (toStr "keystore2::km_compat", toStr "keystore2::km_compat", l)
            simp only [↓reduceIte, hnew_dbg, hnew_args, hl]
            erw [Std.bind_ok]; erw [Std.bind_ok]
            simp only [hapi', bind_ok]
            exact Keystore2Verify.SpecStyle.spec_of_ok rfl hpost

end keystore2.km_compat
