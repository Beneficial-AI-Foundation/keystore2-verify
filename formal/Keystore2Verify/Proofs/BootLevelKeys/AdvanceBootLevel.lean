/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.BootLevelKeys
import Keystore2Verify.Proofs.BootLevelKeys.LevelAccessible
import Keystore2Verify.Proofs.Lemmas.BootLevelKeysBind
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `BootLevelKeyCache::advance_boot_level`

Specifications for advancing the cached boot level and re-deriving keys.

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
open keystore2.alloc.collections.vec_deque
open core.cmp.PartialOrd.le renaming trait_default → leTraitDefault, «default» → leDefault
open core.cmp.PartialOrd renaming le_body → leBody
open Aeneas.Std.core.fmt.Arguments renaming new → argumentsNew
open core.fmt.rt
open core.result.Result.Insts.CoreOpsTry renaming branch → resultBranch
open core.result.Result.Insts.CoreOpsTry_traitFromResidualResult renaming
  from_residual → resultFromResidual
open log.Level.Insts renaming CoreCmpPartialOrdLevelFilter → levelFilterOrd

/-- `x - y` on `usize` succeeds with the difference when `y ≤ x`. -/
private theorem usize_sub_ok (x y : Usize) (h : y.val ≤ x.val) :
    ∃ z, x - y = ok z ∧ z.val = x.val - y.val := by
  have hb := x.hBounds
  refine ⟨⟨BitVec.ofNat _ (x.val - y.val)⟩, ?_, ?_⟩
  · change UScalar.sub x y = _
    simp [UScalar.sub, not_lt.2 h]
  · simp only [UScalar.val, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simp only [UScalar.val] at hb ⊢; omega)

/-- The value that the model of `Argument::new_debug` and `new_display` returns. -/
private def argUnit : Argument := ()

/-- The value that the model of `Arguments::new` returns. -/
private def argsUnit : core.fmt.Arguments := ()

/-- `Argument::new_debug` returns the unit value, whatever its inputs. -/
private theorem new_debug_eq {T : Type} (i : core.fmt.Debug T) (x : T) :
    Argument.new_debug i x = ok argUnit := rfl

/-- `Argument::new_display` returns the unit value, whatever its inputs. -/
private theorem new_display_eq {T : Type} (i : core.fmt.Display T) (x : T) :
    Argument.new_display i x = ok argUnit := rfl

/-- `Arguments::new` returns the unit value, whatever its inputs. -/
private theorem args_new_eq {N M : Usize} (x : Array U8 N) (y : Array Argument M) :
    argumentsNew x y = ok argsUnit := rfl

/-- `Level <= LevelFilter` never fails when the comparison of the two never fails. -/
private theorem level_le_total (hcmp : LogLevelPartialCmpSpec) (x : log.Level)
    (y : log.LevelFilter) :
    ∃ b, leTraitDefault levelFilterOrd x y
      = ok b := by
  obtain ⟨c, hc⟩ := hcmp x y
  simp only [leTraitDefault, leDefault,
    leBody, hc, bind_tc_ok]
  exact ⟨_, rfl⟩

/-- exact: if the level is not accessible and `advance_boot_level` returns normally, it returns
`Ok ()` and leaves the cache unchanged. In the Rust source this path only logs. -/
theorem BootLevelKeyCache_advance_boot_level_not_accessible
    (s s' : BootLevelKeyCache) (L : BootLevel) (r : core.result.Result Unit anyhow.Error)
    (hacc : BootLevelKeyCache.level_accessible s L = ok false)
    (h : BootLevelKeyCache.advance_boot_level s L = ok (r, s')) :
    r = ROk () ∧ s' = s := by
  unfold BootLevelKeyCache.advance_boot_level at h
  simp only [hacc, bind_ok, Bool.false_eq_true, ite_false] at h
  simp [bind_eq_ok_iff] at h
  grind

/-- conditional: if the level is not accessible, `advance_boot_level` does not fail: it returns
`Ok ()` and the same cache. Hypotheses: the shared assumptions for the log calls (`max_level`,
`Level` comparison, `loc`, `log`) and for `VecDeque::len`, for the view `view` of the queue. -/
theorem BootLevelKeyCache_advance_boot_level_not_accessible_ok (view : View)
    (hmax : LogMaxLevelSpec) (hcmp : LogLevelPartialCmpSpec) (hloc : LogLocSpec)
    (hlog : LogPrivateApiLogSpec) (hlen : ZVecQueueLenSpec view)
    (s : BootLevelKeyCache) (L : BootLevel)
    (hacc : BootLevelKeyCache.level_accessible s L = ok false) :
    BootLevelKeyCache.advance_boot_level s L = ok (ROk (), s) := by
  obtain ⟨b1, hb1⟩ := level_le_total hcmp log.Level.Error log.STATIC_MAX_LEVEL
  obtain ⟨lf, hlf⟩ := hmax
  obtain ⟨b2, hb2⟩ := level_le_total hcmp log.Level.Error lf
  obtain ⟨n, hn, -⟩ := hlen s.cache
  obtain ⟨l, hl⟩ := hloc
  unfold BootLevelKeyCache.advance_boot_level
  cases b1 <;> cases b2
  · simp [hacc, hb1, hlf, hb2]
  · simp [hacc, hb1, hlf, hb2]
  · simp [hacc, hb1, hlf, hb2]
  · simp only [hacc, hb1, hlf, hn, new_debug_eq, new_display_eq, args_new_eq, hl, bind_ok, hb2,
      ↓reduceIte, Bool.false_eq_true]
    rw [hlog]
    simp

/-- conditional: a level below the current level is not advanced to. `advance_boot_level`
returns `Ok ()` and the same cache, without a change. Hypotheses: the shared assumptions of
`advance_boot_level_not_accessible_ok`. -/
theorem BootLevelKeyCache_advance_boot_level_below (view : View)
    (hmax : LogMaxLevelSpec) (hcmp : LogLevelPartialCmpSpec) (hloc : LogLocSpec)
    (hlog : LogPrivateApiLogSpec) (hlen : ZVecQueueLenSpec view)
    (s : BootLevelKeyCache) (L : BootLevel) (hlt : L.val < s.current.val) :
    BootLevelKeyCache.advance_boot_level s L = ok (ROk (), s) :=
  BootLevelKeyCache_advance_boot_level_not_accessible_ok view hmax hcmp hloc hlog hlen s L
    (BootLevelKeyCache_level_accessible_lt s L hlt)

/-- conditional: if the level is accessible and `get_hkdf_key` returned the cache `s1`, then
`advance_boot_level` either returns an `Err` together with `s1`, or returns `Ok ()` together
with a cache whose current level is the requested level. Hypotheses: the call outcome
`get_hkdf_key s L = ok (r0, s1)` (`hget`), where `r0` and `s1` are otherwise arbitrary; that the
level is accessible (`hacc`); and that `advance_boot_level` returned `ok (r, s')` (`h`). -/
theorem BootLevelKeyCache_advance_boot_level_accessible_shape
    (s s1 s' : BootLevelKeyCache) (L : BootLevel)
    (r0 : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error)
    (r : core.result.Result Unit anyhow.Error)
    (hacc : BootLevelKeyCache.level_accessible s L = ok true)
    (hget : BootLevelKeyCache.get_hkdf_key s L = ok (r0, s1))
    (h : BootLevelKeyCache.advance_boot_level s L = ok (r, s')) :
    (s' = s1 ∧ ∃ e, r = RErr e) ∨
      (r = ROk () ∧ s'.current = L) := by
  unfold BootLevelKeyCache.advance_boot_level at h
  simp only [hacc, hget, core.hint.must_use, resultBranch, bind_ok, uncurry_apply_pair,
    ↓reduceIte, bind_eq_ok_iff] at h
  obtain ⟨a, -, str, -, r1, -, h⟩ := h
  rcases r1 with v | e
  · simp only [ok.injEq, exists_eq_left', bind_eq_ok_iff, Prod.exists, uncurry_apply_pair,
      Prod.mk.injEq, exists_and_right] at h
    grind
  · simp only [ok.injEq, resultFromResidual, core.convert.FromSame.from, bind_tc_ok,
      exists_eq_left', bind_ok, Prod.mk.injEq] at h
    exact Or.inl ⟨h.2.symm, e, h.1.symm⟩

/-- conditional: if the level is accessible and `get_hkdf_key` returned `Err e` with the cache
`s1`, then `advance_boot_level` returns an `Err` with the same root cause and the cache `s1`:
the wrapper returns the state supplied by the lookup, without further change. Hypotheses: the
outcome of `get_hkdf_key` (`hget`), the shared assumption `ResultContextAssumption` for
`Result::context` (`ContextKeySpec`), and the shared assumptions that the message building does not
panic (`format`, `from_str_nonconst`). -/
theorem BootLevelKeyCache_advance_boot_level_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hctx : ContextKeySpec walks root) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (s s1 : BootLevelKeyCache) (L : BootLevel) (e : anyhow.Error) (hwe : walks e)
    (hacc : BootLevelKeyCache.level_accessible s L = ok true)
    (hget : BootLevelKeyCache.get_hkdf_key s L = ok (RErr e, s1)) :
    ∃ e', BootLevelKeyCache.advance_boot_level s L = ok (RErr e', s1) ∧
      root e' = root e := by
  obtain ⟨a, ha⟩ := hargs (toStr "keystore2/src/boot_level_keys.rs:253: Advancing cache")
  obtain ⟨str, hs⟩ := hfmt a
  obtain ⟨e', he', hr⟩ := hctx.2 e str hwe
  refine ⟨e', ?_, hr⟩
  unfold BootLevelKeyCache.advance_boot_level
  simp [hacc, hget, ha, hs, he', core.hint.must_use, resultBranch, resultFromResidual]

/-- conditional: if the level is accessible and `get_hkdf_key` returned `Ok` with the cache `s1`,
then `advance_boot_level` returns `Ok ()` and a cache whose current level is the requested level
and whose queue is the queue of `s1` without its first `L - current` entries (`current` is that
of `s1`). The bound `hlen` is not strict, which is what `split_off` accepts (an offset equal to
the length is allowed), so this statement does not exclude an empty retained queue. Excluding it
needs a fact about `get_hkdf_key`, whose Rust body the translation leaves opaque: it is blocked by
extraction. The theorem `advance_boot_level_ok_retained` below adds the outcome of the lookup as
a hypothesis and concludes that the queue is not empty. Hypotheses: the outcome of
`get_hkdf_key` (`hget`); that the cache `s1` has current level at most `L` (`hle`) and at least
`L - current` entries (`hlen`), which is what makes the subtraction and the split succeed; the
shared assumption for `VecDeque::split_off`; `ContextKeySpec`; the assumptions `format` and
`from_str_nonconst`. -/
theorem BootLevelKeyCache_advance_boot_level_ok (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (hsplit : ZVecQueueSplitOffSpec view)
    (hctx : ContextKeySpec walks root) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (s s1 : BootLevelKeyCache) (L : BootLevel) (o : Option keystore2_crypto.zvec.ZVec)
    (hacc : BootLevelKeyCache.level_accessible s L = ok true)
    (hget : BootLevelKeyCache.get_hkdf_key s L = ok (ROk o, s1))
    (hle : s1.current.val ≤ L.val)
    (hlen : L.val - s1.current.val ≤ (view s1.cache).length) :
    ∃ s', BootLevelKeyCache.advance_boot_level s L = ok (ROk (), s') ∧
      s'.current = L ∧ view s'.cache = (view s1.cache).drop (L.val - s1.current.val) := by
  obtain ⟨a, ha⟩ := hargs (toStr "keystore2/src/boot_level_keys.rs:253: Advancing cache")
  obtain ⟨str, hs⟩ := hfmt a
  obtain ⟨i1, hi1, hv1⟩ := usize_sub_ok L s1.current hle
  obtain ⟨tl, hd, hsp, hvt, -⟩ := hsplit.2 s1.cache i1 (by omega)
  refine ⟨{ current := L, cache := tl }, ?_, rfl, by simp [hvt, hv1]⟩
  unfold BootLevelKeyCache.advance_boot_level
  simp [hacc, hget, ha, hs, hctx.1 (Or.inl rfl) o str, core.hint.must_use,
    resultBranch, hi1, hsp]

/-- conditional: as `advance_boot_level_ok`, with one more hypothesis about the lookup: the queue
of the cache `s1` that `get_hkdf_key` returned has more than `L - current` entries (`hlong`).
Then the queue that `advance_boot_level` keeps is not empty, and its first element is the entry
of the queue of `s1` at the offset `L - current`. In the Rust source the lookup grows the queue
until it has an element at the requested offset, and the split keeps the elements from that
offset; the translation leaves `get_hkdf_key` opaque, so `hlong` is a hypothesis here, not a
consequence (blocked by extraction). The statement does not relate the returned key `o` to the
retained entry, for the same reason. Hypotheses: the outcome of `get_hkdf_key` (`hget`); that
the cache `s1` has current level at most `L` (`hle`); `hlong`; the shared assumption for
`VecDeque::split_off`; `ContextKeySpec`; the assumptions `format` and `from_str_nonconst`. -/
theorem BootLevelKeyCache_advance_boot_level_ok_retained (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (hsplit : ZVecQueueSplitOffSpec view)
    (hctx : ContextKeySpec walks root) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (s s1 : BootLevelKeyCache) (L : BootLevel) (o : Option keystore2_crypto.zvec.ZVec)
    (hacc : BootLevelKeyCache.level_accessible s L = ok true)
    (hget : BootLevelKeyCache.get_hkdf_key s L = ok (ROk o, s1))
    (hle : s1.current.val ≤ L.val)
    (hlong : L.val - s1.current.val < (view s1.cache).length) :
    ∃ s', BootLevelKeyCache.advance_boot_level s L = ok (ROk (), s') ∧
      s'.current = L ∧ view s'.cache ≠ [] ∧
      (view s'.cache).head? = (view s1.cache)[L.val - s1.current.val]? := by
  obtain ⟨s', hs', hc, hv⟩ := BootLevelKeyCache_advance_boot_level_ok view walks root hsplit hctx
    hfmt hargs s s1 L o hacc hget hle (by omega)
  refine ⟨s', hs', hc, ?_, ?_⟩
  · rw [hv]; simp [List.drop_eq_nil_iff]; omega
  · rw [hv]; simp

/-- conditional: if the level is accessible and `get_hkdf_key` fails (returns `fail x`), then
`advance_boot_level` fails with the same `x`. Hypotheses: the level is accessible (`hacc`) and
the outcome of `get_hkdf_key` (`hget`). No shared assumption is needed. -/
theorem BootLevelKeyCache_advance_boot_level_fail_get_hkdf_key
    (s : BootLevelKeyCache) (L : BootLevel) (x : Error)
    (hacc : BootLevelKeyCache.level_accessible s L = ok true)
    (hget : BootLevelKeyCache.get_hkdf_key s L = fail x) :
    BootLevelKeyCache.advance_boot_level s L = fail x := by
  unfold BootLevelKeyCache.advance_boot_level
  simp [hacc, hget]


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

/-- **Spec theorem for `keystore2::boot_level_keys::BootLevelKeyCache::advance_boot_level`,
without `GetHkdfKeyContract`**

Advances the cache to `new_boot_level` if it is accessible (`self.current.val ≤ new_boot_level.val`
and `view self.cache ≠ []`). If inaccessible, logs an error and returns `Ok ()` with `self`
unchanged. If accessible, calls untranslated `BootLevelKeyCache::get_hkdf_key` (`h_get`): on `Ok`,
sets `current` to `new_boot_level` and drops the prefix `new_boot_level - self1.current` from
`self1.cache` via `VecDeque::split_off` (`h_split`); on `Err e`, returns `self1` and wraps `e`
preserving `root e` via `ContextKeySpec` (`h_ctx`). Logging uses `LogMaxLevelSpec`,
`LogLevelPartialCmpSpec`, `LogLocSpec`, `LogPrivateApiLogSpec`, and `ZVecQueueLenSpec`.
Intent: boot_level_keys.rs:241-264. -/
theorem advance_boot_level_spec_raw (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_empty : ZVecQueueIsEmptySpec view)
    (h_len : ZVecQueueLenSpec view)
    (h_split : ZVecQueueSplitOffSpec view)
    (h_max : LogMaxLevelSpec) (h_cmp : LogLevelPartialCmpSpec)
    (h_loc : LogLocSpec) (h_log : LogPrivateApiLogSpec)
    (h_ctx : ContextKeySpec walks root)
    (h_fmt : AllocFmtFormatSpec)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (self self1 : BootLevelKeyCache)
    (new_boot_level : BootLevel)
    (r0 : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error)
    (h_get : self.current.val ≤ new_boot_level.val → view self.cache ≠ [] →
      get_hkdf_key self new_boot_level = ok (r0, self1))
    (h_ok : self.current.val ≤ new_boot_level.val → view self.cache ≠ [] →
      ∀ o, r0 = .Ok o →
        self1.current.val ≤ new_boot_level.val ∧
        new_boot_level.val - self1.current.val ≤ (view self1.cache).length)
    (h_err : self.current.val ≤ new_boot_level.val → view self.cache ≠ [] →
      ∀ e, r0 = .Err e → walks e) :
    advance_boot_level self new_boot_level
      ⦃ (result : core.result.Result Unit anyhow.Error × BootLevelKeyCache) =>
      (¬ (self.current.val ≤ new_boot_level.val ∧ view self.cache ≠ []) →
        result = (.Ok (), self)) ∧
      (self.current.val ≤ new_boot_level.val ∧ view self.cache ≠ [] →
        match r0 with
        | .Ok _ =>
          result.1 = .Ok () ∧
          result.2.current = new_boot_level ∧
          view result.2.cache = (view self1.cache).drop (new_boot_level.val - self1.current.val)
        | .Err e =>
          result.2 = self1 ∧
          ∃ e', result.1 = .Err e' ∧ root e' = root e) ⦄ := by
  obtain ⟨b_acc, hb_acc, hacc_iff⟩ :=
    BootLevelKeyCache_level_accessible_iff view h_empty self new_boot_level
  unfold advance_boot_level
  step with of_eq_ok hb_acc as ⟨b, hb⟩
  subst hb
  split
  · rename_i htrue
    obtain ⟨hle_self, hne⟩ := hacc_iff.mp htrue
    have hget := h_get hle_self hne
    step with of_eq_ok hget as ⟨r, cache1, hr, hs1⟩
    subst hr
    subst hs1
    step*
    cases r with
    | Ok o =>
      obtain ⟨hle, hbound⟩ := h_ok hle_self hne o rfl
      have hctx_ok := h_ctx.1 (Or.inl rfl) o s1
      step with of_eq_ok hctx_ok as ⟨r1, hr1⟩
      subst hr1
      have hbr : core.result.Result.Insts.CoreOpsTry.branch (.Ok o :
          core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) =
          ok (.Continue o) := rfl
      step with of_eq_ok hbr as ⟨cf, hcf⟩
      subst hcf
      have hsub : new_boot_level - cache1.current =
          ok ⟨BitVec.ofNat _ (new_boot_level.val - cache1.current.val)⟩ := by
        change UScalar.sub new_boot_level cache1.current = _
        simp only [UScalar.sub, not_lt.2 hle, ↓reduceIte]
      step with of_eq_ok hsub as ⟨i1, hi1⟩
      have hi1_val : i1.val = new_boot_level.val - cache1.current.val := by
        rw [hi1]
        have hb := new_boot_level.hBounds
        simp only [UScalar.val, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by simp only [UScalar.val] at hb ⊢; omega)
      obtain ⟨vd, hd, hsp, hvd, -⟩ := h_split.2 cache1.cache i1 (by omega)
      step with of_eq_ok hsp as ⟨vd', hd', hvd', _⟩
      subst hvd'
      step*
    | Err e =>
      have hwe := h_err hle_self hne e rfl
      obtain ⟨e', he', hroot⟩ := h_ctx.2 e s1 hwe
      step with of_eq_ok he' as ⟨r1, hr1⟩
      subst hr1
      have hbr : core.result.Result.Insts.CoreOpsTry.branch (.Err e' :
          core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) =
          ok (.Break (.Err e')) := rfl
      step with of_eq_ok hbr as ⟨cf, hcf⟩
      subst hcf
      have hfr : core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame anyhow.Error) (.Err e') = ok (.Err e') := by
        simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from, bind_tc_ok]
      step with of_eq_ok hfr as ⟨r2, hr2⟩
      subst hr2
      step*
  · rename_i hfalse
    have hnot : ¬ (self.current.val ≤ new_boot_level.val ∧ view self.cache ≠ []) :=
      fun h => hfalse (hacc_iff.mpr h)
    obtain ⟨n, hn, -⟩ := h_len self.cache
    step with le_level_spec h_cmp as ⟨b1⟩
    split
    · step with max_level_spec h_max as ⟨lf⟩
      step with le_level_spec h_cmp as ⟨b2⟩
      split
      · step with of_eq_ok hn as ⟨i, _⟩
        step*
      · step*
    · step*

/-- **Spec theorem for `keystore2::boot_level_keys::BootLevelKeyCache::advance_boot_level`**

Advances the cache to `new_boot_level` under `GetHkdfKeyContract`. When inaccessible, logs an
error and returns `(Ok (), self)`. When accessible, grows the cache deterministically by
`HkdfAdvanceChain`, drops the prefix `new_boot_level - self.current`, and sets
`current = new_boot_level` on `Ok ()`; on a failing advance step (`HkdfAdvanceFail`), keeps
`current = self.current`, retains earlier pushed entries in the cache, and returns `Err e'` with
`root e' = ErrRoot.crypto ce`.
Intent: boot_level_keys.rs:241-264. -/
@[step]
theorem advance_boot_level_spec (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_get_c : GetHkdfKeyContract view walks root)
    (h_empty : ZVecQueueIsEmptySpec view)
    (h_len : ZVecQueueLenSpec view)
    (h_split : ZVecQueueSplitOffSpec view)
    (h_max : LogMaxLevelSpec) (h_cmp : LogLevelPartialCmpSpec)
    (h_loc : LogLocSpec) (h_log : LogPrivateApiLogSpec)
    (h_ctx : ContextKeySpec walks root)
    (h_fmt : AllocFmtFormatSpec)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (self : BootLevelKeyCache)
    (new_boot_level : BootLevel)
    (h_get : self.current.val ≤ new_boot_level.val → view self.cache ≠ [] →
      ∃ r0 self1, get_hkdf_key self new_boot_level = ok (r0, self1)) :
    advance_boot_level self new_boot_level
      ⦃ (result : core.result.Result Unit anyhow.Error × BootLevelKeyCache) =>
      (¬ (self.current.val ≤ new_boot_level.val ∧ view self.cache ≠ []) →
        result = (.Ok (), self)) ∧
      (self.current.val ≤ new_boot_level.val ∧ view self.cache ≠ [] →
        match result.1 with
        | .Ok () =>
          result.2.current = new_boot_level ∧
          ∃ last extra, (view self.cache).getLast? = some last ∧
            HkdfAdvanceChain zvecDeref keystore2_crypto.hkdf_expand last
              (new_boot_level.val + 1 - self.current.val - (view self.cache).length) extra ∧
            view result.2.cache =
              (view self.cache ++ extra).drop (new_boot_level.val - self.current.val)
        | .Err e' =>
          (∃ r0, get_hkdf_key self new_boot_level = ok (r0, result.2)) ∧
          result.2.current = self.current ∧
          ∃ last extra ce, (view self.cache).getLast? = some last ∧
            HkdfAdvanceFail zvecDeref keystore2_crypto.hkdf_expand last
              (new_boot_level.val + 1 - self.current.val - (view self.cache).length) extra ce ∧
            view result.2.cache = view self.cache ++ extra ∧
            root e' = ErrRoot.crypto ce) ⦄ := by
  by_cases ha : self.current.val ≤ new_boot_level.val ∧ view self.cache ≠ []
  · obtain ⟨hle, hne⟩ := ha
    obtain ⟨last, hlast⟩ := getLast?_of_ne_nil hne
    obtain ⟨r0, self1, hget⟩ := h_get hle hne
    obtain ⟨hcur, hbody⟩ := h_get_c.2 self new_boot_level r0 self1 hget hle last hlast
    have hok : ∀ o, r0 = .Ok o →
        self1.current.val ≤ new_boot_level.val ∧
        new_boot_level.val - self1.current.val ≤ (view self1.cache).length := by
      intro o ho; subst ho
      cases o with
      | none => exact hbody.elim
      | some k =>
        obtain ⟨extra, _, hv, hk⟩ := hbody
        have hlt : new_boot_level.val - self.current.val < (view self1.cache).length :=
          (List.getElem?_eq_some_iff.mp hk).1
        rw [hcur]
        exact ⟨hle, Nat.le_of_lt hlt⟩
    have herr : ∀ e, r0 = .Err e → walks e := by
      intro e he; subst he; exact hbody.1
    refine WP.spec_mono (advance_boot_level_spec_raw view walks root h_empty h_len h_split
      h_max h_cmp h_loc h_log h_ctx h_fmt h_args self self1 new_boot_level r0
      (fun _ _ => hget) (fun _ _ => hok) (fun _ _ => herr)) ?_
    rintro ⟨r1, s1⟩ ⟨_, hres⟩
    have hres' := hres ⟨hle, hne⟩
    refine ⟨fun h => (h ⟨hle, hne⟩).elim, fun _ => ?_⟩
    cases r0 with
    | Ok o =>
      cases o with
      | none => exact hbody.elim
      | some k =>
        obtain ⟨extra, hch, hv, _⟩ := hbody
        obtain ⟨hr1, hcur1, hv1⟩ := hres'
        subst hr1
        rw [hcur, hv] at hv1
        exact ⟨hcur1, last, extra, hlast, hch, hv1⟩
    | Err e =>
      obtain ⟨_, extra, ce, hf, hv, hre⟩ := hbody
      obtain ⟨hs1, e', hr1, hroot'⟩ := hres'
      subst hs1 hr1
      exact ⟨⟨.Err e, hget⟩, hcur, last, extra, ce, hlast, hf, hv, hroot'.trans hre⟩
  · refine WP.spec_mono (advance_boot_level_spec_raw view walks root h_empty h_len h_split
      h_max h_cmp h_loc h_log h_ctx h_fmt h_args self self new_boot_level (.Ok none)
      (fun h1 h2 => (ha ⟨h1, h2⟩).elim) (fun h1 h2 => (ha ⟨h1, h2⟩).elim)
      (fun h1 h2 => (ha ⟨h1, h2⟩).elim)) ?_
    rintro ⟨r1, s1⟩ ⟨hnacc, _⟩
    exact ⟨fun _ => hnacc ha, fun h => (ha h).elim⟩

end keystore2.boot_level_keys.BootLevelKeyCache
