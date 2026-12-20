/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Specs.Defs.Database
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Shared `step` adapters for external contracts and standard helpers

This module provides reusable `@[step]` lemmas and helpers that bridge keystore2's external
assumptions (`Keystore2Verify.Externals` and `Keystore2Verify.ExternalsMore`) and Aeneas's `step`
tactic without changing any fenced specification statement:

1. `spec_with_eq`: attaches the equality `m = ok r` to a Hoare triple so later hypotheses
   conditioned on `m = ok r` can be instantiated via `step with spec_with_eq h as ⟨r, hr, _⟩`.
2. Logging adapters (`le_level_spec`, `max_level_spec`, `loc_spec`, `private_log_spec`).
3. Formatting and `must_use` adapters (`arguments_new_spec`, `arguments_from_str_spec`,
   `new_debug_spec`, `new_display_spec`, `new_lower_hex_spec`, `from_str_nonconst_spec`,
   `format_spec`, `must_use_spec`, `anyhow_must_use_spec`).
4. String, deref, slice, numeric, clone, and container adapters for the most common closed
   assumptions in `Externals` and `ExternalsMore`.

Every `@[step]` adapter has a concrete extracted or standard-library head constant and explicit
contract hypotheses so `step*` never hijacks unrelated goals.
-/

namespace Keystore2Verify.StepAdapters
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals

/-! ## General triple helper -/

/-- Attach the equality `m = ok r` to a Hoare triple `m ⦃ p ⦄`. Use with
`step with spec_with_eq h as ⟨r, hr, hp⟩` when later hypotheses depend on `m = ok r`. -/
theorem spec_with_eq {α : Type} {m : Result α} {p : α → Prop} (h : m ⦃ p ⦄) :
    m ⦃ r => m = ok r ∧ p r ⦄ := by
  obtain ⟨v, hv, hp⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp h
  exact Keystore2Verify.SpecStyle.spec_of_ok hv ⟨hv, hp⟩

/-! ## Logging adapters -/

/-- Step adapter for `log::Level <= log::LevelFilter` under `LogLevelPartialCmpSpec`. -/
@[step]
theorem le_level_spec (h : LogLevelPartialCmpSpec) (x : log.Level) (y : log.LevelFilter) :
    core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter x y
      ⦃ _ => True ⦄ := by
  obtain ⟨c, hc⟩ := h x y
  simp only [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
    core.cmp.PartialOrd.le_body, hc, bind_tc_ok, WP.spec_ok]

/-- Step adapter for `log::max_level` under `LogMaxLevelSpec`. -/
@[step]
theorem max_level_spec (h : LogMaxLevelSpec) : log.max_level ⦃ _ => True ⦄ := by
  obtain ⟨l, hl⟩ := h
  rw [hl, WP.spec_ok]
  trivial

/-- Step adapter for `log::__private_api::loc` under `LogLocSpec`. -/
@[step]
theorem loc_spec (h : LogLocSpec) : log.__private_api.loc ⦃ _ => True ⦄ := by
  obtain ⟨l, hl⟩ := h
  rw [hl, WP.spec_ok]
  trivial

/-- Step adapter for `log::__private_api::log` under `LogPrivateApiLogSpec`. -/
@[step]
theorem private_log_spec (h : LogPrivateApiLogSpec)
    (l : log.__private_api.GlobalLogger) (a : core.fmt.Arguments) (lv : log.Level)
    (t : Str × Str × core.panic.location.Location) :
    log.__private_api.log Tuple.Insts.Log__private_apiSealedKVs
      log.__private_api.GlobalLogger.Insts.LogLog l a lv t () ⦃ _ => True ⦄ := by
  rw [h, WP.spec_ok]
  trivial

/-! ## Formatting and `must_use` adapters -/

/-- Step adapter for `core::fmt::Arguments::new`. -/
@[step]
theorem arguments_new_spec {N M : Std.Usize} (a : Std.Array Std.U8 N)
    (b : Std.Array core.fmt.rt.Argument M) :
    core.fmt.Arguments.new a b ⦃ _ => True ⦄ := by
  unfold core.fmt.Arguments.new
  step*

/-- Step adapter for `core::fmt::Arguments::from_str`. -/
@[step]
theorem arguments_from_str_spec (s : Str) :
    core.fmt.Arguments.from_str s ⦃ _ => True ⦄ := by
  unfold core.fmt.Arguments.from_str
  step*

/-- Step adapter for `core::fmt::rt::Argument::new_debug`. -/
@[step]
theorem new_debug_spec {T : Type _} (i : core.fmt.Debug T) (x : T) :
    core.fmt.rt.Argument.new_debug i x ⦃ _ => True ⦄ := by
  unfold core.fmt.rt.Argument.new_debug
  step*

/-- Step adapter for `core::fmt::rt::Argument::new_display`. -/
@[step]
theorem new_display_spec {T : Type _} (i : core.fmt.Display T) (x : T) :
    core.fmt.rt.Argument.new_display i x ⦃ _ => True ⦄ := by
  unfold core.fmt.rt.Argument.new_display
  step*

/-- Step adapter for `core::fmt::rt::Argument::new_lower_hex`. -/
@[step]
theorem new_lower_hex_spec {T : Type _} (i : core.fmt.LowerHex T) (x : T) :
    core.fmt.rt.Argument.new_lower_hex i x ⦃ _ => True ⦄ := by
  unfold core.fmt.rt.Argument.new_lower_hex
  step*

/-- Step adapter for `core::fmt::Arguments::from_str_nonconst` under
`CoreFmtArgumentsFromStrNonconstSpec`. -/
@[step]
theorem from_str_nonconst_spec (h : CoreFmtArgumentsFromStrNonconstSpec) (s : Str) :
    core.fmt.Arguments.from_str_nonconst s ⦃ _ => True ⦄ := by
  obtain ⟨a, ha⟩ := h s
  rw [ha, WP.spec_ok]
  trivial

/-- Step adapter for `alloc::fmt::format` under `AllocFmtFormatSpec`. -/
@[step]
theorem format_spec (h : AllocFmtFormatSpec) (a : core.fmt.Arguments) :
    alloc.fmt.format a ⦃ _ => True ⦄ := by
  obtain ⟨s, hs⟩ := h a
  rw [hs, WP.spec_ok]
  trivial

/-- Step adapter for `core::hint::must_use`. -/
@[step]
theorem must_use_spec {T : Type _} (x : T) :
    core.hint.must_use x ⦃ (r : T) => r = x ⦄ := by
  unfold core.hint.must_use
  step*

/-- Step adapter for `anyhow::__private::must_use` under `AnyhowMustUseSpec`. -/
@[step]
theorem anyhow_must_use_spec (h : ExternalsMore.AnyhowMustUseSpec) (e : anyhow.Error) :
    anyhow.__private.must_use e ⦃ (r : anyhow.Error) => r = e ⦄ := by
  rw [h e, WP.spec_ok]

/-! ## String and deref adapters -/

private theorem byteArray_toList_eq_data_toList (b : ByteArray) : b.toList = b.data.toList := by
  have hloop : ∀ (k i : Nat), b.size - i = k → ∀ (acc : List UInt8),
      ByteArray.toList.loop b i acc = acc.reverse ++ b.data.toList.drop i := by
    intro k
    induction k with
    | zero =>
      intro i hi acc
      unfold ByteArray.toList.loop
      have hge : ¬ i < b.size := by omega
      have hle : b.data.toList.length ≤ i := by
        have hs : b.size = b.data.toList.length := rfl
        omega
      simp only [hge, ↓reduceIte, List.drop_eq_nil_of_le hle, List.append_nil]
    | succ k ih =>
      intro i hi acc
      unfold ByteArray.toList.loop
      have hlt : i < b.size := by omega
      have hlen : i < b.data.toList.length := hlt
      simp only [hlt, ↓reduceIte]
      rw [ih (i + 1) (by omega) (b.get! i :: acc)]
      have hget : b.get! i = b.data.toList[i] := by
        simp only [ByteArray.get!, getElem!_pos b.data i hlt, Array.getElem_toList]
      rw [hget, List.reverse_cons, List.append_assoc, List.singleton_append,
        ← List.cons_getElem_drop_succ (h := hlen)]
  simpa [ByteArray.toList] using hloop b.size 0 (Nat.sub_zero _) []

/-- `toStr s` holds the UTF-8 bytes `ExternalsMore.utf8Bytes s`. -/
theorem toStr_val_eq_utf8Bytes (s : String)
    (h : s.toByteArray.size ≤ Std.U32.max := by rw [Std.U32.max_eq]; decide +kernel) :
    (toStr s h).val = ExternalsMore.utf8Bytes s := by
  unfold toStr ExternalsMore.utf8Bytes
  rw [Slice.from_val, byteArray_toList_eq_data_toList]
  rfl

/-- Step adapter for `String::deref` under `StringDerefSpec`. -/
@[step]
theorem string_deref_spec (h : ExternalsMore.StringDerefSpec) (s : String)
    (hlen : (ExternalsMore.utf8Bytes s).length ≤ Std.Usize.max) :
    alloc.string.String.Insts.CoreOpsDerefDerefStr.deref s
      ⦃ (t : Str) => t.val = ExternalsMore.utf8Bytes s ⦄ := by
  obtain ⟨t, ht, htv⟩ := h s hlen
  exact Keystore2Verify.SpecStyle.spec_of_ok ht htv

/-- Explicit helper for `str::to_owned` under `StrToOwnedSpec` on an arbitrary `Str`. -/
theorem str_to_owned_spec (h : ExternalsMore.StrToOwnedSpec) (t : Str) (s : String)
    (hs : ExternalsMore.utf8Bytes s = t.val) :
    Str.Insts.AllocBorrowToOwnedString.to_owned t ⦃ (r : String) => r = s ⦄ := by
  rw [h t s hs, WP.spec_ok]

/-- Step adapter for `str::to_owned` on a string literal `toStr s` under `StrToOwnedSpec`. -/
@[step]
theorem str_to_owned_toStr_spec (h : ExternalsMore.StrToOwnedSpec) (s : String)
    (hs : s.toByteArray.size ≤ Std.U32.max) :
    Str.Insts.AllocBorrowToOwnedString.to_owned (toStr s hs) ⦃ (r : String) => r = s ⦄ :=
  str_to_owned_spec h (toStr s hs) s (toStr_val_eq_utf8Bytes s hs).symm

/-- Explicit helper for `String::push_str` under `StringPushStrSpec` on an arbitrary `Str`. -/
theorem string_push_str_spec (h : ExternalsMore.StringPushStrSpec) (a s : String) (t : Str)
    (hs : ExternalsMore.utf8Bytes s = t.val) :
    alloc.string.String.push_str a t ⦃ (r : String) => r = a ++ s ⦄ := by
  rw [h a s t hs, WP.spec_ok]

/-- Step adapter for `String::push_str` with a string literal `toStr s` under
`StringPushStrSpec`. -/
@[step]
theorem string_push_str_toStr_spec (h : ExternalsMore.StringPushStrSpec) (a s : String)
    (hs : s.toByteArray.size ≤ Std.U32.max) :
    alloc.string.String.push_str a (toStr s hs) ⦃ (r : String) => r = a ++ s ⦄ :=
  string_push_str_spec h a s (toStr s hs) (toStr_val_eq_utf8Bytes s hs).symm

/-- Explicit helper for `ToString::to_string` on `&str` under `ToStringSpec`. -/
theorem to_string_str_spec (h : ExternalsMore.ToStringSpec) (t : Str) (s : String)
    (hs : ExternalsMore.utf8Bytes s = t.val) :
    alloc.string.ToString.Blanket.to_string Str.Insts.CoreFmtDisplay t
      ⦃ (r : String) => r = s ⦄ := by
  rw [h.1 t s hs, WP.spec_ok]

/-- Step adapter for `ToString::to_string` on a string literal `toStr s` under `ToStringSpec`. -/
@[step]
theorem to_string_toStr_spec (h : ExternalsMore.ToStringSpec) (s : String)
    (hs : s.toByteArray.size ≤ Std.U32.max) :
    alloc.string.ToString.Blanket.to_string Str.Insts.CoreFmtDisplay (toStr s hs)
      ⦃ (r : String) => r = s ⦄ :=
  to_string_str_spec h (toStr s hs) s (toStr_val_eq_utf8Bytes s hs).symm

/-- Step adapter for `ToString::to_string` on `i32` under `ToStringSpec`. -/
@[step]
theorem to_string_i32_spec (h : ExternalsMore.ToStringSpec) (x : Std.I32) :
    alloc.string.ToString.Blanket.to_string I32.Insts.CoreFmtDisplay x
      ⦃ (r : String) => r = ExternalsMore.decimal x.val ⦄ := by
  rw [h.2.1 x, WP.spec_ok]

/-- Step adapter for `ToString::to_string` on `i64` under `ToStringSpec`. -/
@[step]
theorem to_string_i64_spec (h : ExternalsMore.ToStringSpec) (x : Std.I64) :
    alloc.string.ToString.Blanket.to_string I64.Insts.CoreFmtDisplay x
      ⦃ (r : String) => r = ExternalsMore.decimal x.val ⦄ := by
  rw [h.2.2.1 x, WP.spec_ok]

/-- Step adapter for `ToString::to_string` on `u32` under `ToStringSpec`. -/
@[step]
theorem to_string_u32_spec (h : ExternalsMore.ToStringSpec) (x : Std.U32) :
    alloc.string.ToString.Blanket.to_string U32.Insts.CoreFmtDisplay x
      ⦃ (r : String) => r = ExternalsMore.decimal x.val ⦄ := by
  rw [h.2.2.2 x, WP.spec_ok]

/-- Step adapter for `rusqlite::Transaction::deref` under `TxDerefSpec`. -/
@[step]
theorem tx_deref_spec {conn : rusqlite.transaction.Transaction → rusqlite.Connection}
    (h : ExternalsMore.TxDerefSpec conn) (tx : rusqlite.transaction.Transaction) :
    rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref tx
      ⦃ (c : rusqlite.Connection) => c = conn tx ⦄ := by
  rw [h tx, WP.spec_ok]

/-! ## Slice, numeric, container, and clone adapters -/

/-- Step adapter for `<[u8]>::first` under `CoreSliceFirstSpec`. -/
@[step]
theorem slice_first_spec (h : CoreSliceFirstSpec) (s : Slice Std.U8) :
    core.slice.Slice.first s ⦃ (r : Option Std.U8) => r = s.val.head? ⦄ := by
  rw [h s, WP.spec_ok]

/-- Step adapter for `Vec<u8>::truncate` under `AllocVecTruncateSpec`. -/
@[step]
theorem vec_truncate_spec (h : AllocVecTruncateSpec) (v : alloc.vec.Vec Std.U8) (n : Std.Usize) :
    alloc.vec.Vec.truncate alloc.alloc.Global v n
      ⦃ (w : alloc.vec.Vec Std.U8) => w.val = v.val.take n.val ⦄ := by
  obtain ⟨w, hw, hval⟩ := h v n
  exact Keystore2Verify.SpecStyle.spec_of_ok hw hval

/-- Step adapter for `<&[u8]>::ne` against `Vec<u8>` under `Shared0SliceNeSpec`. -/
@[step]
theorem slice_vec_ne_spec (h : Shared0SliceNeSpec) (s : Slice Std.U8) (v : alloc.vec.Vec Std.U8) :
    Shared0Slice.Insts.CoreCmpPartialEqVec.ne alloc.alloc.Global core.cmp.PartialEqU8 s v
      ⦃ (b : Bool) => b = true ↔ s.val ≠ v.val ⦄ := by
  obtain ⟨b, hb, hiff⟩ := h s v
  exact Keystore2Verify.SpecStyle.spec_of_ok hb hiff

/-- Step adapter for `core::mem::size_of` under `SizeOfSpec`. -/
@[step]
theorem size_of_spec {T : Type} {bytes : Nat} (h : SizeOfSpec T bytes) :
    core.mem.size_of T ⦃ (n : Std.Usize) => n.val = bytes ⦄ := by
  obtain ⟨n, hn, hval⟩ := h
  exact Keystore2Verify.SpecStyle.spec_of_ok hn hval

/-- Step adapter for `u32::from_ne_bytes` under `CoreNumU32FromNeBytesSpec`. -/
@[step]
theorem u32_from_ne_bytes_spec (h : CoreNumU32FromNeBytesSpec) (b : Array Std.U8 4#usize) :
    core.num.U32.from_ne_bytes b ⦃ (x : Std.U32) => x.bv = BitVec.ofNat 32 (leNat b.val) ⦄ := by
  obtain ⟨x, hx, hbv⟩ := h b
  exact Keystore2Verify.SpecStyle.spec_of_ok hx hbv

/-- Step adapter for `i32::from_ne_bytes` under `CoreNumI32FromNeBytesSpec`. -/
@[step]
theorem i32_from_ne_bytes_spec (h : CoreNumI32FromNeBytesSpec) (b : Array Std.U8 4#usize) :
    core.num.I32.from_ne_bytes b ⦃ (x : Std.I32) => x.bv = BitVec.ofNat 32 (leNat b.val) ⦄ := by
  obtain ⟨x, hx, hbv⟩ := h b
  exact Keystore2Verify.SpecStyle.spec_of_ok hx hbv

/-- Step adapter for `i64::from_ne_bytes` under `CoreNumI64FromNeBytesSpec`. -/
@[step]
theorem i64_from_ne_bytes_spec (h : CoreNumI64FromNeBytesSpec) (b : Array Std.U8 8#usize) :
    core.num.I64.from_ne_bytes b ⦃ (x : Std.I64) => x.bv = BitVec.ofNat 64 (leNat b.val) ⦄ := by
  obtain ⟨x, hx, hbv⟩ := h b
  exact Keystore2Verify.SpecStyle.spec_of_ok hx hbv

/-- Step adapter for `Mutex::new` under `MutexNewSpec`. -/
@[step]
theorem mutex_new_spec {T : Type} {inner : std.sync.poison.mutex.Mutex T → T}
    (h : ExternalsMore.MutexNewSpec T inner) (v : T) :
    std.sync.poison.mutex.Mutex.new v
      ⦃ (m : std.sync.poison.mutex.Mutex T) => inner m = v ⦄ := by
  obtain ⟨m, hm, hi⟩ := h.2 v
  exact Keystore2Verify.SpecStyle.spec_of_ok hm hi

/-- Step adapter for `Arc::new` under `ArcNewSpec`. -/
@[step]
theorem arc_new_spec {T : Type} {inner : alloc.sync.Arc T → T}
    (h : ExternalsMore.ArcNewSpec T inner) (v : T) :
    alloc.sync.Arc.new v ⦃ (a : alloc.sync.Arc T) => inner a = v ⦄ := by
  obtain ⟨a, ha, hi⟩ := h.2 v
  exact Keystore2Verify.SpecStyle.spec_of_ok ha hi

/-- Step adapter for `Duration::from_secs` under `DurationFromSecsSpec`. -/
@[step]
theorem duration_from_secs_spec {dnanos : core.time.Duration → Nat}
    (h : ExternalsMore.DurationFromSecsSpec dnanos) (s : Std.U64) :
    core.time.Duration.from_secs s
      ⦃ (d : core.time.Duration) => dnanos d = s.val * 1000000000 ⦄ := by
  obtain ⟨d, hd, hns⟩ := h s
  exact Keystore2Verify.SpecStyle.spec_of_ok hd hns

open android_hardware_security_keymint.aidl.android.hardware.security.keymint in
/-- Step adapter for `HardwareAuthToken::clone` under `HardwareAuthTokenCloneSpec`. -/
@[step]
theorem hardware_auth_token_clone_spec (h : ExternalsMore.HardwareAuthTokenCloneSpec)
    (t : HardwareAuthToken.HardwareAuthToken) :
    HardwareAuthToken.HardwareAuthToken.Insts.CoreCloneClone.clone t ⦃ r => r = t ⦄ := by
  rw [h t, WP.spec_ok]

open android_hardware_security_secureclock.aidl.android.hardware.security.secureclock in
/-- Step adapter for `Option<TimeStampToken>::clone` under `OptionTimeStampCloneSpec`. -/
@[step]
theorem option_timestamp_clone_spec (h : ExternalsMore.OptionTimeStampCloneSpec)
    (x : Option TimeStampToken.TimeStampToken) :
    core.option.Option.Insts.CoreCloneClone.clone
      TimeStampToken.TimeStampToken.Insts.CoreCloneClone x ⦃ r => r = x ⦄ := by
  rw [h x, WP.spec_ok]

/-- Step adapter for `Option<Vec<u8>>::clone` under `OptionBytesCloneSpec`. -/
@[step]
theorem option_bytes_clone_spec (h : ExternalsMore.OptionBytesCloneSpec)
    (x : Option (alloc.vec.Vec Std.U8)) :
    core.option.Option.Insts.CoreCloneClone.clone
      (core.clone.CloneallocvecVec core.clone.CloneU8) x ⦃ r => r = x ⦄ := by
  rw [h x, WP.spec_ok]

/-- Step adapter for `rustutils::android::users::AID_USER_OFFSET` under `AidUserOffsetSpec`. -/
@[step]
theorem aid_user_offset_spec (h : ExternalsMore.AidUserOffsetSpec) :
    rustutils.android.users.AID_USER_OFFSET ⦃ (r : Std.U32) => r = 100000#u32 ⦄ := by
  rw [h, WP.spec_ok]

/-! ## Result, Try, and Context adapters -/

/-- Step adapter for `core::ops::Try::branch` on `Result::Ok`. -/
theorem result_branch_ok_spec {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E)
      ⦃ (cf : core.ops.control_flow.ControlFlow (core.result.Result Never E) T) =>
        cf = .Continue v ⦄ := by
  simp only [core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok]

/-- Step adapter for `core::ops::Try::branch` on `Result::Err`. -/
theorem result_branch_err_spec {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E)
      ⦃ (cf : core.ops.control_flow.ControlFlow (core.result.Result Never E) T) =>
        cf = .Break (.Err e) ⦄ := by
  simp only [core.result.Result.Insts.CoreOpsTry.branch, WP.spec_ok]

/-- Step adapter for `Result::from_residual` with `FromSame` on `Result::Err e`. -/
theorem from_residual_same_err_spec {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame E) (.Err e)
      ⦃ (r : core.result.Result T E) => r = .Err e ⦄ := by
  simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]

/-- Step adapter for `Result::from_residual` with `FromSame` on any residual
`r : Result Never E`. -/
theorem from_residual_same_spec {T E : Type} (r : core.result.Result Never E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame E) r
      ⦃ (res : core.result.Result T E) =>
        match r with
        | .Ok x => nomatch x
        | .Err e => res = .Err e ⦄ := by
  cases r with
  | Ok x => nomatch x
  | Err e => exact from_residual_same_err_spec e

/-- Step adapter for an `anyhow::Context::context` wrapper satisfying `CtxKeeps` on `Err x`. -/
theorem ctx_err_spec {T C : Type}
    {ctx : core.result.Result T anyhow.Error → C → Result (core.result.Result T anyhow.Error)}
    {root : anyhow.Error → ErrRoot} {x : anyhow.Error}
    (h : Keystore2Verify.SpecStyle.CtxKeeps ctx root (.Err x)) (c : C) :
    ctx (.Err x) c
      ⦃ (r1 : core.result.Result T anyhow.Error) =>
        ctx (.Err x) c = ok r1 ∧ ∃ e, r1 = .Err e ∧ root e = root x ⦄ := by
  obtain ⟨e, he, hr⟩ := h c
  exact Keystore2Verify.SpecStyle.spec_of_ok he ⟨he, e, rfl, hr⟩

/-- Step adapter for `Result::context` on `Ok v` under `AnyWalkedCtxSpec`. -/
theorem any_ctx_ok_spec {walks : anyhow.Error → Prop} {root : anyhow.Error → ErrRoot}
    {α : Type} (hctx : ExternalsMore.AnyWalkedCtxSpec walks root α) (v : α) (s : String) :
    core.result.Result.Insts.AnyhowContext.context
      anyhow.Error.Insts.AnyhowContextExtStdError
      alloc.string.String.Insts.CoreFmtDisplay (.Ok v) s
      ⦃ (r : core.result.Result α anyhow.Error) => r = .Ok v ⦄ :=
  Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hctx.1 (Or.inl rfl) v s)

/-- Step adapter for `Result::context` on `Err e` under `AnyWalkedCtxSpec`. -/
theorem any_ctx_err_spec {walks : anyhow.Error → Prop} {root : anyhow.Error → ErrRoot}
    {α : Type} (hctx : ExternalsMore.AnyWalkedCtxSpec walks root α) (e : anyhow.Error) (s : String)
    (hw : walks e) :
    core.result.Result.Insts.AnyhowContext.context
      anyhow.Error.Insts.AnyhowContextExtStdError
      alloc.string.String.Insts.CoreFmtDisplay (.Err e) s
      ⦃ (r : core.result.Result α anyhow.Error) =>
        ∃ e', r = .Err e' ∧ root e' = root e ⦄ := by
  obtain ⟨e', he', hroot⟩ := hctx.2 e s hw
  exact Keystore2Verify.SpecStyle.spec_of_ok he' ⟨e', rfl, hroot⟩

/-- Step adapter for `Result::context` on `Err e` preserving both `root` and `detail`. -/
theorem any_ctx_err_detail_spec {walks : anyhow.Error → Prop}
    {root : anyhow.Error → ErrRoot} {detail : anyhow.Error → ExternalsMore.ErrDetail} {α : Type}
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root α)
    (hdctx : Keystore2Verify.LegacyBlob.AnyDetailCtxSpec walks detail α)
    (e : anyhow.Error) (s : String) (hw : walks e) :
    core.result.Result.Insts.AnyhowContext.context
      anyhow.Error.Insts.AnyhowContextExtStdError
      alloc.string.String.Insts.CoreFmtDisplay (.Err e) s
      ⦃ (r : core.result.Result α anyhow.Error) =>
        ∃ e', r = .Err e' ∧ root e' = root e ∧ detail e' = detail e ⦄ := by
  obtain ⟨e', he', hroot⟩ := hctx.2 e s hw
  obtain ⟨e'', he'', hdet⟩ := hdctx.2 e s hw
  have heq : core.result.Result.Err e' = core.result.Result.Err e'' :=
    Result.ok_injective (he'.symm.trans he'')
  injection heq with heq
  subst heq
  exact Keystore2Verify.SpecStyle.spec_of_ok he' ⟨e', rfl, hroot, hdet⟩

/-- Step adapter for `Result::context` on `Err (e : keystore2::error::Error)` under
`KsErrCtxSpec`. -/
theorem ks_err_ctx_spec {root : anyhow.Error → ErrRoot} {α : Type}
    (hks : Keystore2Verify.LegacyBlob.KsErrCtxSpec root α) (e : error.Error) (s : String) :
    core.result.Result.Insts.AnyhowContext.context
      (anyhow.context.ext.StdError.Blanket error.Error.Insts.CoreErrorError)
      alloc.string.String.Insts.CoreFmtDisplay (.Err e) s
      ⦃ (r : core.result.Result α anyhow.Error) =>
        ∃ e', r = .Err e' ∧ root e' = ErrRoot.ks e ⦄ := by
  obtain ⟨e', he', hroot⟩ := hks.2 e s
  exact Keystore2Verify.SpecStyle.spec_of_ok he' ⟨e', rfl, hroot⟩

/-- Step adapter for `PathBuf::deref` under `PathSpecs`. -/
theorem pathbuf_deref_spec {pview : std.path.Path → List Std.U8}
    {view : std.path.PathBuf → List Std.U8} (hps : Keystore2Verify.LegacyBlob.PathSpecs pview view)
    (path : std.path.PathBuf) :
    std.path.PathBuf.Insts.CoreOpsDerefDerefPath.deref path
      ⦃ (p : std.path.Path) => pview p = view path ⦄ := by
  obtain ⟨p, hp, hvp⟩ := hps.2.2.2.1 path
  exact Keystore2Verify.SpecStyle.spec_of_ok hp hvp

/-- Shared first-attempt proof for `with_retry_interrupted` when the first call returns a final
(non-`Interrupted`) result `r`, for a closure type in `DropSafe` (idealisation I1). -/
theorem retry_first_attempt_spec {F T : Type}
    (inst : Keystore2Verify.LegacyBlob.RetryFn F T) (hds : ExternalsMore.DropSafe F) (f : F)
    (r : core.result.Result T Keystore2Verify.LegacyBlob.IoError) (h : inst.call f () = ok r)
    (hk : ∀ e, r = .Err e →
      ∃ k, Keystore2Verify.LegacyBlob.ioErrorKind e = ok k ∧
        k ≠ Keystore2Verify.LegacyBlob.ioInterrupted) :
    legacy_blob.LegacyBlobLoader.with_retry_interrupted inst f
      ⦃ (result : core.result.Result T core.io.error.Error) => result = r ⦄ := by
  have _ := hds
  unfold legacy_blob.LegacyBlobLoader.with_retry_interrupted
    legacy_blob.LegacyBlobLoader.with_retry_interrupted_loop
  rw [loop]
  unfold legacy_blob.LegacyBlobLoader.with_retry_interrupted_loop.body
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h as ⟨r', hr'⟩
  subst hr'
  cases r' with
  | Ok v => step*
  | Err e =>
    obtain ⟨k, hek, hne⟩ := hk e rfl
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hek as ⟨ek, hek'⟩
    subst hek'
    cases ek <;> first
      | exact absurd rfl hne
      | step*

/-- Step adapter for `with_retry_interrupted` when the first attempt returns (`CallReturns`),
for a closure type in `DropSafe` (idealisation I1). -/
theorem retry_callReturns_spec {F T : Type}
    (inst : Keystore2Verify.LegacyBlob.RetryFn F T) (hds : ExternalsMore.DropSafe F) (f : F)
    (h : Keystore2Verify.LegacyBlob.CallReturns (inst.call f ())) :
    legacy_blob.LegacyBlobLoader.with_retry_interrupted inst f ⦃ _ => True ⦄ := by
  rcases h with ⟨v, hv⟩ | ⟨e, k, hv, hk, hne⟩
  · exact WP.spec_mono
      (retry_first_attempt_spec inst hds f (.Ok v) hv (fun _ he => by cases he))
      (fun _ _ => trivial)
  · exact WP.spec_mono
      (retry_first_attempt_spec inst hds f (.Err e) hv
        (fun e' he' => by cases he'; exact ⟨k, hk, hne⟩))
      (fun _ _ => trivial)

/-- Step adapter for `Result::with_context` on `Ok v` under `MetadataContextKeepsOk`. -/
theorem with_context_ok_spec {T : Type} {inst : rusqlite.types.from_sql.FromSql T}
    {field : Keystore2Verify.Database.MetadataMessage} {data : database.utils.SqlField} {v : T}
    (hok : Keystore2Verify.Database.MetadataContextKeepsOk inst field data)
    (hget : database.utils.SqlField.get inst data = ok (.Ok v)) :
    core.result.Result.Insts.AnyhowContext.with_context
      (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
      alloc.string.String.Insts.CoreFmtDisplay field.inst (.Ok v) ()
      ⦃ (r : core.result.Result T anyhow.Error) => r = .Ok v ⦄ :=
  Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hok v hget)

/-- Step adapter for `Result::with_context` on `Err e0` under `RusqliteWithContextAssumption`. -/
theorem with_context_err_spec {T : Type} {walksSql : rusqlite.error.Error → Prop}
    {rootSql : rusqlite.error.Error → ErrRoot} {root : anyhow.Error → ErrRoot}
    {field : Keystore2Verify.Database.MetadataMessage} {e0 : rusqlite.error.Error}
    (hctx : Keystore2Verify.Database.RusqliteWithContextAssumption (T := T)
      walksSql rootSql root field)
    (hw0 : walksSql e0) (hmsg : field.inst.call_once () () ⦃ _ => True ⦄) :
    core.result.Result.Insts.AnyhowContext.with_context
      (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
      alloc.string.String.Insts.CoreFmtDisplay field.inst (.Err e0) ()
      ⦃ (r : core.result.Result T anyhow.Error) =>
        ∃ e, r = .Err e ∧ root e = rootSql e0 ⦄ := by
  obtain ⟨s, hs, _⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hmsg
  obtain ⟨e, he, hroot⟩ := hctx.2 e0 s hw0 hs
  exact Keystore2Verify.SpecStyle.spec_of_ok he ⟨e, rfl, hroot⟩

end Keystore2Verify.StepAdapters
