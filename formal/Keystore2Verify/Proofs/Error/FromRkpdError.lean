import Keystore2Verify.Specs.Defs.Error

/-!
# Spec theorem for `keystore2::error::Error::from` (`rkpd_client::Error`)

`From<rkpd_client::Error> for Error` maps a failure of the remote key provisioning daemon (RKPD) to
a keystore2 `Error`: the `OUT_OF_KEYS_*` and `BACKEND_BUSY` response codes that clients act on,
`SYSTEM_ERROR` for a failure to store or a timeout, and a `BinderTransaction` error that keeps its
status.

Source: "keystore2/src/error.rs"
-/

namespace keystore2.error.Error.Insts.CoreConvertFromError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals

/-- **Spec theorem for `keystore2::error::{impl core::convert::From<rkpd_client::Error> for keystore2::error::Error}::from`**

conditional: `Error::from` maps `RequestCancelled`, `GetRegistrationFailed` and
`RetryableTimeout` to `Rc OUT_OF_KEYS_TRANSIENT_ERROR`, the code 25. It maps `GetKeyFailed e` by
the code `e`: `ERROR_UNKNOWN` (1) to `Rc OUT_OF_KEYS_TRANSIENT_ERROR` (25), `ERROR_PERMANENT` (5)
to `Rc OUT_OF_KEYS_PERMANENT_ERROR` (26), `ERROR_PENDING_INTERNET_CONNECTIVITY` (3) to
`Rc OUT_OF_KEYS_PENDING_INTERNET_CONNECTIVITY` (24), `ERROR_REQUIRES_SECURITY_PATCH` (2) to
`Rc OUT_OF_KEYS_REQUIRES_SYSTEM_UPGRADE` (23), and any other code to
`Rc OUT_OF_KEYS_TRANSIENT_ERROR` (25); in the Rust source this last path also logs the code at
`Error` level, only when the level `Error` passes both the static maximum level
(`STATIC_MAX_LEVEL`) and the runtime maximum level that `log::max_level` returns. It maps
`StoreUpgradedKeyFailed` and `Timeout` to `Rc SYSTEM_ERROR`, the code 4, `BinderTransaction s` to
the `BinderTransaction` variant of `Error` with the same status, and `TooManyConcurrentOperations`
to `Rc BACKEND_BUSY`, the code 18.
Hypotheses: only on the paths that return an `OUT_OF_KEYS_*` or `BACKEND_BUSY` code (every variant
other than `StoreUpgradedKeyFailed`, `Timeout` and `BinderTransaction`): the assumption about the
`ResponseCode` constants (`KsResponseCodesSpec`, `h_codes`). `StoreUpgradedKeyFailed` and `Timeout`
return `Error::Rc(ResponseCode::SYSTEM_ERROR)`, whose constant the translation already defines as
`4#i32`, so these two paths do not need `h_codes`. Only for `GetKeyFailed` with a code other than
1, 2, 3 and 5: the assumption `LogLevelPartialCmpSpec` for the level comparisons. Only when, in
addition, `Error` passes `STATIC_MAX_LEVEL`: the assumption `LogMaxLevelSpec` for the read of the
runtime level. Only when, in addition, `Error` passes the level `lf` that this read returns: the
assumptions `LogLocSpec` and `LogPrivateApiLogSpec` for the logging call.
Intent: `From<rkpd_client::Error> for Error` (error.rs:122-153), the mapping of RKPD failures to the
`OUT_OF_KEYS_*` and `BACKEND_BUSY` codes of ResponseCode.aidl that clients act on. -/
@[step]
theorem from_spec (e : rkpd_client.Error)
    (h_codes : e = .RequestCancelled ∨ e = .GetRegistrationFailed ∨ e = .RetryableTimeout ∨
      e = .TooManyConcurrentOperations ∨ (∃ e1, e = .GetKeyFailed e1) →
      ExternalsMore.KsResponseCodesSpec)
    (h_log : ∀ e1, e = .GetKeyFailed e1 → e1 ≠ 1#i8 → e1 ≠ 2#i8 → e1 ≠ 3#i8 → e1 ≠ 5#i8 →
      LogLevelPartialCmpSpec ∧
      (core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
          log.Level.Error log.STATIC_MAX_LEVEL = ok true →
        LogMaxLevelSpec ∧
        ∀ lf, log.max_level = ok lf →
          core.cmp.PartialOrd.le.trait_default log.Level.Insts.CoreCmpPartialOrdLevelFilter
            log.Level.Error lf = ok true →
          LogLocSpec ∧ LogPrivateApiLogSpec)) :
    «from» e ⦃ (result : error.Error) =>
      (e = .RequestCancelled ∨ e = .GetRegistrationFailed ∨ e = .RetryableTimeout →
        result = .Rc 25#i32) ∧
      (∀ e1, e = .GetKeyFailed e1 →
        (e1 = 1#i8 → result = .Rc 25#i32) ∧
        (e1 = 5#i8 → result = .Rc 26#i32) ∧
        (e1 = 3#i8 → result = .Rc 24#i32) ∧
        (e1 = 2#i8 → result = .Rc 23#i32) ∧
        (e1 ≠ 1#i8 → e1 ≠ 2#i8 → e1 ≠ 3#i8 → e1 ≠ 5#i8 → result = .Rc 25#i32)) ∧
      (e = .StoreUpgradedKeyFailed ∨ e = .Timeout → result = .Rc 4#i32) ∧
      (∀ s, e = .BinderTransaction s → result = .BinderTransaction s) ∧
      (e = .TooManyConcurrentOperations → result = .Rc 18#i32) ⦄ := by
  unfold «from»
  cases e with
  | RequestCancelled =>
    have hc := h_codes (Or.inl rfl)
    rw [hc.2.2.2.2.2.1]; simp
  | GetRegistrationFailed =>
    have hc := h_codes (Or.inr (Or.inl rfl))
    rw [hc.2.2.2.2.2.1]; simp
  | RetryableTimeout =>
    have hc := h_codes (Or.inr (Or.inr (Or.inl rfl)))
    rw [hc.2.2.2.2.2.1]; simp
  | StoreUpgradedKeyFailed =>
    simp [android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.SYSTEM_ERROR]
  | Timeout =>
    simp [android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode.SYSTEM_ERROR]
  | BinderTransaction s =>
    simp
  | TooManyConcurrentOperations =>
    have hc := h_codes (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    rw [hc.2.1]; simp
  | GetKeyFailed e1 =>
    have hc := h_codes (Or.inr (Or.inr (Or.inr (Or.inr ⟨e1, rfl⟩))))
    dsimp only
    split
    · rw [hc.2.2.2.2.2.1]; simp; decide
    · rw [hc.2.2.2.2.2.2]; simp; decide
    · rw [hc.2.2.2.2.1]; simp; decide
    · rw [hc.2.2.2.1]; simp; decide
    · rename_i h1 h5 h3 h2
      have h1' : e1 ≠ 1#i8 := h1
      have h5' : e1 ≠ 5#i8 := h5
      have h3' : e1 ≠ 3#i8 := h3
      have h2' : e1 ≠ 2#i8 := h2
      obtain ⟨hcmp, hlog1⟩ := h_log e1 rfl h1' h2' h3' h5'
      have hle1 : ∃ b, core.cmp.PartialOrd.le.trait_default
          log.Level.Insts.CoreCmpPartialOrdLevelFilter log.Level.Error
          log.STATIC_MAX_LEVEL = ok b := by
        obtain ⟨o, ho⟩ := hcmp log.Level.Error log.STATIC_MAX_LEVEL
        simp only [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
          core.cmp.PartialOrd.le_body, ho, bind_tc_ok]
        exact ⟨_, rfl⟩
      obtain ⟨b, hb⟩ := hle1
      cases b with
      | false =>
        simp only [hb, bind_ok, Bool.false_eq_true, ↓reduceIte]
        rw [hc.2.2.2.2.2.1]
        simp [h1', h2', h3', h5']
      | true =>
        obtain ⟨⟨lf, hlf⟩, hlog2⟩ := hlog1 hb
        have hle2 : ∃ b1, core.cmp.PartialOrd.le.trait_default
            log.Level.Insts.CoreCmpPartialOrdLevelFilter log.Level.Error lf = ok b1 := by
          obtain ⟨o, ho⟩ := hcmp log.Level.Error lf
          simp only [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
            core.cmp.PartialOrd.le_body, ho, bind_tc_ok]
          exact ⟨_, rfl⟩
        obtain ⟨b1, hb1⟩ := hle2
        cases b1 with
        | false =>
          simp only [hb, bind_ok, ↓reduceIte, hlf, hb1, Bool.false_eq_true]
          rw [hc.2.2.2.2.2.1]
          simp [h1', h2', h3', h5']
        | true =>
          obtain ⟨⟨loc, hloc⟩, hlogp⟩ := hlog2 lf hlf hb1
          have hnd : ∀ {T : Type} (i : core.fmt.Debug T) (x : T),
              core.fmt.rt.Argument.new_debug i x = ok (id () : core.fmt.rt.Argument) :=
            fun _ _ => rfl
          have han : ∀ {N M : Usize} (x : Array U8 N) (y : Array core.fmt.rt.Argument M),
              core.fmt.Arguments.new x y = ok (id () : core.fmt.Arguments) :=
            fun _ _ => rfl
          simp only [hb, bind_ok, ↓reduceIte, hlf, hb1, hnd, han, hloc]
          rw [hlogp]
          simp only [bind_ok]
          rw [hc.2.2.2.2.2.1]
          simp [h1', h2', h3', h5']

end keystore2.error.Error.Insts.CoreConvertFromError
