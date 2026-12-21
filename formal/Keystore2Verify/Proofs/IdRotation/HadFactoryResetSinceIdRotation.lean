/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.IdRotation
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::id_rotation::IdRotationState::had_factory_reset_since_id_rotation`

`had_factory_reset_since_id_rotation` returns whether a factory reset has happened since the last
ID rotation. It reads the modification time of the timestamp file and compares it with the start of
the ID rotation period of the creation time. If the file is absent it creates the file and reports a
factory reset.

Source: "keystore2/src/id_rotation.rs"
-/

namespace keystore2.id_rotation.IdRotationState
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.IdRotation Keystore2Verify.SpecStyle
open Keystore2Verify.StepAdapters

private theorem id_rotation_period_spec {dnanos : core.time.Duration → Nat}
    (hfrom_secs : ExternalsMore.DurationFromSecsSpec dnanos) :
    id_rotation.ID_ROTATION_PERIOD ⦃ (dp : core.time.Duration) =>
      dnanos dp = 2592000000000000 ⦄ := by
  unfold id_rotation.ID_ROTATION_PERIOD
  step*

private theorem system_time_le_spec {nanos : std.time.SystemTime → Int}
    (hcmp : SystemTimePartialCmpSpec nanos) (a b : std.time.SystemTime) :
    core.cmp.PartialOrd.le.trait_default
      std.time.SystemTime.Insts.CoreCmpPartialOrdSystemTime a b
      ⦃ (r : Bool) => r = decide (nanos a ≤ nanos b) ⦄ := by
  unfold core.cmp.PartialOrd.le.trait_default core.cmp.PartialOrd.le.default
    core.cmp.PartialOrd.le_body
  have hc : std.time.SystemTime.Insts.CoreCmpPartialOrdSystemTime.partial_cmp a b
      ⦃ (o : Option Ordering) => o = some (compare (nanos a) (nanos b)) ⦄ :=
    spec_eq_iff_ok.mpr (hcmp a b)
  step as ⟨o, ho⟩
  subst ho
  cases hord : compare (nanos a) (nanos b) with
  | lt =>
    have hle : nanos a ≤ nanos b := le_of_lt (Int.compare_eq_lt.mp hord)
    step*
  | eq =>
    have hle : nanos a ≤ nanos b := le_of_eq (Int.compare_eq_eq.mp hord)
    step*
  | gt =>
    have hle : ¬ (nanos a ≤ nanos b) := not_le.mpr (Int.compare_eq_gt.mp hord)
    simp only [hle, decide_false]
    decide

private theorem open_err_arm_spec (root : anyhow.Error → ErrRoot)
    (rootIo : core.io.error.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (e0 : core.io.error.Error)
    (hioctx : IoCtxAssumption rootIo root Bool)
    (hfs : ExternalsMore.IoFromFs e0) (hroot_e0 : rootIo e0 = ErrRoot.other)
    (hfinal : ∀ e, TimestampOpenErrorContext e0 e → StringCtxKeeps (T := Bool) root (.Err e))
    (p : core.result.Result Bool anyhow.Error → Prop)
    (hp : ∀ e, root e = ErrRoot.other → p (.Err e)) :
    (do
      let a ← core.fmt.Arguments.from_str_nonconst
        (toStr "keystore2/src/id_rotation.rs:86: Failed to open timestamp file.")
      let s ← alloc.fmt.format a
      let s1 ← core.hint.must_use s
      let r1 ← core.result.Result.Insts.AnyhowContext.context
        (anyhow.context.ext.StdError.Blanket core.io.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay (core.result.Result.Err e0) s1
      let a1 ← core.fmt.Arguments.from_str_nonconst (toStr "keystore2/src/id_rotation.rs:89")
      let s2 ← alloc.fmt.format a1
      let s3 ← core.hint.must_use s2
      core.result.Result.Insts.AnyhowContext.context
        anyhow.Error.Insts.AnyhowContextExtStdError
        alloc.string.String.Insts.CoreFmtDisplay r1 s3) ⦃ p ⦄ := by
  step with spec_with_eq (from_str_nonconst_spec hstr _) as ⟨a, ha⟩
  step with spec_with_eq (format_spec hfmt a) as ⟨s, hs⟩
  step as ⟨s1, hs1⟩
  subst s1
  have hctx1 :
      core.result.Result.Insts.AnyhowContext.context
        (anyhow.context.ext.StdError.Blanket core.io.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay (T := Bool) (.Err e0) s
        ⦃ (r1 : core.result.Result Bool anyhow.Error) =>
          ∃ e1, r1 = .Err e1 ∧
            core.result.Result.Insts.AnyhowContext.context
              (anyhow.context.ext.StdError.Blanket core.io.error.Error.Insts.CoreErrorError)
              alloc.string.String.Insts.CoreFmtDisplay (T := Bool) (.Err e0) s = ok (.Err e1) ∧
            root e1 = rootIo e0 ⦄ := by
    obtain ⟨e1, he1, hroot1⟩ := hioctx.2 e0 s hfs
    exact spec_of_ok he1 ⟨e1, rfl, he1, hroot1⟩
  step as ⟨r1, e1, hr1, he1, hroot1⟩
  subst hr1
  have hopen_ctx : TimestampOpenErrorContext e0 e1 := ⟨a, s, ha, hs, he1⟩
  step*
  have hctx2 :
      core.result.Result.Insts.AnyhowContext.context
        anyhow.Error.Insts.AnyhowContextExtStdError
        alloc.string.String.Insts.CoreFmtDisplay (T := Bool) (.Err e1) s3
        ⦃ (r2 : core.result.Result Bool anyhow.Error) =>
          ∃ e2, r2 = .Err e2 ∧ root e2 = root e1 ⦄ := by
    obtain ⟨e2, he2, hroot2⟩ := hfinal e1 hopen_ctx s3
    exact spec_of_ok he2 ⟨e2, rfl, hroot2⟩
  step as ⟨r2, e2, hr2, hroot2⟩
  subst hr2
  exact hp e2 (by rw [hroot2, hroot1, hroot_e0])

/-- **Spec theorem for
`keystore2::id_rotation::{keystore2::id_rotation::IdRotationState}::
had_factory_reset_since_id_rotation`**

boundary(std::fs::metadata, std::fs::Metadata::modified, std::fs::File::create): the statement
pins the path `self.timestamp_path` of the stat and of the creation, and relates the result to the
outcomes of the stat (`md` or `e0`), of the modification time (`m` or `ie`) and of the creation
(`f` or `ce`), one read each (idealisation I3); the timestamp file, and the file that
`File::create` makes, are file-system state that the model does not represent (idealisation I9).
dropped effect: the created file `f` is closed when it drops at the end of the arm
(id_rotation.rs:83); the translation runs no destructor (idealisation I1).
conditional: if the stat returns metadata `md`, the creation time is at or after the epoch, the
index of its ID rotation period fits in a `u32` and `Metadata::modified md` returns `m`, the result
is `Ok b`, where `b` is `true` exactly when `m` is at or after the start of the ID rotation period
of the creation time: the epoch plus the period (2,592,000,000 ms, thirty days) times the creation
time in whole milliseconds divided by the period (`periodStart`). If the stat fails with the kind
`NotFound` and `File::create` succeeds, the result is `Ok true`: the function reports a factory
reset. Every other path is an error of class `other`: the creation time is before the epoch
(`duration_since` returns an error); the index of the period does not fit in a `u32` (the error is
converted from the `TryFromIntError`, with no context); the creation time is at or after the epoch
and the index fits, but the modification time of the metadata `md` is not available;
`File::create` fails after a `NotFound` stat; or the stat fails with another kind (this branch does
not call `File::create`).
Hypotheses: the stat returns, and each call or assumption is only assumed on the path that reaches
it. If the stat returns metadata: the assumption about `context` for a `SystemTimeError`, and
`UNIX_EPOCH` and `duration_since` return. If `duration_since` also returns a duration: the
assumptions about `UNIX_EPOCH`, `duration_since`, `as_millis`, `from_secs` and `u32::try_from`,
with the observations `nanos` of a time and `dnanos` of a duration in nanoseconds; if the index of
the period is above `u32::MAX`, its millisecond count fits in a `u128`, the result type of
`as_millis` (every Unix `SystemTime` has fewer than `2^73` milliseconds), and the assumption about
the conversion `From<TryFromIntError>` (`ErrorFromAssumption`); if it fits, the assumptions about
`Duration * u32`, `checked_add`, `Option::context` and `context` for an `io::Error`, and
`Metadata::modified md` returns; on `Ok m` the assumption about the order of `SystemTime` and the
final `context` keeps `Ok b` (`StringCtxKeeps`), on an error the premise `IoRootSpec rootIo`. If
the stat fails with `e0`: `io::Error::kind e0` returns; on `NotFound` the assumption about
`context` for an `io::Error` and `File::create` returns, with the final `context` keeping
`Ok true` on success and `IoRootSpec rootIo` on an error; on another kind the assumption about
`context` for an `io::Error`, `IoRootSpec rootIo`, and the final `context` keeps the root cause of
the error of id_rotation.rs:86 (`StringCtxKeeps`). `format` and `from_str_nonconst` do not fail.
Premise `IoRootSpec rootIo`: the `io::Error` of the stat, of `Metadata::modified` or of
`File::create` is returned by a `std::fs` call (`IoFromFs`, which the statement obtains from its
hypothesis about that call), so it has no source and its root cause is itself, of class `other`.
Intent: the doc comment of `had_factory_reset_since_id_rotation` (id_rotation.rs:52, "Returns true
iff a factory reset has occurred since the last ID rotation"), the comment on the temporal counter
at id_rotation.rs:59-62, id_rotation.rs:72 (`temporal_counter_value.try_into()?`: a period index
that does not fit in a `u32` is an error passed to the caller), the test `test_existing_timestamp`
(id_rotation.rs:132-170: `true` at the start of the period and within it, `false` once the creation
time is in the next period, `true` for a modification time in the future), the test
`test_timestamp_creation` (id_rotation.rs:113-129: with no timestamp file the function creates it
and reports a factory reset), and the Binder conversion at error.rs:277-288: an I/O failure from
the OS is not a keystore2 error and reaches the caller as `SYSTEM_ERROR`. -/
@[step]
theorem had_factory_reset_since_id_rotation_spec (root : anyhow.Error → ErrRoot)
    (rootIo : core.io.error.Error → ErrRoot)
    (nanos : std.time.SystemTime → Int) (dnanos : core.time.Duration → Nat)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (self : IdRotationState) (creation_datetime : std.time.SystemTime)
    (hstat : statTimestamp self ⦃ fun _ => True ⦄)
    (hepoch : ∀ md, statTimestamp self = ok (.Ok md) →
      SystemTimeCtxAssumption root core.time.Duration ∧
      std.time.SystemTime.UNIX_EPOCH ⦃ (st : std.time.SystemTime) =>
        std.time.SystemTime.duration_since creation_datetime st ⦃ fun _ => True ⦄ ⦄)
    (htime : ∀ md d, CreationDurationRead self creation_datetime md d →
      RotationTimeContract root rootIo nanos dnanos creation_datetime ∧
      (periodsSince (nanos creation_datetime) ≤ Std.U32.max →
        std.fs.Metadata.modified md ⦃ (r : core.result.Result std.time.SystemTime
            core.io.error.Error) =>
          match r with
          | .Ok m =>
              SystemTimePartialCmpSpec nanos ∧
              StringCtxKeeps root (.Ok (decide (periodStart (nanos creation_datetime) ≤ nanos m)))
          | .Err _ => ExternalsMore.IoRootSpec rootIo ⦄))
    (hkind : ∀ e0, statTimestamp self = ok (.Err e0) →
      core.io.error.Error.kind e0 ⦃ fun _ => True ⦄)
    (hcreate : ∀ e0, TimestampMissing self e0 →
      IoCtxAssumption rootIo root std.fs.File ∧
      createTimestamp self ⦃ (r : core.result.Result std.fs.File core.io.error.Error) =>
        match r with
        | .Ok _ => StringCtxKeeps root (.Ok true)
        | .Err _ => ExternalsMore.IoRootSpec rootIo ⦄)
    (hopen : ∀ e0, TimestampOpenError self e0 →
      IoCtxAssumption rootIo root Bool ∧ ExternalsMore.IoRootSpec rootIo ∧
      ∀ e, TimestampOpenErrorContext e0 e → StringCtxKeeps (T := Bool) root (.Err e)) :
    had_factory_reset_since_id_rotation self creation_datetime ⦃ (result :
        core.result.Result Bool anyhow.Error) =>
      match result with
      | .Ok b =>
          RotationTimeCompared nanos self creation_datetime b ∨
            (RotationTimestampCreated self ∧ b = true)
      | .Err e =>
          root e = ErrRoot.other ∧
          (RotationBeforeEpoch self creation_datetime ∨
            RotationPeriodOverflow nanos self creation_datetime ∨
            RotationModifiedTimeFailed nanos self creation_datetime ∨
            RotationTimestampCreateFailed self ∨ ∃ e0, TimestampOpenError self e0) ⦄ := by
  unfold had_factory_reset_since_id_rotation
  step with spec_with_eq hstat as ⟨rstat, hstat_eq⟩
  cases rstat with
  | Ok md =>
    obtain ⟨hstctx, hepoch'⟩ := hepoch md hstat_eq
    step with spec_with_eq hepoch' as ⟨st, hst_eq, hds_spec⟩
    step with spec_with_eq hds_spec as ⟨rds, hds_eq⟩
    step*
    cases rds with
    | Err se =>
      have hctx_err :
          core.result.Result.Insts.AnyhowContext.context
            (anyhow.context.ext.StdError.Blanket std.time.SystemTimeError.Insts.CoreErrorError)
            alloc.string.String.Insts.CoreFmtDisplay (T := core.time.Duration) (.Err se) s1
            ⦃ (r2 : core.result.Result core.time.Duration anyhow.Error) =>
              ∃ e, r2 = .Err e ∧ root e = ErrRoot.other ⦄ := by
        obtain ⟨e, he, hroot⟩ := hstctx.2 se s1
        exact spec_of_ok he ⟨e, rfl, hroot⟩
      step as ⟨r2, e, hr2, hroot⟩
      subst hr2
      step as ⟨cf, hcf⟩
      subst hcf
      step*
      · exact e
      · rfl
      · subst result_post
        exact ⟨hroot, Or.inl ⟨md, st, se, hstat_eq, hst_eq, hds_eq⟩⟩
    | Ok d =>
      have hctx_ok :
          core.result.Result.Insts.AnyhowContext.context
            (anyhow.context.ext.StdError.Blanket std.time.SystemTimeError.Insts.CoreErrorError)
            alloc.string.String.Insts.CoreFmtDisplay (.Ok d) s1
            ⦃ (r2 : core.result.Result core.time.Duration anyhow.Error) => r2 = .Ok d ⦄ :=
        spec_eq_iff_ok.mpr (hstctx.1 d s1)
      step as ⟨r2, hr2⟩
      subst hr2
      step as ⟨cf, hcf⟩
      subst hcf
      have hcdr : CreationDurationRead self creation_datetime md d := ⟨st, hstat_eq, hst_eq, hds_eq⟩
      obtain ⟨hrot, hmod_spec⟩ := htime md d hcdr
      obtain ⟨hux, hds_assump, has_millis, hfrom_secs, htry, hovf, hfit⟩ := hrot
      obtain ⟨st0, hst0_eq, hst0_nanos⟩ := hux
      rw [hst_eq] at hst0_eq
      obtain rfl := Result.ok_injective hst0_eq
      have hge0 : 0 ≤ nanos creation_datetime := by
        by_contra hlt
        obtain ⟨e, he⟩ := (hds_assump creation_datetime st).2 (by omega)
        rw [hds_eq] at he
        cases Result.ok_injective he
      obtain ⟨d0, hd0_eq, hd0_nanos⟩ := (hds_assump creation_datetime st).1 (by omega)
      rw [hds_eq] at hd0_eq
      obtain rfl := core.result.Result.Ok.inj (Result.ok_injective hd0_eq)
      have hd_nanos_eq : dnanos d = (nanos creation_datetime).toNat := by omega
      have hu32max : Std.U32.max = 2 ^ 32 - 1 := by scalar_tac
      have hu128max : Std.U128.max = 2 ^ 128 - 1 := by scalar_tac
      have hd_ms_le : dnanos d / 1000000 ≤ Std.U128.max := by
        by_cases hle : periodsSince (nanos creation_datetime) ≤ Std.U32.max
        · unfold periodsSince rotationPeriodMillis at hle
          rw [hu32max] at hle
          rw [hu128max]
          omega
        · have hgt : Std.U32.max < periodsSince (nanos creation_datetime) := by omega
          have h1 := (hovf hgt).1
          omega
      have has_millis_spec : ∀ (dur : core.time.Duration),
          dnanos dur / 1000000 ≤ Std.U128.max →
          core.time.Duration.as_millis dur ⦃ (ms : Std.U128) => ms.val = dnanos dur / 1000000 ⦄ :=
        fun dur hle => spec_iff_ok.mpr (has_millis dur hle)
      have hper_spec := id_rotation_period_spec hfrom_secs
      step as ⟨md_ms, hmd_ms_val⟩
      step as ⟨dp, hdp_nanos_val⟩
      step as ⟨mp, hmp_val⟩
      have hmp_val_eq : mp.val = rotationPeriodMillis := by
        unfold rotationPeriodMillis; omega
      step as ⟨q, hq_val⟩
      have hq_periods : q.val = periodsSince (nanos creation_datetime) := by
        unfold periodsSince
        rw [hq_val, hmd_ms_val, hmp_val_eq, hd_nanos_eq]
      by_cases hle : periodsSince (nanos creation_datetime) ≤ Std.U32.max
      · obtain ⟨hmul, hadd, hoptctx, hioctx⟩ := hfit hle
        have htry_ok :
            U32.Insts.CoreConvertTryFromU128TryFromIntError.try_from q
              ⦃ (r3 : core.result.Result Std.U32 core.num.error.TryFromIntError) =>
                ∃ u, r3 = .Ok u ∧ u.val = q.val ⦄ := by
          obtain ⟨u, hu_eq, hu_val⟩ := (htry q).1 (by omega)
          exact spec_of_ok hu_eq ⟨u, rfl, hu_val⟩
        step as ⟨r3, u, hr3, hu_val⟩
        subst hr3
        step as ⟨cf1, hcf1⟩
        subst hcf1
        have hmul_le : dnanos dp * u.val ≤ ExternalsMore.durationNanosMax := by
          unfold ExternalsMore.durationNanosMax
          rw [hdp_nanos_val]
          rw [hu32max] at hle
          omega
        have hmul_spec :
            core.time.Duration.Insts.CoreOpsArithMulU32Duration.mul dp u
              ⦃ (d1 : core.time.Duration) => dnanos d1 = dnanos dp * u.val ⦄ :=
          spec_iff_ok.mpr ((hmul dp u).1 hmul_le)
        step as ⟨d1, hd1_nanos⟩
        have hadd_bounds : Database.unixNanosMin ≤ nanos st + dnanos d1 ∧
            nanos st + dnanos d1 ≤ Database.unixNanosMax := by
          unfold Database.unixNanosMin Database.unixNanosMax
          rw [hd1_nanos, hdp_nanos_val, hst0_nanos]
          rw [hu32max] at hle
          omega
        have hadd_spec :
            std.time.SystemTime.checked_add st d1
              ⦃ (o : Option std.time.SystemTime) =>
                ∃ trot, o = some trot ∧ nanos trot = nanos st + dnanos d1 ⦄ := by
          obtain ⟨trot, htrot_eq, htrot_nanos⟩ := (hadd st d1).1 hadd_bounds
          exact spec_of_ok htrot_eq ⟨trot, rfl, htrot_nanos⟩
        step as ⟨o, trot, ho, htrot_nanos⟩
        subst ho
        have htrot_pstart : nanos trot = periodStart (nanos creation_datetime) := by
          unfold periodStart rotationPeriodMillis
          rw [htrot_nanos, hst0_nanos, hd1_nanos, hdp_nanos_val, hu_val, hq_periods]
          omega
        step*
        have hopt_spec :
            core.option.Option.Insts.AnyhowContextTNever.context
              alloc.string.String.Insts.CoreFmtDisplay (some trot) s3
              ⦃ (r4 : core.result.Result std.time.SystemTime anyhow.Error) => r4 = .Ok trot ⦄ :=
          spec_eq_iff_ok.mpr (hoptctx.1 trot s3 trivial)
        step as ⟨r4, hr4⟩
        subst hr4
        step as ⟨cf2, hcf2⟩
        subst hcf2
        step with spec_with_eq (hmod_spec hle) as ⟨rmod, hmod_eq, hmod_post⟩
        step*
        cases rmod with
        | Err ie =>
          have hfs : ExternalsMore.IoFromFs ie := Or.inr (Or.inr (Or.inl ⟨md, hmod_eq⟩))
          have hroot_ie : rootIo ie = ErrRoot.other := (hmod_post ie hfs).2
          have hio_err :
              core.result.Result.Insts.AnyhowContext.context
                (anyhow.context.ext.StdError.Blanket core.io.error.Error.Insts.CoreErrorError)
                alloc.string.String.Insts.CoreFmtDisplay (T := std.time.SystemTime) (.Err ie) s5
                ⦃ (r6 : core.result.Result std.time.SystemTime anyhow.Error) =>
                  ∃ fe, r6 = .Err fe ∧ root fe = rootIo ie ⦄ := by
            obtain ⟨fe, hfe, hroot⟩ := hioctx.2 ie s5 hfs
            exact spec_of_ok hfe ⟨fe, rfl, hroot⟩
          step as ⟨r6, fe, hr6, hroot⟩
          subst hr6
          step as ⟨cf3, hcf3⟩
          subst hcf3
          step*
          · exact fe
          · rfl
          · subst result_post
            exact ⟨by rw [hroot, hroot_ie],
              Or.inr (Or.inr (Or.inl ⟨md, d, ie, hcdr, hle, hmod_eq⟩))⟩
        | Ok m =>
          obtain ⟨hcmp, hkeep⟩ := hmod_post
          have hio_ok :
              core.result.Result.Insts.AnyhowContext.context
                (anyhow.context.ext.StdError.Blanket core.io.error.Error.Insts.CoreErrorError)
                alloc.string.String.Insts.CoreFmtDisplay (.Ok m) s5
                ⦃ (r6 : core.result.Result std.time.SystemTime anyhow.Error) => r6 = .Ok m ⦄ :=
            spec_eq_iff_ok.mpr (hioctx.1 ExternalsMore.DropSafe.string m s5)
          step as ⟨r6, hr6⟩
          subst hr6
          step as ⟨cf3, hcf3⟩
          subst hcf3
          step with system_time_le_spec hcmp trot m as ⟨b, hb⟩
          rw [htrot_pstart] at hb
          subst hb
          step*
          have hfinal_spec :
              stringCtx (.Ok (decide (periodStart (nanos creation_datetime) ≤ nanos m))) s7
                ⦃ (res : core.result.Result Bool anyhow.Error) =>
                  res = .Ok (decide (periodStart (nanos creation_datetime) ≤ nanos m)) ⦄ :=
            spec_eq_iff_ok.mpr (hkeep s7)
          step as ⟨res, hres⟩
          subst hres
          exact Or.inl ⟨md, d, m, hcdr, hle, hmod_eq, rfl⟩
      · have hgt : Std.U32.max < periodsSince (nanos creation_datetime) := by omega
        obtain ⟨_, hfrom⟩ := hovf hgt
        have htry_err :
            U32.Insts.CoreConvertTryFromU128TryFromIntError.try_from q
              ⦃ (r3 : core.result.Result Std.U32 core.num.error.TryFromIntError) =>
                ∃ te, r3 = .Err te ⦄ := by
          obtain ⟨te, hte_eq⟩ := (htry q).2 (by omega)
          exact spec_of_ok hte_eq ⟨te, rfl⟩
        step as ⟨r3, te, hr3⟩
        subst hr3
        step as ⟨cf1, hcf1⟩
        subst hcf1
        obtain ⟨e, he_eq, hroot⟩ := hfrom te
        step*
        subst result_post
        exact ⟨hroot, Or.inr (Or.inl ⟨md, d, hcdr, hgt⟩)⟩
  | Err e0 =>
    step with spec_with_eq (hkind e0 hstat_eq) as ⟨ek, hek_eq⟩
    by_cases hnf : ek = core.io.error.ErrorKind.NotFound
    · subst hnf
      have hmiss : TimestampMissing self e0 := ⟨hstat_eq, hek_eq⟩
      obtain ⟨hioctx, hcr_spec⟩ := hcreate e0 hmiss
      step with spec_with_eq hcr_spec as ⟨rcr, hcr_eq, hcr_post⟩
      step*
      cases rcr with
      | Ok f =>
        have hio_ok :
            core.result.Result.Insts.AnyhowContext.context
              (anyhow.context.ext.StdError.Blanket core.io.error.Error.Insts.CoreErrorError)
              alloc.string.String.Insts.CoreFmtDisplay (.Ok f) s1
              ⦃ (r2 : core.result.Result std.fs.File anyhow.Error) => r2 = .Ok f ⦄ :=
          spec_eq_iff_ok.mpr (hioctx.1 ExternalsMore.DropSafe.string f s1)
        step as ⟨r2, hr2⟩
        subst hr2
        step as ⟨cf, hcf⟩
        subst hcf
        step*
        have hfinal_spec :
            stringCtx (.Ok true) s3
              ⦃ (res : core.result.Result Bool anyhow.Error) => res = .Ok true ⦄ :=
          spec_eq_iff_ok.mpr (hcr_post s3)
        step as ⟨res, hres⟩
        subst hres
        exact Or.inr ⟨⟨e0, f, hmiss, hcr_eq⟩, rfl⟩
      | Err ce =>
        have hfs : ExternalsMore.IoFromFs ce :=
          Or.inr (Or.inl ⟨std.path.PathBuf, Shared0T.Insts.CoreConvertAsRef
            std.path.PathBuf.Insts.CoreConvertAsRefPath, self.timestamp_path, hcr_eq⟩)
        have hroot_ce : rootIo ce = ErrRoot.other := (hcr_post ce hfs).2
        have hio_err :
            core.result.Result.Insts.AnyhowContext.context
              (anyhow.context.ext.StdError.Blanket core.io.error.Error.Insts.CoreErrorError)
              alloc.string.String.Insts.CoreFmtDisplay (T := std.fs.File) (.Err ce) s1
              ⦃ (r2 : core.result.Result std.fs.File anyhow.Error) =>
                ∃ fe, r2 = .Err fe ∧ root fe = rootIo ce ⦄ := by
          obtain ⟨fe, hfe, hroot⟩ := hioctx.2 ce s1 hfs
          exact spec_of_ok hfe ⟨fe, rfl, hroot⟩
        step as ⟨r2, fe, hr2, hroot⟩
        subst hr2
        step as ⟨cf, hcf⟩
        subst hcf
        step*
        · exact fe
        · rfl
        · subst result_post
          exact ⟨by rw [hroot, hroot_ce],
            Or.inr (Or.inr (Or.inr (Or.inl ⟨e0, ce, hmiss, hcr_eq⟩)))⟩
    · have hopen_err : TimestampOpenError self e0 := ⟨hstat_eq, ek, hek_eq, hnf⟩
      obtain ⟨hioctx, hioroot, hfinal⟩ := hopen e0 hopen_err
      have hfs : ExternalsMore.IoFromFs e0 :=
        Or.inl ⟨std.path.PathBuf, Shared0T.Insts.CoreConvertAsRef
          std.path.PathBuf.Insts.CoreConvertAsRefPath, self.timestamp_path, hstat_eq⟩
      have hroot_e0 : rootIo e0 = ErrRoot.other := (hioroot e0 hfs).2
      cases ek <;> first
        | exact absurd rfl hnf
        | exact open_err_arm_spec root rootIo hfmt hstr e0 hioctx hfs hroot_e0 hfinal _
            (fun e he => ⟨he, Or.inr (Or.inr (Or.inr (Or.inr ⟨e0, hopen_err⟩)))⟩)

end keystore2.id_rotation.IdRotationState
