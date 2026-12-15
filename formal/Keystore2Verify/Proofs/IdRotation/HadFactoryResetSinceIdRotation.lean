import Keystore2Verify.Specs.Defs.IdRotation
import Keystore2Verify.Proofs.Lemmas.SpecStyle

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

/-- **Spec theorem for `keystore2::id_rotation::{keystore2::id_rotation::IdRotationState}::had_factory_reset_since_id_rotation`**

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
  choose fstr hfstr using hstr
  choose ffmt hffmt using hfmt
  obtain ⟨rstat, hstat_eq, -⟩ := spec_iff_ok.mp hstat
  cases rstat with
  | Ok md =>
    obtain ⟨hstctx, hepoch'⟩ := hepoch md hstat_eq
    obtain ⟨st, hst_eq, hds_spec⟩ := spec_iff_ok.mp hepoch'
    obtain ⟨rds, hds_eq, -⟩ := spec_iff_ok.mp hds_spec
    cases rds with
    | Err se =>
      choose fe hfe hroot using hstctx.2 se
      apply spec_of_ok
      · unfold had_factory_reset_since_id_rotation
        simp [show std.fs.metadata (Shared0T.Insts.CoreConvertAsRef
            std.path.PathBuf.Insts.CoreConvertAsRefPath) self.timestamp_path = ok (.Ok md) from hstat_eq,
          hst_eq, hds_eq, hfstr, hffmt, core.hint.must_use, hfe,
          core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
        rfl
      · exact ⟨hroot _, Or.inl ⟨md, st, se, hstat_eq, hst_eq, hds_eq⟩⟩
    | Ok d =>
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
      have hperiod_mul : (30#u64 * 24#u64) = ok 720#u64 := by
        obtain ⟨z, hz, hzv⟩ := spec_iff_ok.mp (UScalar.mul_spec (x := 30#u64) (y := 24#u64) (by scalar_tac))
        have : z = 720#u64 := UScalar.val_eq_imp z 720#u64 (by scalar_tac)
        rwa [this] at hz
      have hperiod_mul1 : (720#u64 * 60#u64) = ok 43200#u64 := by
        obtain ⟨z, hz, hzv⟩ := spec_iff_ok.mp (UScalar.mul_spec (x := 720#u64) (y := 60#u64) (by scalar_tac))
        have : z = 43200#u64 := UScalar.val_eq_imp z 43200#u64 (by scalar_tac)
        rwa [this] at hz
      have hperiod_mul2 : (43200#u64 * 60#u64) = ok 2592000#u64 := by
        obtain ⟨z, hz, hzv⟩ := spec_iff_ok.mp (UScalar.mul_spec (x := 43200#u64) (y := 60#u64) (by scalar_tac))
        have : z = 2592000#u64 := UScalar.val_eq_imp z 2592000#u64 (by scalar_tac)
        rwa [this] at hz
      obtain ⟨dp, hdp_eq, hdp_nanos⟩ := hfrom_secs 2592000#u64
      have hperiod_eq : id_rotation.ID_ROTATION_PERIOD = ok dp := by
        unfold id_rotation.ID_ROTATION_PERIOD
        simp [hperiod_mul, hperiod_mul1, hperiod_mul2, hdp_eq]
      have hdp_nanos_val : dnanos dp = 2592000000000000 := by
        rw [hdp_nanos]
        have hv : (2592000#u64).val = 2592000 := by decide
        rw [hv]
      have hu32max : Std.U32.max = 2^32 - 1 := by scalar_tac
      have hu128max : Std.U128.max = 2^128 - 1 := by scalar_tac
      have hdp_ms_le : dnanos dp / 1000000 ≤ Std.U128.max := by
        rw [hdp_nanos_val, hu128max]
        omega
      obtain ⟨mp, hmp_eq, hmp_val⟩ := has_millis dp hdp_ms_le
      have hmp_val_eq : mp.val = rotationPeriodMillis := by
        unfold rotationPeriodMillis
        omega
      have hd_ms_le : dnanos d / 1000000 ≤ Std.U128.max := by
        by_cases hle : periodsSince (nanos creation_datetime) ≤ Std.U32.max
        · unfold periodsSince rotationPeriodMillis at hle
          rw [hu32max] at hle
          rw [hu128max]
          omega
        · have hgt : Std.U32.max < periodsSince (nanos creation_datetime) := by omega
          have h1 := (hovf hgt).1
          omega
      obtain ⟨md_ms, hmd_ms_eq, hmd_ms_val⟩ := has_millis d hd_ms_le
      have hmp_nz : mp.val ≠ 0 := by unfold rotationPeriodMillis at hmp_val_eq; omega
      obtain ⟨q, hq_eq, hq_val⟩ := UScalar.div_spec (x := md_ms) (y := mp) hmp_nz
      have hq_periods : q.val = periodsSince (nanos creation_datetime) := by
        unfold periodsSince
        rw [hq_val, hmd_ms_val, hmp_val_eq, hd_nanos_eq]
      have hstctx_ok := hstctx.1 d
      by_cases hle : periodsSince (nanos creation_datetime) ≤ Std.U32.max
      · obtain ⟨hmul, hadd, hoptctx, hioctx⟩ := hfit hle
        obtain ⟨u, hu_eq, hu_val⟩ := (htry q).1 (by omega)
        have hmul_le : dnanos dp * u.val ≤ ExternalsMore.durationNanosMax := by
          unfold ExternalsMore.durationNanosMax
          rw [hdp_nanos_val]
          rw [hu32max] at hle
          omega
        obtain ⟨d1, hd1_eq, hd1_nanos⟩ := (hmul dp u).1 hmul_le
        have hadd_bounds : Database.unixNanosMin ≤ nanos st + dnanos d1 ∧
            nanos st + dnanos d1 ≤ Database.unixNanosMax := by
          unfold Database.unixNanosMin Database.unixNanosMax
          rw [hd1_nanos, hdp_nanos_val, hst0_nanos]
          rw [hu32max] at hle
          omega
        obtain ⟨trot, htrot_eq, htrot_nanos⟩ := (hadd st d1).1 hadd_bounds
        have htrot_pstart : nanos trot = periodStart (nanos creation_datetime) := by
          unfold periodStart rotationPeriodMillis
          rw [htrot_nanos, hst0_nanos, hd1_nanos, hdp_nanos_val, hu_val, hq_periods]
          omega
        have hopt_ok : ∀ s, core.option.Option.Insts.AnyhowContextTNever.context
            alloc.string.String.Insts.CoreFmtDisplay (some trot) s = ok (.Ok trot) :=
          fun s => hoptctx.1 trot s trivial
        obtain ⟨rmod, hmod_eq, hmod_post⟩ := spec_iff_ok.mp (hmod_spec hle)
        cases rmod with
        | Err ie =>
          have hfs : ExternalsMore.IoFromFs ie := Or.inr (Or.inr (Or.inl ⟨md, hmod_eq⟩))
          have hroot_ie : rootIo ie = ErrRoot.other := (hmod_post ie hfs).2
          choose fe hfe hroot using fun c => hioctx.2 ie c hfs
          apply spec_of_ok
          · unfold had_factory_reset_since_id_rotation
            simp [show std.fs.metadata (Shared0T.Insts.CoreConvertAsRef
                std.path.PathBuf.Insts.CoreConvertAsRefPath) self.timestamp_path = ok (.Ok md) from hstat_eq,
              hst_eq, hds_eq, hfstr, hffmt, core.hint.must_use, hstctx_ok,
              core.result.Result.Insts.CoreOpsTry.branch,
              hmd_ms_eq, hperiod_eq, hmp_eq, hq_eq, hu_eq, hd1_eq, htrot_eq,
              hopt_ok, hmod_eq, hfe,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from]
            rfl
          · exact ⟨by rw [hroot _, hroot_ie], Or.inr (Or.inr (Or.inl ⟨md, d, ie, hcdr, hle, hmod_eq⟩))⟩
        | Ok m =>
          obtain ⟨hcmp, hkeep⟩ := hmod_post
          have hio_ok := hioctx.1 ExternalsMore.DropSafe.string m
          have hle_res : core.cmp.PartialOrd.le.trait_default
              std.time.SystemTime.Insts.CoreCmpPartialOrdSystemTime trot m =
              ok (decide (periodStart (nanos creation_datetime) ≤ nanos m)) := by
            simp only [core.cmp.PartialOrd.le.trait_default, core.cmp.PartialOrd.le.default,
              core.cmp.PartialOrd.le_body, hcmp trot m, bind_tc_ok, htrot_pstart]
            cases hord : compare (periodStart (nanos creation_datetime)) (nanos m) with
            | lt =>
              have hlt' : periodStart (nanos creation_datetime) < nanos m :=
                Int.compare_eq_lt.mp hord
              have hle' : periodStart (nanos creation_datetime) ≤ nanos m := le_of_lt hlt'
              simp [hle']
            | eq =>
              have heq' : periodStart (nanos creation_datetime) = nanos m :=
                Int.compare_eq_eq.mp hord
              have hle' : periodStart (nanos creation_datetime) ≤ nanos m := le_of_eq heq'
              simp [hle']
            | gt =>
              have hgt' : nanos m < periodStart (nanos creation_datetime) :=
                Int.compare_eq_gt.mp hord
              have hle' : ¬ (periodStart (nanos creation_datetime) ≤ nanos m) := not_le.mpr hgt'
              simp [hle']
          have hctx_final : ∀ s, stringCtx (.Ok (decide (periodStart (nanos creation_datetime) ≤ nanos m))) s =
              ok (.Ok (decide (periodStart (nanos creation_datetime) ≤ nanos m))) := hkeep
          apply spec_of_ok
          · unfold had_factory_reset_since_id_rotation
            simp [show std.fs.metadata (Shared0T.Insts.CoreConvertAsRef
                std.path.PathBuf.Insts.CoreConvertAsRefPath) self.timestamp_path = ok (.Ok md) from hstat_eq,
              hst_eq, hds_eq, hfstr, hffmt, core.hint.must_use, hstctx_ok,
              core.result.Result.Insts.CoreOpsTry.branch,
              hmd_ms_eq, hperiod_eq, hmp_eq, hq_eq, hu_eq, hd1_eq, htrot_eq,
              hopt_ok, hmod_eq, hio_ok, hle_res, hctx_final]
            rfl
          · exact Or.inl ⟨md, d, m, hcdr, hle, hmod_eq, rfl⟩
      · have hgt : Std.U32.max < periodsSince (nanos creation_datetime) := by omega
        obtain ⟨_, hfrom⟩ := hovf hgt
        obtain ⟨te, hte_eq⟩ := (htry q).2 (by omega)
        obtain ⟨e, he_eq, hroot⟩ := hfrom te
        apply spec_of_ok
        · unfold had_factory_reset_since_id_rotation
          simp [show std.fs.metadata (Shared0T.Insts.CoreConvertAsRef
              std.path.PathBuf.Insts.CoreConvertAsRefPath) self.timestamp_path = ok (.Ok md) from hstat_eq,
            hst_eq, hds_eq, hfstr, hffmt, core.hint.must_use, hstctx_ok,
            core.result.Result.Insts.CoreOpsTry.branch,
            hmd_ms_eq, hperiod_eq, hmp_eq, hq_eq, hte_eq,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, he_eq]
          rfl
        · exact ⟨hroot, Or.inr (Or.inl ⟨md, d, hcdr, hgt⟩)⟩
  | Err e0 =>
    obtain ⟨ek, hek_eq, -⟩ := spec_iff_ok.mp (hkind e0 hstat_eq)
    by_cases hnf : ek = core.io.error.ErrorKind.NotFound
    · subst hnf
      have hmiss : TimestampMissing self e0 := ⟨hstat_eq, hek_eq⟩
      obtain ⟨hioctx, hcr_spec⟩ := hcreate e0 hmiss
      obtain ⟨rcr, hcr_eq, hcr_post⟩ := spec_iff_ok.mp hcr_spec
      cases rcr with
      | Ok f =>
        have hio_ok := hioctx.1 ExternalsMore.DropSafe.string f
        have hctx_final : ∀ s, stringCtx (.Ok true) s = ok (.Ok true) := hcr_post
        apply spec_of_ok
        · unfold had_factory_reset_since_id_rotation
          simp [show std.fs.metadata (Shared0T.Insts.CoreConvertAsRef
              std.path.PathBuf.Insts.CoreConvertAsRefPath) self.timestamp_path = ok (.Err e0) from hstat_eq,
            hek_eq,
            show std.fs.File.create (Shared0T.Insts.CoreConvertAsRef
              std.path.PathBuf.Insts.CoreConvertAsRefPath) self.timestamp_path = ok (.Ok f) from hcr_eq,
            hfstr, hffmt, core.hint.must_use, hio_ok,
            core.result.Result.Insts.CoreOpsTry.branch, hctx_final]
          rfl
        · exact Or.inr ⟨⟨e0, f, hmiss, hcr_eq⟩, rfl⟩
      | Err ce =>
        have hfs : ExternalsMore.IoFromFs ce :=
          Or.inr (Or.inl ⟨std.path.PathBuf, Shared0T.Insts.CoreConvertAsRef
            std.path.PathBuf.Insts.CoreConvertAsRefPath, self.timestamp_path, hcr_eq⟩)
        have hroot_ce : rootIo ce = ErrRoot.other := (hcr_post ce hfs).2
        choose fe hfe hroot using fun c => hioctx.2 ce c hfs
        apply spec_of_ok
        · unfold had_factory_reset_since_id_rotation
          simp [show std.fs.metadata (Shared0T.Insts.CoreConvertAsRef
              std.path.PathBuf.Insts.CoreConvertAsRefPath) self.timestamp_path = ok (.Err e0) from hstat_eq,
            hek_eq,
            show std.fs.File.create (Shared0T.Insts.CoreConvertAsRef
              std.path.PathBuf.Insts.CoreConvertAsRefPath) self.timestamp_path = ok (.Err ce) from hcr_eq,
            hfstr, hffmt, core.hint.must_use, hfe,
            core.result.Result.Insts.CoreOpsTry.branch,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
          rfl
        · exact ⟨by rw [hroot _, hroot_ce], Or.inr (Or.inr (Or.inr (Or.inl ⟨e0, ce, hmiss, hcr_eq⟩)))⟩
    · have hopen_err : TimestampOpenError self e0 := ⟨hstat_eq, ek, hek_eq, hnf⟩
      obtain ⟨hioctx, hioroot, hfinal⟩ := hopen e0 hopen_err
      have hfs : ExternalsMore.IoFromFs e0 :=
        Or.inl ⟨std.path.PathBuf, Shared0T.Insts.CoreConvertAsRef
          std.path.PathBuf.Insts.CoreConvertAsRefPath, self.timestamp_path, hstat_eq⟩
      have hroot_e0 : rootIo e0 = ErrRoot.other := (hioroot e0 hfs).2
      let msg1 := ffmt (fstr (toStr "keystore2/src/id_rotation.rs:86: Failed to open timestamp file."))
      obtain ⟨e1, he1, hroot1⟩ := hioctx.2 e0 msg1 hfs
      have hopen_ctx : TimestampOpenErrorContext e0 e1 :=
        ⟨fstr (toStr "keystore2/src/id_rotation.rs:86: Failed to open timestamp file."),
          msg1, hfstr _, hffmt _, he1⟩
      let msg2 := ffmt (fstr (toStr "keystore2/src/id_rotation.rs:89"))
      obtain ⟨e2, he2, hroot2⟩ := hfinal e1 hopen_ctx msg2
      apply spec_of_ok (v := .Err e2)
      · unfold had_factory_reset_since_id_rotation
        simp [show std.fs.metadata (Shared0T.Insts.CoreConvertAsRef
            std.path.PathBuf.Insts.CoreConvertAsRefPath) self.timestamp_path = ok (.Err e0) from hstat_eq,
          hek_eq]
        cases ek <;> first
          | exact absurd rfl hnf
          | simp [hfstr, hffmt, core.hint.must_use, msg1, msg2, he1, he2]
      · exact ⟨by rw [hroot2, hroot1, hroot_e0], Or.inr (Or.inr (Or.inr (Or.inr ⟨e0, hopen_err⟩)))⟩

end keystore2.id_rotation.IdRotationState
