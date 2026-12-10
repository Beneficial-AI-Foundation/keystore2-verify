import Keystore2Verify.Specs.Defs.IdRotation

namespace Keystore2Verify.IdRotation
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open id_rotation.IdRotationState renaming had_factory_reset_since_id_rotation → hadReset

/-- boundary(std::fs::metadata, std::fs::Metadata::modified): the statement pins the path
`self.timestamp_path` of the stat and the outcomes of the stat (`md`) and of the modification time
(`m`), one read each (idealisation I3); the timestamp file is file-system state.
conditional: if the timestamp file exists and the creation time is not before the epoch, the
result is `Ok b`, where `b` is `true` exactly when the modification time `m` of the file is at or
after the start of the ID rotation period of the creation time: the epoch plus the period
(2,592,000,000 ms, thirty days) times the creation time in whole milliseconds divided by the period
(`periodStart`). Hypotheses: the outcomes of `fs::metadata` and `Metadata::modified`; the creation
time is at or after the epoch, and the index of its period fits in a `u32` (above that the
conversion fails: `had_factory_reset_too_many_periods`); `format` and `from_str_nonconst` do not
fail; the assumptions about `context` for a `SystemTimeError`, an `io::Error`, an `anyhow::Error`
and an `Option`; the assumptions about `UNIX_EPOCH`, `duration_since`, `as_millis`, `from_secs`,
`u32::try_from`, `Duration * u32`, `checked_add` and the order of `SystemTime`, with the
observations `nanos` of a time and `dnanos` of a duration in nanoseconds.
Intent: the doc comment of `had_factory_reset_since_id_rotation` (id_rotation.rs:52, "Returns true
iff a factory reset has occurred since the last ID rotation"), the comment on the temporal counter
at id_rotation.rs:59-62, and the test `test_existing_timestamp` (id_rotation.rs:132-170: `true` at
the start of the period and within it, `false` once the creation time is in the next period,
`true` for a modification time in the future). -/
theorem had_factory_reset_ok (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hst : SystemTimeCtxAssumption root core.time.Duration)
    (hopt : OptionContextSpec root) (rootIo : core.io.error.Error → ErrRoot)
    (hio : IoCtxAssumption rootIo root std.time.SystemTime)
    (walks : anyhow.Error → Prop) (hany : ExternalsMore.AnyWalkedCtxSpec walks root Bool)
    (nanos : std.time.SystemTime → Int) (dnanos : core.time.Duration → Nat)
    (hep : Database.UnixEpochSpec nanos) (hsince : Database.DurationSinceSpec nanos dnanos)
    (hms : Database.DurationAsMillisSpec dnanos) (hsecs : ExternalsMore.DurationFromSecsSpec dnanos)
    (hconv : U32TryFromU128Spec)
    (hmul : ExternalsMore.DurationMulU32Spec dnanos)
    (hadd : Database.SystemTimeCheckedAddSpec nanos dnanos)
    (hcmp : SystemTimePartialCmpSpec nanos)
    (self : id_rotation.IdRotationState) (creation : std.time.SystemTime)
    (md : std.fs.Metadata) (hmd : statTimestamp self = ok (.Ok md))
    (m : std.time.SystemTime) (hm : std.fs.Metadata.modified md = ok (.Ok m))
    (hpos : 0 ≤ nanos creation) (hfit : periodsSince (nanos creation) ≤ Std.U32.max) :
    hadReset self creation = ok (.Ok (decide (periodStart (nanos creation) ≤ nanos m))) := by
  sorry

/-- boundary(std::fs::metadata): the stat of `self.timestamp_path` returns metadata. The
time calculation returns an error before `Metadata::modified` is called (id_rotation.rs:57-76).
conditional: if the timestamp file exists and `creation_datetime` is before the epoch
(`duration_since` returns an error), the result is an error. Hypotheses: the outcomes of
`fs::metadata`, of `UNIX_EPOCH` and of `duration_since`; `format` and `from_str_nonconst` do not
fail; the assumption about `context` for a `SystemTimeError`. -/
theorem had_factory_reset_before_epoch (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hst : SystemTimeCtxAssumption root core.time.Duration)
    (self : id_rotation.IdRotationState) (creation : std.time.SystemTime)
    (md : std.fs.Metadata) (hmd : statTimestamp self = ok (.Ok md))
    (st : std.time.SystemTime) (hst0 : std.time.SystemTime.UNIX_EPOCH = ok st)
    (se : std.time.SystemTimeError)
    (hd : std.time.SystemTime.duration_since creation st = ok (.Err se)) :
    ∃ e, hadReset self creation = ok (.Err e) ∧ root e = ErrRoot.other := by
  sorry

/-- boundary(std::fs::metadata): the stat of `self.timestamp_path` returns metadata. The
time calculation returns an error before `Metadata::modified` is called (id_rotation.rs:57-76).
conditional: if the timestamp file exists and the index of the ID rotation period of the
creation time does not fit in a `u32` (the creation time in whole milliseconds divided by the
period is above `u32::MAX`), the result is an error converted from the `TryFromIntError`, with no
context, of class `other`. Hypotheses: the outcome of `fs::metadata`; the creation time is at or
after the epoch, its period index is above `u32::MAX`, and its millisecond count fits in a `u128`,
the result type of `as_millis` (every Unix `SystemTime` has fewer than `2^73` milliseconds);
`format` and `from_str_nonconst` do not
fail; the assumptions about `context` for a `SystemTimeError`, about the conversion
`From<TryFromIntError>` (`ErrorFromLaw`), and about `UNIX_EPOCH`, `duration_since`, `as_millis`,
`from_secs` and `u32::try_from`, with the observations `nanos` and `dnanos`.
Intent: id_rotation.rs:72 (`temporal_counter_value.try_into()?`: a period index that does not fit
in a `u32` is an error passed to the caller). -/
theorem had_factory_reset_too_many_periods (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hst : SystemTimeCtxAssumption root core.time.Duration)
    (hfrom : ErrorFromLaw root (fun _ => ErrRoot.other)
      (anyhow.Error.Insts.CoreConvertFrom.from core.num.error.TryFromIntError.Insts.CoreErrorError))
    (nanos : std.time.SystemTime → Int) (dnanos : core.time.Duration → Nat)
    (hep : Database.UnixEpochSpec nanos) (hsince : Database.DurationSinceSpec nanos dnanos)
    (hms : Database.DurationAsMillisSpec dnanos) (hsecs : ExternalsMore.DurationFromSecsSpec dnanos)
    (hconv : U32TryFromU128Spec)
    (self : id_rotation.IdRotationState) (creation : std.time.SystemTime)
    (md : std.fs.Metadata) (hmd : statTimestamp self = ok (.Ok md))
    (hpos : 0 ≤ nanos creation) (hbig : Std.U32.max < periodsSince (nanos creation))
    (hmsfit : nanos creation / 1000000 ≤ Std.U128.max) :
    ∃ e, hadReset self creation = ok (.Err e) ∧ root e = ErrRoot.other := by
  sorry

/-- boundary(std::fs::Metadata::modified): the stat succeeds and its modification-time query returns the observed error.
conditional: if the timestamp file exists but its modification time is not available
(`Metadata::modified` returns an error), the result is an error. Hypotheses: the outcomes of
`fs::metadata` and of `Metadata::modified`; the creation time is at or after the epoch and the
index of its period fits in a `u32`; `format` and `from_str_nonconst` do not fail; the assumptions
about `context` for a `SystemTimeError`, an `Option` and an `io::Error`; the assumptions about
`UNIX_EPOCH`, `duration_since`, `as_millis`, `from_secs`, `u32::try_from`, `Duration * u32` and
`checked_add`, with the observations `nanos` and `dnanos`.
Premise `IoRootSpec rootIo`: the `io::Error` `ie` is returned by a `std::fs` call (`IoFromFs`,
which the statement obtains from its hypothesis about that call), so it has no source and its
root cause is itself, of class `other`.
Intent: the doc comment of `had_factory_reset_since_id_rotation` (id_rotation.rs:52) and the Binder
conversion at error.rs:277-288: an I/O failure from the OS is not a keystore2 error and reaches the
caller as `SYSTEM_ERROR`. -/
theorem had_factory_reset_no_modified_time (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hst : SystemTimeCtxAssumption root core.time.Duration)
    (hopt : OptionContextSpec root) (rootIo : core.io.error.Error → ErrRoot)
    (hio : IoCtxAssumption rootIo root std.time.SystemTime)
    (nanos : std.time.SystemTime → Int) (dnanos : core.time.Duration → Nat)
    (hep : Database.UnixEpochSpec nanos) (hsince : Database.DurationSinceSpec nanos dnanos)
    (hms : Database.DurationAsMillisSpec dnanos) (hsecs : ExternalsMore.DurationFromSecsSpec dnanos)
    (hconv : U32TryFromU128Spec)
    (hmul : ExternalsMore.DurationMulU32Spec dnanos)
    (hadd : Database.SystemTimeCheckedAddSpec nanos dnanos)
    (self : id_rotation.IdRotationState) (creation : std.time.SystemTime)
    (md : std.fs.Metadata) (hmd : statTimestamp self = ok (.Ok md))
    (hpos : 0 ≤ nanos creation) (hfit : periodsSince (nanos creation) ≤ Std.U32.max)
    (ie : core.io.error.Error) (hm : std.fs.Metadata.modified md = ok (.Err ie))
    (hroot : ExternalsMore.IoRootSpec rootIo) :
    ∃ e, hadReset self creation = ok (.Err e) ∧ root e = ErrRoot.other := by
  sorry

/-- boundary(std::fs::File::create): the statement pins the path `self.timestamp_path` of the stat
and of the creation and the outcomes of both calls; the file that `File::create` makes is
file-system
state that the model does not represent (idealisation I9).
dropped effect: the created file `f` is closed when it drops at the end of the arm
(id_rotation.rs:83); the translation runs no destructor (idealisation I1).
conditional: if the stat fails with the kind `NotFound` and `File::create` succeeds, the result
is `Ok true`: the function reports a factory reset. Hypotheses: the outcomes of `fs::metadata`, of
`io::Error::kind` and of `File::create`; `format` and `from_str_nonconst` do not fail; the
assumptions about `context` for an `io::Error` and an `anyhow::Error`.
Intent: the doc comment of `had_factory_reset_since_id_rotation` (id_rotation.rs:52) and the test
`test_timestamp_creation` (id_rotation.rs:113-129): with no timestamp file the function creates it
and reports a factory reset. -/
theorem had_factory_reset_created (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (rootIo : core.io.error.Error → ErrRoot)
    (hio : IoCtxAssumption rootIo root std.fs.File) (walks : anyhow.Error → Prop) (hany : ExternalsMore.AnyWalkedCtxSpec walks root Bool)
    (self : id_rotation.IdRotationState) (creation : std.time.SystemTime)
    (e0 : core.io.error.Error) (hmd : statTimestamp self = ok (.Err e0))
    (hk : core.io.error.Error.kind e0 = ok core.io.error.ErrorKind.NotFound)
    (f : std.fs.File) (hc : createTimestamp self = ok (.Ok f)) :
    hadReset self creation = ok (.Ok true) := by
  sorry

/-- boundary(std::fs::File::create): creation at the timestamp path returns the observed error after the stat reports absence.
conditional: if the stat fails with the kind `NotFound` and `File::create` fails, the result is
an error. Hypotheses: the outcomes of `fs::metadata`, of `io::Error::kind` and of `File::create`;
`format` and `from_str_nonconst` do not fail; the assumption about `context` for an `io::Error`.
Premise `IoRootSpec rootIo`: the `io::Error` `ce` is returned by a `std::fs` call (`IoFromFs`,
which the statement obtains from its hypothesis about that call), so it has no source and its
root cause is itself, of class `other`.
Intent: the doc comment of `had_factory_reset_since_id_rotation` (id_rotation.rs:52) and the Binder
conversion at error.rs:277-288: an I/O failure from the OS is not a keystore2 error and reaches the
caller as `SYSTEM_ERROR`. -/
theorem had_factory_reset_create_failed (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (rootIo : core.io.error.Error → ErrRoot)
    (hio : IoCtxAssumption rootIo root std.fs.File)
    (self : id_rotation.IdRotationState) (creation : std.time.SystemTime)
    (e0 : core.io.error.Error) (hmd : statTimestamp self = ok (.Err e0))
    (hk : core.io.error.Error.kind e0 = ok core.io.error.ErrorKind.NotFound)
    (ce : core.io.error.Error) (hc : createTimestamp self = ok (.Err ce))
    (hroot : ExternalsMore.IoRootSpec rootIo) :
    ∃ e, hadReset self creation = ok (.Err e) ∧ root e = ErrRoot.other := by
  sorry

/-- boundary(std::fs::metadata): the stat of the timestamp path returns the observed I/O error.
conditional: if the stat fails with any kind other than `NotFound`, the result is an error with
root class `ErrRoot.other`. In the Rust source this branch does not call `File::create`.
Hypotheses: the outcomes of `fs::metadata` and of `io::Error::kind`; `format` and
`from_str_nonconst` do not fail; the assumptions about `context` for an `io::Error` and an
`anyhow::Error`.
Premise `IoRootSpec rootIo`: the `io::Error` `e0` is returned by a `std::fs` call (`IoFromFs`,
which the statement obtains from its hypothesis about that call), so it has no source and its
root cause is itself, of class `other`.
Intent: the doc comment of `had_factory_reset_since_id_rotation` (id_rotation.rs:52) and the Binder
conversion at error.rs:277-288: an I/O failure from the OS is not a keystore2 error and reaches the
caller as `SYSTEM_ERROR`. -/
theorem had_factory_reset_stat_failed (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (rootIo : core.io.error.Error → ErrRoot)
    (hio : IoCtxAssumption rootIo root Bool) (walks : anyhow.Error → Prop) (hany : ExternalsMore.AnyWalkedCtxSpec walks root Bool)
    (self : id_rotation.IdRotationState) (creation : std.time.SystemTime)
    (e0 : core.io.error.Error) (hmd : statTimestamp self = ok (.Err e0))
    (k : core.io.error.ErrorKind) (hk : core.io.error.Error.kind e0 = ok k)
    (hnf : k ≠ core.io.error.ErrorKind.NotFound)
    (hwalk : ∀ args (msg : String) (e : anyhow.Error),
      core.fmt.Arguments.from_str_nonconst
        (toStr "keystore2/src/id_rotation.rs:86: Failed to open timestamp file.") = ok args →
      alloc.fmt.format args = ok msg →
      core.result.Result.Insts.AnyhowContext.context (T := Bool)
        (anyhow.context.ext.StdError.Blanket core.io.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay (.Err e0) msg = ok (.Err e) → walks e)
    (hroot : ExternalsMore.IoRootSpec rootIo) :
    ∃ e, hadReset self creation = ok (.Err e) ∧ root e = ErrRoot.other := by
  sorry
