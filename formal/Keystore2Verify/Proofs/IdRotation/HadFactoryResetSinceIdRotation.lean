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
the conversion `From<TryFromIntError>` (`ErrorFromLaw`); if it fits, the assumptions about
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
    (htime : ∀ md st d, statTimestamp self = ok (.Ok md) →
      std.time.SystemTime.UNIX_EPOCH = ok st →
      std.time.SystemTime.duration_since creation_datetime st = ok (.Ok d) →
      Database.UnixEpochSpec nanos ∧ Database.DurationSinceSpec nanos dnanos ∧
      Database.DurationAsMillisSpec dnanos ∧ ExternalsMore.DurationFromSecsSpec dnanos ∧
      U32TryFromU128Spec ∧
      (Std.U32.max < periodsSince (nanos creation_datetime) →
        nanos creation_datetime / 1000000 ≤ Std.U128.max ∧
        ErrorFromLaw root (fun _ => ErrRoot.other)
          (anyhow.Error.Insts.CoreConvertFrom.from
            core.num.error.TryFromIntError.Insts.CoreErrorError)) ∧
      (periodsSince (nanos creation_datetime) ≤ Std.U32.max →
        ExternalsMore.DurationMulU32Spec dnanos ∧ Database.SystemTimeCheckedAddSpec nanos dnanos ∧
        OptionContextSpec root ∧ IoCtxAssumption rootIo root std.time.SystemTime ∧
        std.fs.Metadata.modified md ⦃ (r : core.result.Result std.time.SystemTime
            core.io.error.Error) =>
          match r with
          | .Ok m =>
              SystemTimePartialCmpSpec nanos ∧
              StringCtxKeeps root (.Ok (decide (periodStart (nanos creation_datetime) ≤ nanos m)))
          | .Err _ => ExternalsMore.IoRootSpec rootIo ⦄))
    (hkind : ∀ e0, statTimestamp self = ok (.Err e0) →
      core.io.error.Error.kind e0 ⦃ fun _ => True ⦄)
    (hcreate : ∀ e0, statTimestamp self = ok (.Err e0) →
      core.io.error.Error.kind e0 = ok core.io.error.ErrorKind.NotFound →
      IoCtxAssumption rootIo root std.fs.File ∧
      createTimestamp self ⦃ (r : core.result.Result std.fs.File core.io.error.Error) =>
        match r with
        | .Ok _ => StringCtxKeeps root (.Ok true)
        | .Err _ => ExternalsMore.IoRootSpec rootIo ⦄)
    (hopen : ∀ e0 k, statTimestamp self = ok (.Err e0) → core.io.error.Error.kind e0 = ok k →
      k ≠ core.io.error.ErrorKind.NotFound →
      IoCtxAssumption rootIo root Bool ∧ ExternalsMore.IoRootSpec rootIo ∧
      ∀ args (msg : String) (e : anyhow.Error),
        core.fmt.Arguments.from_str_nonconst
          (toStr "keystore2/src/id_rotation.rs:86: Failed to open timestamp file.") = ok args →
        alloc.fmt.format args = ok msg →
        core.result.Result.Insts.AnyhowContext.context (T := Bool)
          (anyhow.context.ext.StdError.Blanket core.io.error.Error.Insts.CoreErrorError)
          alloc.string.String.Insts.CoreFmtDisplay (.Err e0) msg = ok (.Err e) →
        StringCtxKeeps (T := Bool) root (.Err e)) :
    had_factory_reset_since_id_rotation self creation_datetime ⦃ (result :
        core.result.Result Bool anyhow.Error) =>
      match result with
      | .Ok b =>
          (∃ md st d m, statTimestamp self = ok (.Ok md) ∧
            std.time.SystemTime.UNIX_EPOCH = ok st ∧
            std.time.SystemTime.duration_since creation_datetime st = ok (.Ok d) ∧
            periodsSince (nanos creation_datetime) ≤ Std.U32.max ∧
            std.fs.Metadata.modified md = ok (.Ok m) ∧
            b = decide (periodStart (nanos creation_datetime) ≤ nanos m)) ∨
          (∃ e0 f, statTimestamp self = ok (.Err e0) ∧
            core.io.error.Error.kind e0 = ok core.io.error.ErrorKind.NotFound ∧
            createTimestamp self = ok (.Ok f) ∧ b = true)
      | .Err e =>
          root e = ErrRoot.other ∧
          ((∃ md st se, statTimestamp self = ok (.Ok md) ∧
              std.time.SystemTime.UNIX_EPOCH = ok st ∧
              std.time.SystemTime.duration_since creation_datetime st = ok (.Err se)) ∨
            (∃ md st d, statTimestamp self = ok (.Ok md) ∧
              std.time.SystemTime.UNIX_EPOCH = ok st ∧
              std.time.SystemTime.duration_since creation_datetime st = ok (.Ok d) ∧
              Std.U32.max < periodsSince (nanos creation_datetime)) ∨
            (∃ md st d ie, statTimestamp self = ok (.Ok md) ∧
              std.time.SystemTime.UNIX_EPOCH = ok st ∧
              std.time.SystemTime.duration_since creation_datetime st = ok (.Ok d) ∧
              periodsSince (nanos creation_datetime) ≤ Std.U32.max ∧
              std.fs.Metadata.modified md = ok (.Err ie)) ∨
            (∃ e0 ce, statTimestamp self = ok (.Err e0) ∧
              core.io.error.Error.kind e0 = ok core.io.error.ErrorKind.NotFound ∧
              createTimestamp self = ok (.Err ce)) ∨
            (∃ e0 k, statTimestamp self = ok (.Err e0) ∧ core.io.error.Error.kind e0 = ok k ∧
              k ≠ core.io.error.ErrorKind.NotFound)) ⦄ := by
  sorry

end keystore2.id_rotation.IdRotationState
