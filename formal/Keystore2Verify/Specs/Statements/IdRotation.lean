/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.IdRotation.IdRotationState
import Keystore2Verify.Proofs.IdRotation.HadFactoryResetSinceIdRotation

/-!
# Exported statements for `IdRotation`

The statements of `Proofs/IdRotation/`, restated with `recall`.
-/

namespace keystore2.id_rotation.IdRotationState.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open Keystore2Verify.IdRotation

recall clone_spec {β : Type} (view : std.path.PathBuf → β) (hp : PathBufCloneSpec view)
    (self : IdRotationState) :
    clone self ⦃ (result : IdRotationState) =>
      ∃ pb, result = { timestamp_path := pb } ∧
        std.path.PathBuf.Insts.CoreCloneClone.clone self.timestamp_path = ok pb ∧
        view pb = view self.timestamp_path ⦄

/-- info: 'keystore2.id_rotation.IdRotationState.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.path.PathBuf,
 std.path.PathBuf.Insts.CoreCloneClone.clone] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.id_rotation.IdRotationState.Insts.CoreCloneClone

namespace keystore2.id_rotation.IdRotationState
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.IdRotation Keystore2Verify.SpecStyle

recall new_spec (keystore_db_path : std.path.Path)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hown : LegacyBlob.PathToOwnedSpec pview view) (hjoin : LegacyBlob.PathBufPushStrSpec view) :
    new keystore_db_path ⦃ (result : IdRotationState) =>
      ∃ p1, result = { timestamp_path := p1 } ∧
        view p1 = LegacyBlob.pathPush (pview keystore_db_path) (toStr "timestamp").val ⦄

/-- info: 'keystore2.id_rotation.IdRotationState.new_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.path.Path,
 std.path.PathBuf,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 Str.Insts.CoreConvertAsRefPath.as_ref,
 std.path.PathBuf.push,
 std.path.Path.Insts.AllocBorrowToOwnedPathBuf.to_owned] -/
#guard_msgs (whitespace := lax) in
#print axioms new_spec

recall had_factory_reset_since_id_rotation_spec (root : anyhow.Error → ErrRoot)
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
            RotationTimestampCreateFailed self ∨ ∃ e0, TimestampOpenError self e0) ⦄

/-- info: 'keystore2.id_rotation.IdRotationState.had_factory_reset_since_id_rotation_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 alloc.fmt.format,
 core.time.Duration,
 std.fs.DirEntry,
 std.fs.File,
 std.fs.Metadata,
 std.fs.ReadDir,
 std.fs.metadata,
 std.fs.read_dir,
 std.fs.remove_file,
 std.fs.rename,
 std.path.Path,
 std.path.PathBuf,
 std.time.SystemTime,
 std.time.SystemTimeError,
 Shared0T.Insts.CoreConvertAsRef.as_ref,
 U32.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
 core.fmt.Arguments.from_str_nonconst,
 core.io.error.Error,
 core.time.Duration.as_millis,
 core.time.Duration.from_secs,
 std.fs.File.create,
 std.fs.Metadata.modified,
 std.path.Path.read_dir,
 std.time.SystemTime.UNIX_EPOCH,
 std.time.SystemTime.checked_add,
 std.time.SystemTime.duration_since,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 anyhow.Error.Insts.CoreConvertFrom.from,
 core.io.error.Error.kind,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.option.Option.Insts.AnyhowContextTNever.context,
 core.result.Result.Insts.AnyhowContext.context,
 core.time.Duration.Insts.CoreOpsArithMulU32Duration.mul,
 std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next,
 std.path.PathBuf.Insts.CoreConvertAsRefPath.as_ref,
 std.time.SystemTime.Insts.CoreCmpPartialEqSystemTime.eq,
 std.time.SystemTime.Insts.CoreCmpPartialOrdSystemTime.partial_cmp,
 std.time.SystemTimeError.Insts.CoreFmtDebug.fmt,
 std.time.SystemTimeError.Insts.CoreFmtDisplay.fmt,
 core.io.error.Error.Insts.CoreErrorError.source,
 core.io.error.Error.Insts.CoreFmtDebug.fmt,
 core.io.error.Error.Insts.CoreFmtDisplay.fmt,
 core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt,
 core.num.error.TryFromIntError.Insts.CoreFmtDisplay.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms had_factory_reset_since_id_rotation_spec

end keystore2.id_rotation.IdRotationState
