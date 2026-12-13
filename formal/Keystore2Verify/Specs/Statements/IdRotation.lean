import Keystore2Verify.Proofs.IdRotation.IdRotationState
import Keystore2Verify.Proofs.IdRotation.HadFactoryResetSinceIdRotation

namespace keystore2.id_rotation.IdRotationState.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open Keystore2Verify.IdRotation

recall clone_spec {β : Type} (view : std.path.PathBuf → β) (hp : PathBufCloneSpec view)
    (self : IdRotationState) :
    clone self ⦃ (result : IdRotationState) =>
      ∃ pb, result = { timestamp_path := pb } ∧
        std.path.PathBuf.Insts.CoreCloneClone.clone self.timestamp_path = ok pb ∧
        view pb = view self.timestamp_path ⦄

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
              k ≠ core.io.error.ErrorKind.NotFound)) ⦄

end keystore2.id_rotation.IdRotationState
