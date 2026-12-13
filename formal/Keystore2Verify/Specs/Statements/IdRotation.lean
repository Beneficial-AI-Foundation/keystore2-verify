import Keystore2Verify.Proofs.IdRotation.IdRotationState
import Keystore2Verify.Proofs.IdRotation.HadFactoryResetSinceIdRotation

namespace Keystore2Verify.IdRotation

section IdRotationState
open Aeneas Aeneas.Std Result keystore2
open id_rotation.IdRotationState.Insts.CoreCloneClone renaming clone → stateClone
open id_rotation.IdRotationState renaming new → stateNew

recall id_rotation_state_clone {β : Type} (view : std.path.PathBuf → β)
    (hp : PathBufCloneSpec view) (self : id_rotation.IdRotationState) (pb : std.path.PathBuf)
    (h : std.path.PathBuf.Insts.CoreCloneClone.clone self.timestamp_path = ok pb) :
    stateClone self = ok { timestamp_path := pb } ∧ view pb = view self.timestamp_path

recall id_rotation_state_new (keystore_db_path : std.path.Path)
    (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8)
    (hown : LegacyBlob.PathToOwnedSpec pview view) (hjoin : LegacyBlob.PathBufPushStrSpec view) :
    ∃ p1, stateNew keystore_db_path = ok { timestamp_path := p1 } ∧
      view p1 = LegacyBlob.pathPush (pview keystore_db_path) (toStr "timestamp").val

recall id_rotation_state_clone_view {β : Type} (view : std.path.PathBuf → β)
    (hp : PathBufCloneSpec view) (self : id_rotation.IdRotationState) :
    ∃ y, stateClone self = ok y ∧ view y.timestamp_path = view self.timestamp_path

end IdRotationState

section HadFactoryResetSinceIdRotation
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open id_rotation.IdRotationState renaming had_factory_reset_since_id_rotation → hadReset

recall had_factory_reset_ok (root : anyhow.Error → ErrRoot)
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
    hadReset self creation = ok (.Ok (decide (periodStart (nanos creation) ≤ nanos m)))

recall had_factory_reset_before_epoch (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hst : SystemTimeCtxAssumption root core.time.Duration)
    (self : id_rotation.IdRotationState) (creation : std.time.SystemTime)
    (md : std.fs.Metadata) (hmd : statTimestamp self = ok (.Ok md))
    (st : std.time.SystemTime) (hst0 : std.time.SystemTime.UNIX_EPOCH = ok st)
    (se : std.time.SystemTimeError)
    (hd : std.time.SystemTime.duration_since creation st = ok (.Err se)) :
    ∃ e, hadReset self creation = ok (.Err e) ∧ root e = ErrRoot.other

recall had_factory_reset_too_many_periods (root : anyhow.Error → ErrRoot)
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
    ∃ e, hadReset self creation = ok (.Err e) ∧ root e = ErrRoot.other

recall had_factory_reset_no_modified_time (root : anyhow.Error → ErrRoot)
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
    ∃ e, hadReset self creation = ok (.Err e) ∧ root e = ErrRoot.other

recall had_factory_reset_created (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (rootIo : core.io.error.Error → ErrRoot)
    (hio : IoCtxAssumption rootIo root std.fs.File) (walks : anyhow.Error → Prop) (hany : ExternalsMore.AnyWalkedCtxSpec walks root Bool)
    (self : id_rotation.IdRotationState) (creation : std.time.SystemTime)
    (e0 : core.io.error.Error) (hmd : statTimestamp self = ok (.Err e0))
    (hk : core.io.error.Error.kind e0 = ok core.io.error.ErrorKind.NotFound)
    (f : std.fs.File) (hc : createTimestamp self = ok (.Ok f)) :
    hadReset self creation = ok (.Ok true)

recall had_factory_reset_create_failed (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (rootIo : core.io.error.Error → ErrRoot)
    (hio : IoCtxAssumption rootIo root std.fs.File)
    (self : id_rotation.IdRotationState) (creation : std.time.SystemTime)
    (e0 : core.io.error.Error) (hmd : statTimestamp self = ok (.Err e0))
    (hk : core.io.error.Error.kind e0 = ok core.io.error.ErrorKind.NotFound)
    (ce : core.io.error.Error) (hc : createTimestamp self = ok (.Err ce))
    (hroot : ExternalsMore.IoRootSpec rootIo) :
    ∃ e, hadReset self creation = ok (.Err e) ∧ root e = ErrRoot.other

recall had_factory_reset_stat_failed (root : anyhow.Error → ErrRoot)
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
    ∃ e, hadReset self creation = ok (.Err e) ∧ root e = ErrRoot.other

end HadFactoryResetSinceIdRotation

end Keystore2Verify.IdRotation
