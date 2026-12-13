import Keystore2Verify.Specs.Defs.AttestationKeyUtils
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Specs.Defs.Service

namespace Keystore2Verify.Service
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.AttestationKeyUtils
open Keystore2Verify.Permission (invalidArgumentError)
open android_system_keystore2.aidl.android.system.keystore2
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open service.KeystoreService renaming get_supplementary_attestation_info → getSupp
open std.sync.poison.rwlock

/-- conditional: for a tag other than `MODULE_HASH` (-1879047468), the result is an error whose root
cause is the keystore2 error `Rc(INVALID_ARGUMENT)`. Hypotheses: `format` does not fail; the
assumption about `context` for a keystore2 error (`KsCtxAssumption`). -/
theorem get_supplementary_attestation_info_other (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hks : KsCtxAssumption root (alloc.vec.Vec Std.U8))
    (self : service.KeystoreService) (tag : Tag.Tag) (h : tag ≠ (-1879047468)#i32) :
    ∃ e, getSupp self tag = ok (.Err e) ∧ root e = ErrRoot.ks invalidArgumentError := by
  sorry

/-- conditional: for `MODULE_HASH`, if the lock of the stored module information cannot be read
(the lock is poisoned), `get_supplementary_attestation_info` panics (`unwrap`): it returns `fail`.
Hypotheses: the outcomes of `ENCODED_MODULE_INFO` and of `RwLock::read`. -/
theorem get_supplementary_attestation_info_poisoned (self : service.KeystoreService)
    (rl : RwLock (Option (alloc.vec.Vec Std.U8))) (hrl : globals.ENCODED_MODULE_INFO = ok rl)
    (pe : std.sync.poison.PoisonError (RwLockReadGuard (Option (alloc.vec.Vec Std.U8))))
    (hread : RwLock.read rl = ok (.Err pe)) :
    getSupp self (-1879047468)#i32 = fail Error.panic := by
  sorry

/-- boundary(RwLockReadGuard::deref): the statement pins the module information that the read of
the lock gives (one read of the stored option, idealisation I3); the stored value is process-wide
state that `set_module_info` writes and the model does not represent.
conditional: for `MODULE_HASH`, if the stored module information is `Some v`, the result is
`Ok v`: the bytes that were stored. Hypotheses: the outcomes of `ENCODED_MODULE_INFO`, of
`RwLock::read` (the guard `g`) and of the dereference of `g` (the stored option `some v`, one read);
the assumption about `Option::clone` (`OptionBytesCloneSpec`: the clone is equal); the constant
`ResponseCode::INFO_NOT_AVAILABLE` is `rc`; `format` and `from_str_nonconst` do not fail; the
assumption about `context` for a keystore2 error (`KsCtxAssumption`).
Intent: the test `test_supplementary_attestation_info` (keystore2/tests/authorizations.rs:1004),
which reads the stored encoding twice and compares it with the attested hash; the producer
`set_module_info`, maintenance.rs:520-542. -/
theorem get_supplementary_attestation_info_some (root : anyhow.Error → ErrRoot)
    (hks : KsCtxAssumption root (alloc.vec.Vec Std.U8)) (hclone : ExternalsMore.OptionBytesCloneSpec)
    (self : service.KeystoreService)
    (rl : RwLock (Option (alloc.vec.Vec Std.U8))) (hrl : globals.ENCODED_MODULE_INFO = ok rl)
    (g : RwLockReadGuard (Option (alloc.vec.Vec Std.U8))) (hread : RwLock.read rl = ok (.Ok g))
    (v : alloc.vec.Vec Std.U8)
    (hderef : RwLockReadGuard.Insts.CoreOpsDerefDeref.deref g = ok (some v))
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (rc : ResponseCode.ResponseCode)
    (hrc : ResponseCode.ResponseCode.INFO_NOT_AVAILABLE = ok rc) :
    getSupp self (-1879047468)#i32 = ok (.Ok v) := by
  sorry

/-- boundary(RwLockReadGuard::deref): the statement pins the module information that the read of
the lock gives (one read of the stored option, idealisation I3).
conditional: for `MODULE_HASH`, if no module information was stored (the stored option is
`None`), the result is an error whose root cause is the keystore2 error `Rc(INFO_NOT_AVAILABLE)`
(28). Hypotheses: the outcomes of `ENCODED_MODULE_INFO`, of `RwLock::read` (the guard `g`) and of
the dereference of `g` (the stored option `none`, one read); the assumption about `Option::clone`
(`OptionBytesCloneSpec`); the assumption that the constant `ResponseCode::INFO_NOT_AVAILABLE` is 28
(`InfoNotAvailableSpec`); `format` and `from_str_nonconst` do not fail; the assumption about
`context` for a keystore2 error (`KsCtxAssumption`).
message text not specified (idealisation I6)
Intent: service.rs:326-329 (`ok_or(Error::Rc(ResponseCode::INFO_NOT_AVAILABLE))`, "Module info not
received"). -/
theorem get_supplementary_attestation_info_none (root : anyhow.Error → ErrRoot)
    (hks : KsCtxAssumption root (alloc.vec.Vec Std.U8)) (hclone : ExternalsMore.OptionBytesCloneSpec)
    (self : service.KeystoreService)
    (rl : RwLock (Option (alloc.vec.Vec Std.U8))) (hrl : globals.ENCODED_MODULE_INFO = ok rl)
    (g : RwLockReadGuard (Option (alloc.vec.Vec Std.U8))) (hread : RwLock.read rl = ok (.Ok g))
    (hderef : RwLockReadGuard.Insts.CoreOpsDerefDeref.deref g = ok none)
    (hfmt : AllocFmtFormatSpec) (hstr : CoreFmtArgumentsFromStrNonconstSpec)
    (hK : InfoNotAvailableSpec) :
    ∃ e, getSupp self (-1879047468)#i32 = ok (.Err e) ∧
      root e = ErrRoot.ks (error.Error.Rc 28#i32) := by
  sorry
