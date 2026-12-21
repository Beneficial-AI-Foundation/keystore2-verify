/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.AttestationKeyUtils
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Specs.Defs.Service
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for
`keystore2::service::{keystore2::service::KeystoreService}::get_supplementary_attestation_info`

`get_supplementary_attestation_info` returns the stored module information for the tag
`MODULE_HASH`, and an `INVALID_ARGUMENT` error for any other tag. It reports
`INFO_NOT_AVAILABLE` when no module information was stored. The spec theorem covers these
results; a panic equation covers the poisoned lock.

Source: "keystore2/src/service.rs"
-/

namespace keystore2.service.KeystoreService
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.AttestationKeyUtils
open Keystore2Verify.Permission (invalidArgumentError)
open keystore2.android_system_keystore2.aidl.android.system.keystore2
open keystore2.android_hardware_security_keymint.aidl.android.hardware.security.keymint
open keystore2.std.sync.poison.rwlock

/-- **Spec theorem for
`keystore2::service::{keystore2::service::KeystoreService}::get_supplementary_attestation_info`**

boundary(RwLockReadGuard::deref): the statement pins the module information that the read of
the lock gives (one read of the stored option, idealisation I3); the stored value is process-wide
state that `set_module_info` writes and the model does not represent.
conditional: for a tag other than `MODULE_HASH` (-1879047468), the result is an error whose root
cause is the keystore2 error `Rc(INVALID_ARGUMENT)`. For `MODULE_HASH`, if the stored module
information is `Some v`, the result is `Ok v`: the bytes that were stored; if no module information
was stored (the stored option is `None`), the result is an error whose root cause is the keystore2
error `Rc(rc)`, where `rc` is the constant `ResponseCode::INFO_NOT_AVAILABLE` (28 under
`InfoNotAvailableSpec`).
Hypotheses: `format` does not fail; the assumption about `context` for a keystore2 error
(`KsCtxAssumption`). Only for `MODULE_HASH`: `ENCODED_MODULE_INFO` returns, and the read of its lock
returns a guard (the lock is not poisoned, see `get_supplementary_attestation_info_poisoned`). Only
when the read gives a guard `g`: the dereference of `g` returns (one read). Only when it returns:
the assumption about `Option::clone` (`OptionBytesCloneSpec`: the clone is equal), the constant
`ResponseCode::INFO_NOT_AVAILABLE` returns, and `from_str_nonconst` does not fail.
message text not specified (idealisation I6)
Intent: the test `test_supplementary_attestation_info` (keystore2/tests/authorizations.rs:1004),
which reads the stored encoding twice and compares it with the attested hash; the producer
`set_module_info`, maintenance.rs:520-542.
Intent: service.rs:326-329 (`ok_or(Error::Rc(ResponseCode::INFO_NOT_AVAILABLE))`, "Module info not
received"). -/
@[step]
theorem get_supplementary_attestation_info_spec (root : anyhow.Error → ErrRoot)
    (self : service.KeystoreService) (tag : Tag.Tag)
    (hfmt : AllocFmtFormatSpec) (hks : KsCtxAssumption root (alloc.vec.Vec Std.U8))
    (h_info : tag = (-1879047468)#i32 → globals.ENCODED_MODULE_INFO ⦃ fun _ => True ⦄)
    (h_read : ∀ rl, tag = (-1879047468)#i32 → globals.ENCODED_MODULE_INFO = ok rl →
      RwLock.read rl ⦃ (r : core.result.Result (RwLockReadGuard (Option (alloc.vec.Vec Std.U8)))
        (std.sync.poison.PoisonError (RwLockReadGuard (Option (alloc.vec.Vec Std.U8))))) =>
        ∃ g, r = .Ok g ⦄)
    (h_deref : ∀ rl g, tag = (-1879047468)#i32 → globals.ENCODED_MODULE_INFO = ok rl →
      RwLock.read rl = ok (.Ok g) →
      RwLockReadGuard.Insts.CoreOpsDerefDeref.deref g ⦃ fun _ => True ⦄)
    (h_rest : ∀ rl g o, tag = (-1879047468)#i32 → globals.ENCODED_MODULE_INFO = ok rl →
      RwLock.read rl = ok (.Ok g) → RwLockReadGuard.Insts.CoreOpsDerefDeref.deref g = ok o →
      Keystore2Verify.ExternalsMore.OptionBytesCloneSpec ∧
      ResponseCode.ResponseCode.INFO_NOT_AVAILABLE ⦃ fun _ => True ⦄ ∧
      CoreFmtArgumentsFromStrNonconstSpec) :
    get_supplementary_attestation_info self tag
      ⦃ (result : core.result.Result (alloc.vec.Vec Std.U8) anyhow.Error) =>
      match result with
      | .Ok v => tag = (-1879047468)#i32 ∧ ∃ rl g, globals.ENCODED_MODULE_INFO = ok rl ∧
          RwLock.read rl = ok (.Ok g) ∧
          RwLockReadGuard.Insts.CoreOpsDerefDeref.deref g = ok (some v)
      | .Err e =>
          (tag ≠ (-1879047468)#i32 ∧ root e = ErrRoot.ks invalidArgumentError) ∨
          (tag = (-1879047468)#i32 ∧ ∃ rl g rc, globals.ENCODED_MODULE_INFO = ok rl ∧
            RwLock.read rl = ok (.Ok g) ∧
            RwLockReadGuard.Insts.CoreOpsDerefDeref.deref g = ok none ∧
            ResponseCode.ResponseCode.INFO_NOT_AVAILABLE = ok rc ∧
            root e = ErrRoot.ks (error.Error.Rc rc)) ⦄ := by
  unfold get_supplementary_attestation_info
  by_cases htag : tag = (-1879047468)#i32
  · subst htag
    split
    · step with Keystore2Verify.StepAdapters.spec_with_eq (h_info rfl) as ⟨rl, hrl⟩
      step with Keystore2Verify.StepAdapters.spec_with_eq (h_read rl rfl hrl) as ⟨r, hr, g, hg⟩
      subst hg
      simp only [core.result.Result.unwrap]
      step with Keystore2Verify.StepAdapters.spec_with_eq (h_deref rl g rfl hrl hr) as ⟨o, ho⟩
      obtain ⟨hclone, hrc_spec, hstr⟩ := h_rest rl g o rfl hrl hr ho
      have := Keystore2Verify.StepAdapters.option_bytes_clone_spec hclone
      have := Keystore2Verify.StepAdapters.from_str_nonconst_spec hstr
      have := Keystore2Verify.StepAdapters.format_spec hfmt
      have := fun v s => Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hks.1 v s)
      have := fun e s => (hks.2 e s).elim fun e' h => Keystore2Verify.SpecStyle.spec_of_ok
        (p := fun r => ∃ e1, r = core.result.Result.Err e1 ∧ root e1 = ErrRoot.ks e)
        h.1 ⟨e', rfl, h.2⟩
      cases o with
      | some v =>
        step as ⟨o1, ho1⟩
        subst ho1
        step with Keystore2Verify.StepAdapters.spec_with_eq hrc_spec as ⟨rc, hrc⟩
        simp only [core.option.Option.ok_or]
        step*
      | none =>
        step as ⟨o1, ho1⟩
        subst ho1
        step with Keystore2Verify.StepAdapters.spec_with_eq hrc_spec as ⟨rc, hrc⟩
        simp only [core.option.Option.ok_or]
        step*
    · exfalso; rename_i hne; exact hne rfl
  · have := Keystore2Verify.StepAdapters.format_spec hfmt
    have := fun e s => (hks.2 e s).elim fun e' h => Keystore2Verify.SpecStyle.spec_of_ok
      (p := fun r => ∃ e1, r = core.result.Result.Err e1 ∧ root e1 = ErrRoot.ks e)
      h.1 ⟨e', rfl, h.2⟩
    split
    · exact absurd rfl htag
    · step*
      subst_vars
      exact Or.inl ⟨htag, ‹_›⟩

end keystore2.service.KeystoreService

namespace Keystore2Verify.Service
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals Keystore2Verify.AttestationKeyUtils
open Keystore2Verify.Permission (invalidArgumentError)
open android_system_keystore2.aidl.android.system.keystore2
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open service.KeystoreService renaming get_supplementary_attestation_info → getSupp
open std.sync.poison.rwlock

/-- conditional: for `MODULE_HASH`, if the lock of the stored module information cannot be read
(the lock is poisoned), `get_supplementary_attestation_info` panics (`unwrap`): it returns `fail`.
Hypotheses: the outcomes of `ENCODED_MODULE_INFO` and of `RwLock::read`. -/
theorem get_supplementary_attestation_info_poisoned (self : service.KeystoreService)
    (rl : RwLock (Option (alloc.vec.Vec Std.U8))) (hrl : globals.ENCODED_MODULE_INFO = ok rl)
    (pe : std.sync.poison.PoisonError (RwLockReadGuard (Option (alloc.vec.Vec Std.U8))))
    (hread : RwLock.read rl = ok (.Err pe)) :
    getSupp self (-1879047468)#i32 = fail Error.panic := by
  unfold getSupp
  split
  · simp [hrl, hread, core.result.Result.unwrap]
  · exfalso; rename_i hne; exact hne rfl

end Keystore2Verify.Service
