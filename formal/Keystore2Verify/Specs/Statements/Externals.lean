/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Externals.Satisfiable

/-! The statements of `Proofs/Externals/Satisfiable.lean`, restated with `recall`. -/

open Aeneas Aeneas.Std Result keystore2

namespace Keystore2Verify.Externals

recall vecdeque_assumptions_satisfiable (T : Type) :
    ∃ (Q : Type) (view : Q → List T) (new : Result Q) (len : Q → Result Std.Usize)
      (is_empty : Q → Result Bool) (clear : Q → Result Q) (push_back : Q → T → Result Q)
      (split_off : Q → Std.Usize → Result (Q × Q)),
      VecDequeNewAssumption view new ∧ VecDequeLenAssumption view len ∧
      VecDequeIsEmptyAssumption view is_empty ∧ VecDequeClearAssumption view clear ∧
      VecDequePushBackAssumption view push_back ∧
      VecDequeSplitOffAssumption view split_off

/-- info: 'Keystore2Verify.Externals.vecdeque_assumptions_satisfiable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms vecdeque_assumptions_satisfiable

recall anyhow_assumptions_satisfiable :
    ∃ (Err : Type) (root : Err → ErrRoot), ∀ (T C : Type),
    ∃ (newKs : error.Error → Result Err) (newSel : keystore2_selinux.Error → Result Err)
      (newCrypto : keystore2_crypto.error.Error → Result Err)
      (fromKs : error.Error → Result Err) (fromSel : keystore2_selinux.Error → Result Err)
      (fromCrypto : keystore2_crypto.error.Error → Result Err)
      (context : Err → C → Result Err) (extError : Err → C → Result Err)
      (extKs : error.Error → C → Result Err) (extSel : keystore2_selinux.Error → C → Result Err)
      (extCrypto : keystore2_crypto.error.Error → C → Result Err)
      (resAny : core.result.Result T Err → C → Result (core.result.Result T Err))
      (resKs : core.result.Result T error.Error → C → Result (core.result.Result T Err))
      (resSel : core.result.Result T keystore2_selinux.Error → C →
        Result (core.result.Result T Err))
      (resCrypto : core.result.Result T keystore2_crypto.error.Error → C →
        Result (core.result.Result T Err)),
      ErrorNewAssumption root ErrRoot.ks newKs ∧ ErrorNewAssumption root ErrRoot.selinux newSel ∧
      ErrorNewAssumption root ErrRoot.crypto newCrypto ∧
      ErrorFromAssumption root ErrRoot.ks fromKs ∧
      ErrorFromAssumption root ErrRoot.selinux fromSel ∧
      ErrorFromAssumption root ErrRoot.crypto fromCrypto ∧
      ErrorContextAssumption root context ∧ ExtContextErrorAssumption root extError ∧
      ExtContextBlanketAssumption root ErrRoot.ks extKs ∧
      ExtContextBlanketAssumption root ErrRoot.selinux extSel ∧
      ExtContextBlanketAssumption root ErrRoot.crypto extCrypto ∧
      ResultContextAssumption root root resAny ∧ ResultContextAssumption ErrRoot.ks root resKs ∧
      ResultContextAssumption ErrRoot.selinux root resSel ∧
      ResultContextAssumption ErrRoot.crypto root resCrypto

/-- info: 'Keystore2Verify.Externals.anyhow_assumptions_satisfiable' depends on axioms:
[propext, Quot.sound, binder.ExceptionCode, binder.StatusCode] -/
#guard_msgs (whitespace := lax) in
#print axioms anyhow_assumptions_satisfiable

recall std_assumptions_satisfiable :
    ∃ (u32 : Array Std.U8 4#usize → Result Std.U32) (i32 : Array Std.U8 4#usize → Result Std.I32)
      (i64 : Array Std.U8 8#usize → Result Std.I64),
      FromNeBytesAssumption 4#usize (fun x => x.bv) u32 ∧
      FromNeBytesAssumption 4#usize (fun x => x.bv) i32 ∧
      FromNeBytesAssumption 8#usize (fun x => x.bv) i64

/-- info: 'Keystore2Verify.Externals.std_assumptions_satisfiable' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms std_assumptions_satisfiable

end Keystore2Verify.Externals
