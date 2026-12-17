/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.DatabaseVersioning.UpdateVersion

/-!
# Exported statements for `DatabaseVersioning`

The statements of `Proofs/DatabaseVersioning/`, restated with `recall`.
-/

namespace keystore2.database.versioning
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseVersioning

recall update_version_spec (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot) (walksSql : rusqlite.error.Error → Prop)
    (hCtx : RusqliteCtxSpec walksSql rootSql root)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (hd : ExternalsMore.TxDerefSpec conn)
    (tx : rusqlite.transaction.Transaction) (new_version : Std.U32)
    (he : updateExecute (conn tx) new_version ⦃
      (r : core.result.Result Std.Usize rusqlite.error.Error) => ∀ x, r = .Err x → walksSql x ⦄)
    (hfmt : ∀ n, updateExecute (conn tx) new_version = ok (.Ok n) → n ≠ 1#usize →
      anyhow.__private.format_err () ⦃ (e : anyhow.Error) =>
        root e = ErrRoot.other ∧ anyhow.__private.must_use e = ok e ⦄) :
    update_version tx new_version ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok _ => updateExecute (conn tx) new_version = ok (.Ok 1#usize)
      | .Err e =>
          (∃ x, updateExecute (conn tx) new_version = ok (.Err x) ∧ root e = rootSql x) ∨
          (∃ n, updateExecute (conn tx) new_version = ok (.Ok n) ∧ n ≠ 1#usize ∧
            anyhow.__private.format_err () = ok e ∧ root e = ErrRoot.other) ⦄

/-- info: 'keystore2.database.versioning.update_version_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 rusqlite.Connection,
 anyhow.__private.format_err,
 anyhow.__private.must_use,
 rusqlite.Connection.execute,
 rusqlite.error.Error,
 rusqlite.statement.Statement,
 rusqlite.transaction.Transaction,
 Shared0SliceShared1P.Insts.RusqliteParamsParams.__bind_in,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 U32.Insts.RusqliteTypesTo_sqlToSql.to_sql,
 rusqlite.types.value.Value,
 rusqlite.types.value_ref.ValueRef,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt,
 rusqlite.transaction.Transaction.Insts.CoreOpsDerefDerefConnection.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms update_version_spec

end keystore2.database.versioning
