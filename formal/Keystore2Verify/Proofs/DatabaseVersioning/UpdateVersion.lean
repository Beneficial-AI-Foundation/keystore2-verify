import Keystore2Verify.Specs.Defs.DatabaseVersioning
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorem for `keystore2::database::versioning::update_version`

`update_version` runs `UPDATE persistent.version SET version = ? WHERE id = 0;` on the connection
of the transaction. It returns `Ok(())` when the statement changes exactly one row, and an error
when the statement fails or changes any other number of rows.

Source: "keystore2/src/database/versioning.rs"
-/

namespace keystore2.database.versioning
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseVersioning

/-- **Spec theorem for `keystore2::database::versioning::update_version`**

boundary(rusqlite::Connection::execute): the statement pins the SQL text
`UPDATE persistent.version SET version = ? WHERE id = 0;`, its one parameter `new_version` (see
`updateExecute`) and the outcome of the call. The stored version is SQLite state that the model
does not represent: no statement says that it changed.
conditional: the result is `Ok ()` exactly when the SQL update on the connection of `tx` reports
one changed row. If it reports `n ≠ 1` changed rows, the result is `Err e`, where `e` is exactly
the error that `anyhow!` builds from the literal "In update_version: No rows were updated." (the
call of `format_err` returns `e`; `must_use` returns it unchanged), of class `other`. The message is
not stated (idealisation I6). If the SQL call returns a `rusqlite::Error` `x`, the result is an
error whose root class is `rootSql x` (the `rusqlite` error with the context "In update_version:
Failed to update row.").
Hypotheses: `RusqliteCtxSpec walksSql rootSql root`; `TxDerefSpec conn` (`deref` of the
transaction gives its connection `conn tx`); `execute` returns, and the cause chain of an error `x`
that it returns can be walked (`walksSql x`; an error whose `source` never ends or answers
differently between walks has no root class, idealisation I3). Only on the path where `execute`
returns `Ok n` with `n ≠ 1`: the call of `format_err` on the literal (database/versioning.rs:72)
returns an error of class `other` (as `AnyhowFormatErrSpec` gives), and `must_use` returns it
unchanged (as `AnyhowMustUseSpec` gives). The translation erases the arguments of `format_err`, so
the statement takes the outcome of this call as a hypothesis; on a literal the call does not
format.
Intent: the caller `upgrade_database` (database/versioning.rs:92) and the test
`upgrade_database_test` (database/versioning.rs:98) rely on `update_version` storing the version in
row 0; `upgrade_database` propagates the error with its context, so a version update that fails or
does not change exactly one row fails the upgrade. -/
@[step]
theorem update_version_spec (rootSql : rusqlite.error.Error → ErrRoot)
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
            anyhow.__private.format_err () = ok e ∧ root e = ErrRoot.other) ⦄ := by
  obtain ⟨r, hr, hwalks⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp he
  cases r with
  | Ok n =>
    have hctx := hCtx.1 (Or.inr rfl) n (toStr "In update_version: Failed to update row.")
    by_cases hn : n = 1#usize
    · subst hn
      unfold update_version
      simp [hd tx, updateExecute, updateParams] at hr ⊢
      simp [hr, hctx, core.result.Result.Insts.CoreOpsTry.branch]
    · obtain ⟨e, he_fmt, hroot, hmust⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp (hfmt n hr hn)
      have hfrom : core.fmt.Arguments.from_str
          (toStr "In update_version: No rows were updated.") = ok () := rfl
      refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Err e) ?_ (Or.inr ⟨n, hr, hn, he_fmt, hroot⟩)
      unfold update_version
      simp only [hd tx, bind_ok]
      change (do
        let r ← updateExecute (conn tx) new_version
        let r1 ← core.result.Result.Insts.AnyhowContext.context
          (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
          (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay) r
          (toStr "In update_version: Failed to update row.")
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          if val = 1#usize then ok (core.result.Result.Ok ())
          else do
            let a ← core.fmt.Arguments.from_str (toStr "In update_version: No rows were updated.")
            let error ← anyhow.__private.format_err a
            let e ← anyhow.__private.must_use error
            ok (core.result.Result.Err e)
        | core.ops.control_flow.ControlFlow.Break residual =>
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
            Unit (core.convert.FromSame anyhow.Error) residual) = ok (.Err e)
      simp [hr, hctx, core.result.Result.Insts.CoreOpsTry.branch, hn, hfrom]
      erw [Std.bind_ok]
      simp [he_fmt, hmust]
  | Err x =>
    obtain ⟨e, he_ctx, hroot⟩ :=
      hCtx.2 x (toStr "In update_version: Failed to update row.") (hwalks x rfl)
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Err e) ?_ (Or.inl ⟨x, hr, hroot⟩)
    unfold update_version
    simp only [hd tx, bind_ok]
    change (do
      let r ← updateExecute (conn tx) new_version
      let r1 ← core.result.Result.Insts.AnyhowContext.context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay) r
        (toStr "In update_version: Failed to update row.")
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | core.ops.control_flow.ControlFlow.Continue val =>
        if val = 1#usize then ok (core.result.Result.Ok ())
        else do
          let a ← core.fmt.Arguments.from_str (toStr "In update_version: No rows were updated.")
          let error ← anyhow.__private.format_err a
          let e ← anyhow.__private.must_use error
          ok (core.result.Result.Err e)
      | core.ops.control_flow.ControlFlow.Break residual =>
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
          Unit (core.convert.FromSame anyhow.Error) residual) = ok (.Err e)
    simp [hr, he_ctx, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end keystore2.database.versioning
