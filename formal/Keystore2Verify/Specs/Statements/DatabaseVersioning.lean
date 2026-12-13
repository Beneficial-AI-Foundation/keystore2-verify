import Keystore2Verify.Proofs.DatabaseVersioning.UpdateVersion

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

end keystore2.database.versioning
