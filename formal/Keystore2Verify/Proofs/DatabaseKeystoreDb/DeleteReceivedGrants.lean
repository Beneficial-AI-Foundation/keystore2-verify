/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorem for `keystore2::database::KeystoreDB::delete_received_grants`

`delete_received_grants` removes the grants that the apps of an Android user received. It runs one
SQL `DELETE` on the grant table with `execute`, and returns `true` when it deleted at least one
row.

`delete_received_grants` builds the SQL text with `to_owned`, the decimal `to_string` of
`AID_USER_OFFSET` and `push_str` (translation patch `04`), and runs it with `execute` on the
connection of the transaction, with the user id as the one parameter. `sv` is the SQL text
`deleteGrantsSql`. The deleted rows are SQLite state that the model does not represent.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb

@[local step]
private theorem from_residual_same_spec {T E : Type}
    (r : core.result.Result Never E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame E) r
      ⦃ (res : core.result.Result T E) =>
        match r with
        | .Ok x => nomatch x
        | .Err e => res = .Err e ⦄ := by
  cases r with
  | Ok x => cases x
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]

/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeystoreDB}::delete_received_grants`**

boundary(rusqlite::Connection::execute): the statement pins the SQL text
`DELETE FROM persistent.grant WHERE cast ( (grantee/100000) as int) = ?;`, its one parameter
`user`, and the outcome of the call. The grant table is SQLite state that the model does not
represent: no statement says which rows were deleted.
conditional: if the statement runs and returns the number `n` of deleted rows, the result is `Ok b`
with `b` true exactly when `n` is not zero. If the statement returns an error `x`, the result is an
`Err e` whose root cause is the root cause of the `rusqlite` error `x` (`rootSql x`).
Hypotheses: `TxDerefSpec conn` (`deref` of the transaction gives its connection `conn tx`);
`AID_USER_OFFSET` is 100000 (`AidUserOffsetSpec`); `to_owned`, `to_string`, `push_str` and `deref`
build and view the text; `format` of the context message does not panic; `execute` on `conn tx`,
with the text `sv` and the parameter `user`, returns, and the cause chain of an error `x` that it
returns can be walked (`walksSql x`: the walk ends and gives the same causes every time,
idealisation I3); the `context` assumption for a `rusqlite` error (with the observation
`walksSql`).
message text not specified (idealisation I6)
Intent: the caller `unbind_keys_for_user` (database.rs:2652) removes the grants that the apps of
the user received, and the test `test_unbind_keys_for_user_removes_received_grants`
(database/tests.rs:2132) checks that they are gone; on an error the caller propagates the error
with a context. -/
@[step]
theorem delete_received_grants_spec (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (user : utils.AndroidUserId)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection) (sv : Str)
    (hderef : ExternalsMore.TxDerefSpec conn) (hoff : ExternalsMore.AidUserOffsetSpec)
    (hto : StrToOwnedSpec) (hstr : ExternalsMore.ToStringSpec) (hpush : StringPushStrSpec)
    (hsd : ExternalsMore.StringDerefSpec) (hfmt : AllocFmtFormatSpec)
    (hsv : sv.val = ExternalsMore.utf8Bytes deleteGrantsSql)
    (walksSql : rusqlite.error.Error → Prop)
    (hexec : executeDeleteReceivedGrants (conn tx) sv user ⦃
        (r : core.result.Result Std.Usize rusqlite.error.Error) => ∀ x, r = .Err x → walksSql x ⦄)
    (hctx : RusqliteCtxSpec walksSql rootSql root Std.Usize) :
    delete_received_grants tx user ⦃ (result : core.result.Result Bool anyhow.Error) =>
      match result with
      | .Ok b => ∃ n, executeDeleteReceivedGrants (conn tx) sv user = ok (.Ok n) ∧
          (b = true ↔ n.val ≠ 0)
      | .Err e => ∃ x, executeDeleteReceivedGrants (conn tx) sv user = ok (.Err x) ∧
          root e = rootSql x ⦄ := by
  have hoff_spec : utils.AID_USER_OFFSET ⦃ (r : Std.U32) => r = 100000#u32 ⦄ := by
    unfold utils.AID_USER_OFFSET
    step*
  have hmLen : (ExternalsMore.utf8Bytes "100000").length ≤ Std.Usize.max := by
    have h : (ExternalsMore.utf8Bytes "100000").length = 6 := by decide
    rw [h]
    scalar_tac
  have hsql : "DELETE FROM persistent.grant WHERE cast ( (grantee/" ++ "100000" ++
      ") as int) = ?;" = deleteGrantsSql := by decide
  have hlen : (ExternalsMore.utf8Bytes deleteGrantsSql).length ≤ Std.Usize.max := by
    rw [← hsv]
    exact sv.property
  unfold delete_received_grants
  step as ⟨c, hc⟩
  subst hc
  step as ⟨s0, hs0⟩
  subst hs0
  step with hoff_spec as ⟨off, hoff'⟩
  subst hoff'
  step as ⟨s1, hs1⟩
  have hs1' : s1 = "100000" := hs1.trans (by decide)
  subst hs1'
  step as ⟨ns, hns⟩
  step with Keystore2Verify.StepAdapters.string_push_str_spec hpush _ "100000" ns hns.symm
    as ⟨s2, hs2⟩
  subst hs2
  step as ⟨s3, hs3⟩
  subst hs3
  rw [hsql]
  step as ⟨s4, hs4⟩
  have heq : s4 = sv := Slice.ext s4 sv (hs4.trans hsv.symm)
  subst s4
  unfold executeDeleteReceivedGrants at hexec
  step with Keystore2Verify.StepAdapters.spec_with_eq hexec as ⟨r, hr, hw⟩
  step*
  cases r with
  | Ok n =>
    have hc_spec : core.result.Result.Insts.AnyhowContext.context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay
        (.Ok n) s5 ⦃ (res : core.result.Result Std.Usize anyhow.Error) => res = .Ok n ⦄ := by
      rw [hctx.1 (Or.inl rfl) n s5, WP.spec_ok]
    step with hc_spec as ⟨r1, hr1⟩
    subst hr1
    unfold core.result.Result.Insts.CoreOpsTry.branch
    step*
    refine ⟨n, hr, ?_⟩
    simp only [bne_iff_ne]
    exact ⟨fun h hz => h (UScalar.val_eq_imp n _ (by simpa using hz)),
      fun h hz => h (by simp [hz])⟩
  | Err x =>
    obtain ⟨e, he, hre⟩ := hctx.2 x s5 (hw x rfl)
    have hc_spec : core.result.Result.Insts.AnyhowContext.context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay
        (.Err x) s5 ⦃ (res : core.result.Result Std.Usize anyhow.Error) => res = .Err e ⦄ := by
      rw [he, WP.spec_ok]
    step with hc_spec as ⟨r1, hr1⟩
    subst r1
    step as ⟨cf, hcf⟩
    subst cf
    step*
    subst_vars
    exact ⟨x, hr, hre⟩

end keystore2.database.KeystoreDB
