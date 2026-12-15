import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.SpecStyle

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

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::delete_received_grants`**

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
  let pre := "DELETE FROM persistent.grant WHERE cast ( (grantee/"
  let suffix := ") as int) = ?;"
  let middle := "100000"
  have hprefix := hto (toStr "DELETE FROM persistent.grant WHERE cast ( (grantee/") pre
    (by simp only [ExternalsMore.utf8Bytes, toStr, pre]; decide +kernel)
  have hoff' : utils.AID_USER_OFFSET = ok 100000#u32 := by rw [utils.AID_USER_OFFSET]; exact hoff
  have hn := hstr.2.2.2 (100000#u32)
  change alloc.string.ToString.Blanket.to_string U32.Insts.CoreFmtDisplay 100000#u32 = ok middle at hn
  have hmLen : (ExternalsMore.utf8Bytes middle).length ≤ Std.Usize.max := by
    have h : (ExternalsMore.utf8Bytes middle).length = 6 := by decide
    rw [h]
    scalar_tac
  obtain ⟨ns, hns, hnb⟩ := hsd middle hmLen
  have hp := hpush pre middle ns hnb.symm
  have hsuf := hpush (pre ++ middle) suffix (toStr ") as int) = ?;")
    (by simp only [ExternalsMore.utf8Bytes, toStr, suffix]; decide +kernel)
  have hsql : pre ++ middle ++ suffix = deleteGrantsSql := by decide
  have hlen : (ExternalsMore.utf8Bytes deleteGrantsSql).length ≤ Std.Usize.max := by
    rw [← hsv]; exact sv.property
  obtain ⟨s, hs, hbs⟩ := hsd deleteGrantsSql hlen
  have heq : s = sv := Slice.ext s sv (hbs.trans hsv.symm)
  subst s
  obtain ⟨msg, hmsg⟩ := hfmt ()
  obtain ⟨r, hr, hw⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hexec
  have hd := hderef tx
  unfold executeDeleteReceivedGrants at hr
  cases r with
  | Ok n =>
    have hc := hctx.1 (Or.inl rfl) n msg
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Ok (n != 0#usize)) ?_ ⟨n, hr, ?_⟩
    · simp [delete_received_grants, hd, hprefix, hoff', hn, hns, hp, hsuf, hsql, hs,
        hr, core.fmt.rt.Argument.new_debug, core.fmt.Arguments.new,
        core.hint.must_use]
      erw [bind_ok, bind_ok, hmsg, bind_ok, hc, bind_ok]
      simp [core.result.Result.Insts.CoreOpsTry.branch]
    · simp only [bne_iff_ne]
      exact ⟨fun h hz => h (UScalar.val_eq_imp n _ (by simpa using hz)),
        fun h hz => h (by simp [hz])⟩
  | Err x =>
    obtain ⟨e, he, hre⟩ := hctx.2 x msg (hw x rfl)
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Err e) ?_ ⟨x, hr, hre⟩
    simp [delete_received_grants, hd, hprefix, hoff', hn, hns, hp, hsuf, hsql, hs,
        hr, core.fmt.rt.Argument.new_debug, core.fmt.Arguments.new,
        core.hint.must_use]
    erw [bind_ok, bind_ok, hmsg, bind_ok, he, bind_ok]
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]

end keystore2.database.KeystoreDB
