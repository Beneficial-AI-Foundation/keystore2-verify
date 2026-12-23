/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.DatabaseKeystoreDb.Pragma

/-!
# Regression test: `KeystoreDB::pragma` widened name and `FromSql` domain

The previous `KeystoreDB::pragma_spec` restricted callers to `PragmaRead inst names` and
`pname ∈ names` (only `pragmaI32Names` at `i32` and `pragmaStringNames` at `String`). That
excluded both unlisted pragmas (such as `"user_version = 11"` at `i32`, which returns no row) and
type-mismatched pragma reads (such as `"journal_mode"` at `i32`, which fails with a conversion
error).

This file checks:
1. The previous allowlists exclude `"user_version = 11"` (from both lists) and `"journal_mode"`
   (from `pragmaI32Names`).
2. The widened `pragma_spec` applies directly to `"user_version = 11"` at `i32` with `noRow`,
   proving `db1 = self` and an `Err` of root class `other`.
3. The widened `pragma_spec` applies directly to `"journal_mode"` at `i32` when column 0 fails
   `FromSql`, ruling out `Ok 0#i32`.
4. The polymorphic pragma `QueryRowAssumption` contract is satisfiable for every `FromSql`
   instance and arbitrary pragma name.
-/

namespace Keystore2Verify.Tests.DatabasePragmaWideDomain
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open database.KeystoreDB.pragma.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultTError → pragmaRow

/-- Against the previous allowlists: `"user_version = 11"` is excluded from both `pragmaI32Names`
and `pragmaStringNames`, and `"journal_mode"` is excluded from `pragmaI32Names`. -/
theorem old_allowlists_reject_unlisted_and_mismatched :
    "user_version = 11" ∉ pragmaI32Names ∧
    "journal_mode" ∉ pragmaI32Names ∧
    "user_version = 11" ∉ pragmaStringNames :=
  ⟨by decide, by decide, by decide⟩

/-- Against the updated `pragma_spec`: calling `pragma::<i32>` with `"user_version = 11"` when
SQLite returns no row yields `db1 = self` and `Err e` with `root e = ErrRoot.other`. -/
theorem new_spec_accepts_set_user_version
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) («name» sv : Str)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec) (hsd : ExternalsMore.StringDerefSpec)
    (hfmt : AllocFmtFormatSpec)
    (hnm : ExternalsMore.utf8Bytes "user_version = 11" = «name».val)
    (hsv : sv.val = ExternalsMore.utf8Bytes (pragmaSql "user_version = 11"))
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock self.conn)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteCtxSpec walksSql rootSql root Std.I32)
    (hno : foundU self.conn sv = some .noRow) (hw : walksSql noRows) :
    database.KeystoreDB.pragma I32.Insts.RusqliteTypesFrom_sqlFromSql self «name» ⦃
        ((res : core.result.Result Std.I32 anyhow.Error), (db1 : database.KeystoreDB)) =>
      db1 = self ∧ ∃ e, res = .Err e ∧ root e = ErrRoot.other ⦄ := by
  refine WP.spec_mono
    (database.KeystoreDB.pragma_spec rootSql root I32.Insts.RusqliteTypesFrom_sqlFromSql self
      «name» "user_version = 11" sv stock foundS foundU noRows hto hpush hsd hfmt hnm hsv hq hconn
      walksSql hctx (by rw [hno]; exact Option.some_ne_none _)
      (fun _ h => by rw [hno] at h; cases h) (fun _ => hw)
      (fun _ h => by rw [hno] at h; cases h)) ?_
  rintro ⟨res, db1⟩ ⟨hdb, hpost⟩
  refine ⟨hdb, ?_⟩
  cases res with
  | Ok _ =>
    obtain ⟨_, hrow, _⟩ := hpost
    rw [hno] at hrow
    cases hrow
  | Err e =>
    rcases hpost with ⟨_, _, hrow, _, _⟩ | ⟨_, hr⟩ | ⟨_, hfail, _⟩
    · rw [hno] at hrow; cases hrow
    · exact ⟨e, rfl, hr⟩
    · rw [hno] at hfail; cases hfail

/-- Against the updated `pragma_spec`: calling `pragma::<i32>` with `"journal_mode"` when the row
reader returns a conversion error rules out `Ok 0#i32` and yields `Err e` with `root e = other`. -/
theorem new_spec_rules_out_ok_zero_on_journal_mode_i32
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) («name» sv : Str)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (hto : StrToOwnedSpec) (hpush : StringPushStrSpec) (hsd : ExternalsMore.StringDerefSpec)
    (hfmt : AllocFmtFormatSpec)
    (hnm : ExternalsMore.utf8Bytes "journal_mode" = «name».val)
    (hsv : sv.val = ExternalsMore.utf8Bytes (pragmaSql "journal_mode"))
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock self.conn)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteCtxSpec walksSql rootSql root Std.I32)
    (row : rusqlite.row.Row) (sqlErr : rusqlite.error.Error)
    (hrowFound : foundU self.conn sv = some (.row row))
    (hreadErr : (pragmaRow I32.Insts.RusqliteTypesFrom_sqlFromSql).call_once () row =
      ok (.Err sqlErr))
    (hwalkErr : walksSql sqlErr) (hrootErr : rootSql sqlErr = ErrRoot.other) :
    database.KeystoreDB.pragma I32.Insts.RusqliteTypesFrom_sqlFromSql self «name» ⦃
        ((res : core.result.Result Std.I32 anyhow.Error), (db1 : database.KeystoreDB)) =>
      db1 = self ∧ res ≠ .Ok 0#i32 ∧ ∃ e, res = .Err e ∧ root e = ErrRoot.other ⦄ := by
  refine WP.spec_mono
    (database.KeystoreDB.pragma_spec rootSql root I32.Insts.RusqliteTypesFrom_sqlFromSql self
      «name» "journal_mode" sv stock foundS foundU noRows hto hpush hsd hfmt hnm hsv hq hconn
      walksSql hctx (by rw [hrowFound]; exact Option.some_ne_none _)
      (fun r hr => by
        rw [hrowFound] at hr
        cases Option.some.inj hr
        exact Keystore2Verify.SpecStyle.spec_of_ok hreadErr (fun x hx => by
          cases hx; exact hwalkErr))
      (fun h => by rw [hrowFound] at h; cases h)
      (fun _ h => by rw [hrowFound] at h; cases h)) ?_
  rintro ⟨res, db1⟩ ⟨hdb, hpost⟩
  refine ⟨hdb, ?_⟩
  cases res with
  | Ok _ =>
    obtain ⟨r, hr, hok⟩ := hpost
    rw [hrowFound] at hr
    cases Option.some.inj hr
    have hcontra := Result.ok_injective (hok.symm.trans hreadErr)
    cases hcontra
  | Err e =>
    refine ⟨(fun h => nomatch h), e, rfl, ?_⟩
    rcases hpost with ⟨r, x, hr, hx, hre⟩ | ⟨hno, _⟩ | ⟨_, hf, _⟩
    · rw [hrowFound] at hr
      cases Option.some.inj hr
      have hxeq := Result.ok_injective (hx.symm.trans hreadErr)
      cases hxeq
      exact hre.trans hrootErr
    · rw [hrowFound] at hno; cases hno
    · rw [hrowFound] at hf; cases hf

/-- Consistency: the polymorphic pragma `QueryRowAssumption` contract is satisfiable for any
`FromSql` instance and arbitrary pragma name. -/
theorem premises_consistent (stock : rusqlite.Connection → Prop)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    {T : Type} (inst : rusqlite.types.from_sql.FromSql T) :
    ∃ qr, QueryRowAssumption (pragmaRow inst)
      (fun c sql (_ : Unit) => KeystoreConn stock c ∧
        ∃ nm : String, sql.val = ExternalsMore.utf8Bytes (pragmaSql nm))
      (fun c sql (_ : Unit) => foundU c sql) noRows qr := by
  refine ⟨fun c sql _ f => match foundU c sql with
    | some (.row r) => (pragmaRow inst).call_once f r
    | some (.failed x) => ok (.Err x)
    | some .noRow => ok (.Err noRows)
    | none => fail .panic, fun c sql _ _ _ => ?_⟩
  refine ⟨fun r hr => by simp only [hr], fun _ x hx => by simp only [hx],
    fun _ hn => by simp only [hn], fun hnone _ hy => by simp [hnone] at hy⟩

end Keystore2Verify.Tests.DatabasePragmaWideDomain
