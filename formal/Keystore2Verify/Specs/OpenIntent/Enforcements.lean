/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements

/-!
# Open intent statements for `Enforcements`

Each `def` here states an intended behaviour as a `Prop`. None has a proof, and no theorem assumes
any of them. The proved statements about the same functions are in `Proofs/`.
-/

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open std.thread.local
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open enforcements.AuthInfo.after_finish.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError → afterFinishOnce
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut
open android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode

/-- boundary(KeystoreDB::check_and_update_key_usage_count): the result of a committed use
reflects unsigned consumption of one unit of the KeyMint allowance on the database returned by the
transaction, together with last-use key removal and GC notification, without imposing the signed
SQL update rule. The hypothesis `hobs : run = usageCountObservation` binds `run` to the actual
input and returned database independently of the signed SQL update rule.
Intent: database.rs:2299-2302, Tag.aidl:61, database/tests.rs:736.
open: verification of this intended behaviour is incomplete
-/
def usage_count_commit_accounted_intent : Prop :=
  ∀ (run : UsageCountObservation database.KeystoreDB)
    (_hobs : run = usageCountObservation)
    (stock tables : rusqlite.Connection → Prop) (db db' : database.KeystoreDB) (key : Std.I64)
    (r : core.result.Result Unit anyhow.Error) (input : UsageCountCommit)
    (_domain : UsageStore stock tables db)
    (_observed : run.first db key = .committed input)
    (_ret : database.KeystoreDB.check_and_update_key_usage_count db key = ok (r, db')),
    r = .Ok () ∧ UsageCommitAccounted input db.gc.isSome (run.effects db' key)

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::AuthInfo}::after_finish::{impl
core::ops::function::FnOnce<(&'_1 core::cell::RefCell<keystore2::database::KeystoreDB>,),
core::result::Result<(), anyhow::Error>> for
keystore2::enforcements::{keystore2::enforcements::AuthInfo}::after_finish::{closure}<'_0>}::
call_once`**

boundary(RefMut::deref_mut): the guard supplies the database for the successful use.
dropped write: the transaction returns the updated database. The translation discards the guard's
write-back into the borrowed `RefCell`, so the postcondition observes that returned database.
The returned database records coherent unsigned consumption of one unit of the key's usage allowance
without imposing the signed SQL update rule; `hobs : run = usageCountObservation` binds `run` to
the actual input and returned database independently of the signed SQL update rule.
The final use also removes the key and signals an installed collector after deletion.
Intent: enforcements.rs:316-329, database.rs:2299-2302, database/tests.rs:736.
open: verification of this intended behaviour is incomplete
-/
def after_finish_closure_used_intent : Prop :=
  ∀ (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot) (_hctx : AnyWalkedStrCtxSpec walks root Unit)
    (run : UsageCountObservation database.KeystoreDB)
    (_hobs : run = usageCountObservation)
    (stock tables : rusqlite.Connection → Prop)
    (key_id : Std.I64) (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (_hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (_hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result Unit anyhow.Error) (kd' : database.KeystoreDB)
    (_hcall : database.KeystoreDB.check_and_update_key_usage_count kd key_id = ok (r, kd'))
    (input : UsageCountCommit) (_standard : UsageStore stock tables kd)
    (_hrun : run.first kd key_id = .committed input),
    afterFinishOnce.call_once key_id c ⦃ (result : core.result.Result Unit anyhow.Error) =>
      result = .Ok () ∧
      UsageCommitAccounted input kd.gc.isSome (run.effects kd' key_id) ⦄

end Keystore2Verify.Enforcements
