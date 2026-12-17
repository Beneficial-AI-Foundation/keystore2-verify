/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Enforcements
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters

/-!
# Spec theorems for `AuthInfo::after_finish`

`after_finish` is the hook that runs when an operation has finished. If the key has a usage
limit, it updates the use counter of the key in the thread-local database through a closure
that `LocalKey::with` runs. The spec theorem of `after_finish` says when it returns `Ok ()` and
when it passes on the error of the closure; the spec theorem of the closure says what it returns
for a key with no allowance left and for a failed transaction. The statement about a committed
use stays separate (open), and the statements about a panic stay equations.

Source: "keystore2/src/enforcements.rs"
-/

namespace Keystore2Verify.Enforcements
open Aeneas Aeneas.Std Result keystore2
open std.thread.local
open Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open enforcements.AuthInfo.after_finish.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError → afterFinishOnce
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut
open android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode

/-! When the key has a usage limit, `after_finish` runs a closure on the thread-local database
through `LocalKey::with`. The wrapper statements take the assumption about `with` (`DbWithSpec`,
with the observation `cell` of the thread's database cell) and the outcome of the closure on that
cell. The closure statements use the contract for `check_and_update_key_usage_count` for the
return status and the lifecycle effects. The usage accounting obligation refers to the same
commit. The closure discards the database that the update returns and
the write-back of its `RefCell` borrow (idealisation I2). The committed usage update, including
last-use removal and the notification decision, is observed on the returned database. -/

/-- conditional: if the key has the usage limit `some key_id`, the thread's database is the cell
`c`, and the closure fails with `er` on `c` (a panic, for example on a cell that is already
borrowed, `after_finish_closure_borrow_panics`), `after_finish` fails with `er`. Hypotheses: the
outcome of `globals::DB`, the assumption about `LocalKey::with` with `cell lk = some c`, and the
failure of the closure.
Intent: the closure is called through `LocalKey::with` (enforcements.rs:324-328), which passes a
panic of its closure on. -/
theorem auth_info_after_finish_closure_fails
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (self : enforcements.AuthInfo) (key_id : Std.I64)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (c : core.cell.RefCell database.KeystoreDB) (er : Error)
    (h : self.key_usage_limited = some key_id) (hdb : globals.DB = ok lk)
    (hcell : cell lk = some c)
    (hcl : afterFinishOnce.call_once key_id c = fail er) :
    enforcements.AuthInfo.after_finish self = fail er := by
  simp [enforcements.AuthInfo.after_finish, h, hdb, (hwith.1 lk key_id).2 c hcell, hcl]

/-- conditional: if the key has the usage limit `some key_id` and the access to the thread's
database panics (`cell lk = none`: its initialiser panics because the database cannot be opened or
cleaned up, globals.rs:68-91), `after_finish` panics, before the closure runs. Hypotheses: the
outcome of `globals::DB` and the assumption about `LocalKey::with` (`DbWithSpec`).
Intent: the initialiser of `DB` panics on these failures (globals.rs:69, 77, 85), and
`LocalKey::with` passes the panic on. -/
theorem auth_info_after_finish_tls_panics
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (hwith : DbWithSpec cell)
    (self : enforcements.AuthInfo) (key_id : Std.I64)
    (lk : LocalKey (core.cell.RefCell database.KeystoreDB))
    (h : self.key_usage_limited = some key_id) (hdb : globals.DB = ok lk)
    (hcell : cell lk = none) :
    enforcements.AuthInfo.after_finish self = fail Error.panic := by
  simp [enforcements.AuthInfo.after_finish, h, hdb, (hwith.1 lk key_id).1 hcell]

/-- dropped write: the closure of `after_finish` panics when the database cell `c` is already
borrowed (`RefCell::borrow_mut` panics with `BorrowMutError`, enforcements.rs:325); this happens
only if the closure runs inside another borrow of the same cell on this thread. The write-back of
the borrow is discarded by the translation (idealisation I2). Hypothesis: the outcome of
`borrow_mut` on `c`.
Intent: `RefCell::borrow_mut` panics on a cell that is already borrowed (core/src/cell.rs). -/
theorem after_finish_closure_borrow_panics (key_id : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = fail Error.panic) :
    afterFinishOnce.call_once key_id c = fail Error.panic := by
  open enforcements.AuthInfo.after_finish.closure.Insts in
  simp [CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError.call_once, hb]

/-- boundary(KeystoreDB::check_and_update_key_usage_count): the result of a committed use
reflects unsigned consumption of one unit of the KeyMint allowance on the database returned by the
transaction, together with last-use key removal and GC notification, without imposing the signed
SQL update rule. The hypothesis `hobs : run = usageCountObservation` binds `run` to the actual
input and returned database independently of the signed SQL update rule.
Intent: database.rs:2299-2302, Tag.aidl:61, database/tests.rs:736.
open: verification of this intended behaviour is incomplete
-/
theorem usage_count_commit_accounted (run : UsageCountObservation database.KeystoreDB)
    (hobs : run = usageCountObservation)
    (stock tables : rusqlite.Connection → Prop) (db db' : database.KeystoreDB) (key : Std.I64)
    (r : core.result.Result Unit anyhow.Error) (input : UsageCountCommit)
    (domain : UsageStore stock tables db)
    (observed : run.first db key = .committed input)
    (ret : database.KeystoreDB.check_and_update_key_usage_count db key = ok (r, db')) :
    r = .Ok () ∧ UsageCommitAccounted input db.gc.isSome (run.effects db' key) := by
  sorry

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
theorem after_finish_closure_used (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot) (hctx : AnyWalkedStrCtxSpec walks root Unit)
    (run : UsageCountObservation database.KeystoreDB)
    (hobs : run = usageCountObservation)
    (stock tables : rusqlite.Connection → Prop)
    (key_id : Std.I64) (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result Unit anyhow.Error) (kd' : database.KeystoreDB)
    (hcall : database.KeystoreDB.check_and_update_key_usage_count kd key_id = ok (r, kd'))
    (input : UsageCountCommit) (standard : UsageStore stock tables kd)
    (hrun : run.first kd key_id = .committed input) :
    afterFinishOnce.call_once key_id c ⦃ (result : core.result.Result Unit anyhow.Error) =>
      result = .Ok () ∧
      UsageCommitAccounted input kd.gc.isSome (run.effects kd' key_id) ⦄ := by
  sorry

/-- boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: if `check_and_update_key_usage_count` fails with `er` on the database `kd` behind
the borrow of `c` (a panic, for example while its watch point is armed, database.rs:2304,
idealisation I8), the closure of `after_finish` fails with `er`. The write-back of the borrow is
discarded (idealisation I2). Hypotheses: the outcomes of `borrow_mut` on `c`, of `deref_mut` of the
borrow (`kd`) and of `check_and_update_key_usage_count`.
Intent: enforcements.rs:324-328 (the closure does not catch a panic of the update). -/
theorem after_finish_closure_update_fails (key_id : Std.I64)
    (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2)) (er : Error)
    (hcall : database.KeystoreDB.check_and_update_key_usage_count kd key_id = fail er) :
    afterFinishOnce.call_once key_id c = fail er := by
  open enforcements.AuthInfo.after_finish.closure.Insts in
  simp [CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError.call_once,
    hb, hd, hcall]

end Keystore2Verify.Enforcements

namespace keystore2.enforcements.AuthInfo
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open Keystore2Verify.Enforcements Keystore2Verify.SpecStyle
open std.thread.local
open after_finish.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError → afterFinishOnce

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::AuthInfo}::after_finish`**

boundary(globals::DB): when the key has a usage limit, the statement pins the outcome `lk` of `DB`
and the thread's database cell `c` behind it; which database the thread holds (its initialiser opens
and cleans it up on the first access of the thread, globals.rs:68-91) is ambient state that the
model does not represent.
dropped write: the closure updates the use counter on the database behind the `RefMut` borrow of
`c`; the database that the update returns and the write-back of the borrow are discarded
(idealisation I2, BD-024), so no statement claims the counter that the cell holds afterwards.
conditional: if the key has no usage limit, `after_finish` returns `Ok ()`; in the Rust source
this path does not touch the database. If the key has the usage limit `some key_id` and the
thread's database is the cell `c`, `after_finish` runs the closure that updates the use counter
on `c`: if the closure returns `Ok`, `after_finish` returns `Ok ()`; if it returns the error `e`,
`after_finish` returns an error with the same root cause as `e`: for an exhausted key,
`Km(INVALID_KEY_BLOB)`; for a transaction attempt that failed with an error of root cause `c'`,
such as an SQLite error, that root cause (the spec theorem of the closure,
`AuthInfo.after_finish.closure.Insts.
CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError.call_once_spec`,
and `after_finish_closure_used`).
Hypotheses, only when the key has a usage limit `some key_id`: the assumption about
`LocalKey::with` (`DbWithSpec`, with the observation `cell` of the thread's database cell); the
shared assumptions about `from_str_nonconst` and `format`; that `globals::DB` returns `lk`, that
`cell lk = some c` and that the closure on `key_id` and `c` returns `r`; and the pointwise
`context` pre-condition `StringCtxKeeps root r` at the outer call (it follows from
`AnyWalkedCtxSpec` on an `Ok`, and on an error whose cause chain can be walked). The panics of the
access to the thread's database and of the closure are the equations
`auth_info_after_finish_tls_panics` and `auth_info_after_finish_closure_fails`.
Intent: the doc comment enforcements.rs:316-319 (the hook updates the use counter of a limited use
key after a successful finish); the test
`test_check_and_update_key_usage_count_with_exhausted_limited_use_key` (database/tests.rs:759),
where the update of an exhausted key fails with `INVALID_KEY_BLOB`; the error is passed on with a
context (enforcements.rs:324-329). -/
@[step]
theorem after_finish_spec (root : anyhow.Error → ErrRoot)
    (cell : LocalKey (core.cell.RefCell database.KeystoreDB) →
      Option (core.cell.RefCell database.KeystoreDB))
    (self : AuthInfo)
    (hlimited : ∀ key_id, self.key_usage_limited = some key_id →
      DbWithSpec cell ∧ CoreFmtArgumentsFromStrNonconstSpec ∧ AllocFmtFormatSpec ∧
      ∃ lk c r, globals.DB = ok lk ∧ cell lk = some c ∧
        afterFinishOnce.call_once key_id c = ok r ∧ StringCtxKeeps root r) :
    after_finish self ⦃ (result : core.result.Result Unit anyhow.Error) =>
      (self.key_usage_limited = none → result = .Ok ()) ∧
      (∀ key_id lk c, self.key_usage_limited = some key_id → globals.DB = ok lk →
        cell lk = some c →
        (afterFinishOnce.call_once key_id c = ok (.Ok ()) → result = .Ok ()) ∧
        (∀ e, afterFinishOnce.call_once key_id c = ok (.Err e) →
          ∃ e', result = .Err e' ∧ root e' = root e)) ⦄ := by
  unfold after_finish
  cases hlim : self.key_usage_limited with
  | none =>
    step*
  | some key_id =>
    obtain ⟨hwith, hfrom, hfmt, lk, c, r, hdb, hcell, hcl, hctx⟩ := hlimited key_id hlim
    have hw : LocalKey.with afterFinishOnce lk key_id = ok r := by
      rw [(hwith.1 lk key_id).2 c hcell]; exact hcl
    step with spec_eq_iff_ok.mpr hdb as ⟨lk', hlk'⟩
    subst hlk'
    step with spec_eq_iff_ok.mpr hw as ⟨r', hr'⟩
    subst hr'
    step*
    subst s1_post
    cases r' with
    | Ok u =>
      cases u
      step with spec_eq_iff_ok.mpr (hctx s1) as ⟨res, hres⟩
      subst hres
      step as ⟨cf, hcf⟩
      subst hcf
      step*
      refine ⟨fun h => (by cases h), fun key_id' lk' c' hk' hdb' hcell' => ?_⟩
      cases hk'
      obtain rfl := Result.ok_injective (hdb.symm.trans hdb')
      have hc' : c = c' := Option.some.inj (hcell.symm.trans hcell')
      subst hc'
      refine ⟨fun _ => trivial, fun e he => ?_⟩
      have := Result.ok_injective (hcl.symm.trans he)
      cases this
    | Err e =>
      obtain ⟨e', hctx_err, hroot⟩ := hctx s1
      step with spec_eq_iff_ok.mpr hctx_err as ⟨res, hres⟩
      subst hres
      step as ⟨cf, hcf⟩
      subst hcf
      step*
      · exact e'
      · rfl
      · refine ⟨fun h => (by cases h), fun key_id' lk' c' hk' hdb' hcell' => ?_⟩
        cases hk'
        obtain rfl := Result.ok_injective (hdb.symm.trans hdb')
        have hc' : c = c' := Option.some.inj (hcell.symm.trans hcell')
        subst hc'
        refine ⟨fun hok => ?_, fun e_arg he_arg => ?_⟩
        · have := Result.ok_injective (hcl.symm.trans hok)
          cases this
        · have heq : core.result.Result.Err e = core.result.Result.Err e_arg :=
            Result.ok_injective (hcl.symm.trans he_arg)
          injection heq with heq
          subst heq
          exact ⟨e', result_post, hroot⟩

end keystore2.enforcements.AuthInfo

namespace keystore2.enforcements.AuthInfo.after_finish.closure.Insts
namespace CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.ExternalsMore
open Keystore2Verify.Enforcements
open core.cell.RefMut.Insts.CoreOpsDerefDerefMut renaming deref_mut → refMutDerefMut
open android_hardware_security_keymint.aidl.android.hardware.security.keymint.ErrorCode.ErrorCode

/-- **Spec theorem for
`keystore2::enforcements::{keystore2::enforcements::AuthInfo}::after_finish::{impl
core::ops::function::FnOnce<(&'_1 core::cell::RefCell<keystore2::database::KeystoreDB>,),
core::result::Result<(), anyhow::Error>> for
keystore2::enforcements::{keystore2::enforcements::AuthInfo}::after_finish::{closure}<'_0>}::
call_once`**

boundary(RefMut::deref_mut): the statement pins the database `kd` behind the borrow of the
thread's database cell (one access).
dropped write: the database `kd` behind the borrow of `c` is the one updated; the database that
the call returns and the write-back of the borrow are discarded (idealisation I2). The rollback
of a failed or exhausted attempt is an SQLite effect that no statement claims.
conditional: by the first transaction attempt of `check_and_update_key_usage_count` on `kd`, as
the observation `run` sees it. If the key `key_id` has no usage limit row, or its limit is 0 and
the decrement ran (`noLimit` or `exhausted`), the closure of `after_finish` returns an error whose
cause chain can be walked and whose root cause is `Km(INVALID_KEY_BLOB)`. If the attempt fails
with an error whose cause chain can be walked and whose root cause is `c'`
(`UsageCountAttempt.failed`: an SQLite error of the start, the read, the `UPDATE`, the removal of
the key rows or the commit, not a busy or locked one), the closure returns an error whose cause
chain can be walked and whose root cause is `c'`, not the `Km(INVALID_KEY_BLOB)` of an exhausted
key. With `AuthInfo.after_finish_spec`, `after_finish` passes that root cause on. A committed use
is the separate statement `after_finish_closure_used` (open), and the failure of the update is
the equation `after_finish_closure_update_fails`.
Hypotheses: the outcomes of `borrow_mut` on `c` and of `deref_mut` of the borrow (`kd`); that
`check_and_update_key_usage_count kd key_id` returns; that its first attempt is `noLimit`,
`exhausted` or `failed c'`; the contract for that function
(`CheckAndUpdateKeyUsageCountContract`) with the observation `run`; and the two `context`
assumptions at the `&str` message, for errors whose cause chain can be walked
(`AnyWalkedStrCtxSpec`: the root cause is kept; `AnyStrCtxKeepsWalkSpec`: the walk is kept).
Intent: the test `test_check_and_update_key_usage_count_with_exhausted_limited_use_key`
(database/tests.rs:759); the doc comment database.rs:2299-2302; the doc comment
enforcements.rs:316-319 and the `context` and `?` of enforcements.rs:324-329 (the hook passes the
error of the update on); database.rs:2306-2336 and 1597-1604 (the error of the attempt is
returned with contexts). -/
@[step]
theorem call_once_spec (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot) (hctx : AnyWalkedStrCtxSpec walks root Unit)
    (hkeep : AnyStrCtxKeepsWalkSpec walks Unit)
    (run : UsageCountObservation database.KeystoreDB) (stock tables : rusqlite.Connection → Prop)
    (hcu : CheckAndUpdateKeyUsageCountContract run stock tables walks root)
    (key_id : Std.I64) (c : core.cell.RefCell database.KeystoreDB)
    (rm : core.cell.RefMut database.KeystoreDB)
    (back : core.cell.RefMut database.KeystoreDB → Unit)
    (kd : database.KeystoreDB)
    (f1 : database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (f2 : core.cell.RefMut database.KeystoreDB → core.cell.RefMut database.KeystoreDB)
    (hb : core.cell.RefCell.borrow_mut c = ok (rm, back))
    (hd : refMutDerefMut rm = ok (kd, f1, f2))
    (r : core.result.Result Unit anyhow.Error) (kd' : database.KeystoreDB)
    (hcall : database.KeystoreDB.check_and_update_key_usage_count kd key_id = ok (r, kd'))
    (hrun : (run.first kd key_id).branch = .noLimit ∨ (run.first kd key_id).branch = .exhausted ∨
      ∃ c', (run.first kd key_id).branch = .failed c') :
    call_once key_id c ⦃ (result : core.result.Result Unit anyhow.Error) =>
      (((run.first kd key_id).branch = .noLimit ∨ (run.first kd key_id).branch = .exhausted) →
        ∃ e, result = .Err e ∧ walks e ∧ root e = ErrRoot.ks (error.Error.Km INVALID_KEY_BLOB)) ∧
      (∀ c', (run.first kd key_id).branch = .failed c' →
        ∃ e, result = .Err e ∧ walks e ∧ root e = c') ⦄ := by
  obtain ⟨hno_exh, _, hfailed, _⟩ := hcu kd key_id r kd' hcall
  unfold call_once
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hb as ⟨rm', back', hrm', _⟩
  subst hrm'
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hd as ⟨kd1, f1', f2', hkd1, _, _⟩
  subst hkd1
  step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hcall as ⟨r1, kd1', hr1, _⟩
  subst hr1
  rcases hrun with hbr | hbr | ⟨c', hbr⟩
  · obtain ⟨e, rfl, hw, hr⟩ := hno_exh (Or.inl hbr)
    obtain ⟨e', hctx_e, hroot_e⟩ := hctx.2 e (toStr "Trying to update key usage count.") hw
    have hw' := hkeep e (toStr "Trying to update key usage count.") e' hw hctx_e
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hctx_e
    refine ⟨fun _ => ⟨e', result_post, hw', by rw [hroot_e, hr]⟩, fun c' hc' => ?_⟩
    rw [hbr] at hc'; cases hc'
  · obtain ⟨e, rfl, hw, hr⟩ := hno_exh (Or.inr hbr)
    obtain ⟨e', hctx_e, hroot_e⟩ := hctx.2 e (toStr "Trying to update key usage count.") hw
    have hw' := hkeep e (toStr "Trying to update key usage count.") e' hw hctx_e
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hctx_e
    refine ⟨fun _ => ⟨e', result_post, hw', by rw [hroot_e, hr]⟩, fun c' hc' => ?_⟩
    rw [hbr] at hc'; cases hc'
  · obtain ⟨e, rfl, hw, hr⟩ := hfailed c' hbr
    obtain ⟨e', hctx_e, hroot_e⟩ := hctx.2 e (toStr "Trying to update key usage count.") hw
    have hw' := hkeep e (toStr "Trying to update key usage count.") e' hw hctx_e
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hctx_e
    refine ⟨fun h => ?_, fun c'' hc'' => ?_⟩
    · rcases h with h | h <;> (rw [hbr] at h; cases h)
    · rw [hbr] at hc''; cases hc''
      exact ⟨e', result_post, hw', by rw [hroot_e, hr]⟩

end CoreOpsFunctionFnOnceTupleShared1RefCellKeystoreDBResultTupleError
end keystore2.enforcements.AuthInfo.after_finish.closure.Insts
