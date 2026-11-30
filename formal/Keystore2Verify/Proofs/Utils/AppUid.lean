import Keystore2Verify.Specs.Defs.Utils

namespace Keystore2Verify.Utils
open Aeneas Aeneas.Std Result keystore2
open rustutils.android.users renaming multiuser_get_user_id → multiuserGetUserId
open utils.AppUid.Insts
open CoreCmpPartialEqAppUid renaming eq → appUidEq
open CoreCloneClone renaming clone → appUidClone
open CoreCmpOrd renaming cmp → appUidCmp
open CoreCmpPartialOrdAppUid renaming partial_cmp → appUidPartialCmp

/-- exact: `AppUid::eq` never fails and returns `true` exactly when the two numbers
are equal. -/
theorem appUid_eq (x y : utils.AppUid) :
    appUidEq x y = ok (decide (x = y)) := by
  sorry

/-- exact: `AppUid::clone` never fails and returns its argument. -/
theorem appUid_clone (x : utils.AppUid) : appUidClone x = ok x := by
  sorry

/-- exact: `AppUid::cmp` never fails. It compares the two numbers as signed integers. -/
theorem appUid_cmp (x y : utils.AppUid) :
    appUidCmp x y = ok (compare x.val y.val) := by
  sorry

/-- exact: `AppUid::partial_cmp` never fails and returns `Some` of the signed comparison of
the two numbers. -/
theorem appUid_partial_cmp (x y : utils.AppUid) :
    appUidPartialCmp x y = ok (some (compare x.val y.val)) := by
  sorry

/-- conditional: `AppUid::owning_user` returns the Android user of the uid: the low 32 bits of
the uid (the uid modulo 2^32, as Rust's `as u32`) divided by 100000, the number of uids of one
user. The quotient is at most 42949, so the final `as i32` does not wrap. Hypothesis: the
assumption about `multiuser_get_user_id`.
Intent: the doc comment utils.rs:82 (the user, or human profile, of the uid) and the Android user
partition of `multiuser_get_user_id` (`uid / AID_USER_OFFSET`,
fvs-harness/util/rustutils/src/lib.rs:84-91, as Android's `cutils/multiuser.h`); the caller
`KeystoreDB::delete_received_grants` (database.rs:2485-2494) uses the same partition in SQL. -/
theorem AppUid_owning_user (hmu : MultiuserGetUserIdSpec) (self : utils.AppUid) :
    ∃ r, utils.AppUid.owning_user self = ok r ∧ r.val = self.val % 2 ^ 32 / 100000 := by
  sorry

/-- boundary(binder::ThreadState::get_calling_uid): the statement pins the outcome of the read of
the calling uid of the current Binder transaction (one read per statement, idealisation I3).
conditional: if `ThreadState::get_calling_uid` returns `ok u`, then `AppUid::calling`
returns the same number as an `i64`, so a value in `[0, 2^32)`. Hypothesis: the outcome of
the external call (`hcall`).
Intent: the doc comment utils.rs:87 (the calling uid for the current thread) and the code
utils.rs:89 (`ThreadState::get_calling_uid() as i64`, a widening of the `u32`). -/
theorem AppUid_calling (u : Std.U32) (hcall : binder.ThreadState.get_calling_uid = ok u) :
    ∃ r, utils.AppUid.calling = ok r ∧ r.val = u.val := by
  sorry

end Keystore2Verify.Utils
