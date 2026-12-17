/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Utils
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorems for `keystore2::utils::AppUid`

`AppUid` is a newtype for a signed integer, the uid of an app. Its derived `PartialEq`, `Clone`,
`Ord` and `PartialOrd` implementations never fail. `AppUid::owning_user` gives the Android user of
a uid, and `AppUid::calling` the uid of the caller of the current Binder transaction.

Source: "keystore2/src/utils.rs"
-/

namespace keystore2.utils.AppUid.Insts.CoreCmpPartialEqAppUid
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::utils::{impl core::cmp::PartialEq<keystore2::utils::AppUid> for
keystore2::utils::AppUid}::eq`**

exact: `AppUid::eq` never fails and returns `true` exactly when the two numbers
are equal. -/
@[step]
theorem eq_spec (self other : utils.AppUid) :
    eq self other ⦃ (result : Bool) =>
      result = decide (self = other) ⦄ := by
  unfold eq
  step*

end keystore2.utils.AppUid.Insts.CoreCmpPartialEqAppUid

namespace keystore2.utils.AppUid.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::utils::{impl core::clone::Clone for keystore2::utils::AppUid}::clone`**

exact: `AppUid::clone` never fails and returns its argument. -/
@[step]
theorem clone_spec (self : utils.AppUid) :
    clone self ⦃ (result : utils.AppUid) =>
      result = self ⦄ := by
  unfold clone
  step*

end keystore2.utils.AppUid.Insts.CoreCloneClone

namespace keystore2.utils.AppUid.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

/-- **Spec theorem for `keystore2::utils::{impl core::cmp::Ord for keystore2::utils::AppUid}::cmp`**

exact: `AppUid::cmp` never fails. It compares the two numbers as signed integers. -/
@[step]
theorem cmp_spec (self other : utils.AppUid) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄ := by
  unfold cmp
  step*

end keystore2.utils.AppUid.Insts.CoreCmpOrd

namespace keystore2.utils.AppUid.Insts.CoreCmpPartialOrdAppUid
open Aeneas Aeneas.Std Result

/-- **Spec theorem for
`keystore2::utils::{impl core::cmp::PartialOrd<keystore2::utils::AppUid> for
keystore2::utils::AppUid}::partial_cmp`**

exact: `AppUid::partial_cmp` never fails and returns `Some` of the signed comparison of
the two numbers. -/
@[step]
theorem partial_cmp_spec (self other : utils.AppUid) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄ := by
  unfold partial_cmp
  step*

end keystore2.utils.AppUid.Insts.CoreCmpPartialOrdAppUid

namespace keystore2.utils.AppUid
open Aeneas Aeneas.Std Result
open Keystore2Verify.Utils

attribute [local step] UScalar.hcast_inBounds_spec

/-- **Spec theorem for `keystore2::utils::{keystore2::utils::AppUid}::owning_user`**

conditional: `AppUid::owning_user` returns the Android user of the uid: the low 32 bits of
the uid (the uid modulo 2^32, as Rust's `as u32`) divided by 100000, the number of uids of one
user. The quotient is at most 42949, so the final `as i32` does not wrap. Hypothesis: the
assumption about `multiuser_get_user_id`.
Intent: the doc comment utils.rs:82 (the user, or human profile, of the uid) and the Android user
partition of `multiuser_get_user_id` (`uid / AID_USER_OFFSET`,
fvs-harness/util/rustutils/src/lib.rs:84-91, as Android's `cutils/multiuser.h`); the caller
`KeystoreDB::delete_received_grants` (database.rs:2485-2494) uses the same partition in SQL. -/
@[step]
theorem owning_user_spec (self : utils.AppUid) (hmu : MultiuserGetUserIdSpec) :
    owning_user self ⦃ (result : utils.AndroidUserId) =>
      result.val = self.val % 2 ^ 32 / 100000 ⦄ := by
  unfold owning_user
  have := fun x => Keystore2Verify.SpecStyle.spec_iff_ok.mpr (hmu x)
  step*
  scalar_tac

/-- **Spec theorem for `keystore2::utils::{keystore2::utils::AppUid}::calling`**

boundary(binder::ThreadState::get_calling_uid): the statement pins the outcome of the read of
the calling uid of the current Binder transaction (one read per statement, idealisation I3).
conditional: if `ThreadState::get_calling_uid` returns `ok u`, then `AppUid::calling`
returns the same number as an `i64`, so a value in `[0, 2^32)`. Hypothesis: the outcome of
the external call (`hcall`).
Intent: the doc comment utils.rs:87 (the calling uid for the current thread) and the code
utils.rs:89 (`ThreadState::get_calling_uid() as i64`, a widening of the `u32`). -/
@[step]
theorem calling_spec (u : Std.U32) (hcall : binder.ThreadState.get_calling_uid = ok u) :
    calling ⦃ (result : utils.AppUid) =>
      result.val = u.val ⦄ := by
  unfold calling
  have := Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hcall
  step*

end keystore2.utils.AppUid
