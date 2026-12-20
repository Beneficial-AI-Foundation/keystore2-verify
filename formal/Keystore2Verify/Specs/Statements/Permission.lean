/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.Permission.KeyPerm
import Keystore2Verify.Proofs.Permission.KeystorePerm
import Keystore2Verify.Proofs.Permission.KeyPermSet
import Keystore2Verify.Proofs.Permission.Includes
import Keystore2Verify.Proofs.Permission.IntoIter
import Keystore2Verify.Proofs.Permission.CheckKeystorePermission
import Keystore2Verify.Proofs.Permission.CheckGrantPermission
import Keystore2Verify.Proofs.Permission.CheckKeyPermission

/-!
# Exported statements for `Permission`

The statements of `Proofs/Permission/`, restated with `recall`.
-/

namespace Keystore2Verify.Permission
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

section KeyPerm
open I32.Insts.CoreConvertFromKeyPerm renaming «from» → i32FromKeyPerm
open permission.KeyPerm.Insts
open CoreConvertFromI32 renaming «from» → keyPermFromI32
open Keystore2_selinuxClassPermission renaming «name» → keyPermName
open Keystore2_selinuxClassPermission renaming class_name → keyPermClassName
open CoreCmpPartialEqKeyPerm renaming eq → keyPermEq
open CoreCloneClone renaming clone → keyPermClone

recall key_perm_from_i32 (x : Std.I32) :
    ∃ p, keyPermFromI32 x = ok p ∧
      (x.val ∈ keyPermNumbers → keyPermValue p = x.val) ∧
      (x.val ∉ keyPermNumbers → p = permission.KeyPerm.None)

/-- info: 'Keystore2Verify.Permission.key_perm_from_i32' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_perm_from_i32


recall key_perm_into_i32 (p : permission.KeyPerm) :
    ∃ v, i32FromKeyPerm p = ok v ∧ v.val = keyPermValue p

/-- info: 'Keystore2Verify.Permission.key_perm_into_i32' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_perm_into_i32


recall key_perm_round_trip (p : permission.KeyPerm) (v : Std.I32)
    (h : i32FromKeyPerm p = ok v) :
    keyPermFromI32 v = ok p

/-- info: 'Keystore2Verify.Permission.key_perm_round_trip' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_perm_round_trip


recall key_perm_into_i32_injective (p q : permission.KeyPerm) (v : Std.I32)
    (hp : i32FromKeyPerm p = ok v)
    (hq : i32FromKeyPerm q = ok v) : p = q

/-- info: 'Keystore2Verify.Permission.key_perm_into_i32_injective' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_perm_into_i32_injective


recall key_perm_name :
    keyPermName .None = ok (toStr "none") ∧
    keyPermName .Delete = ok (toStr "delete") ∧
    keyPermName .GenUniqueId = ok (toStr "gen_unique_id") ∧
    keyPermName .GetInfo = ok (toStr "get_info") ∧
    keyPermName .Grant = ok (toStr "grant") ∧
    keyPermName .ManageBlob = ok (toStr "manage_blob") ∧
    keyPermName .Rebind = ok (toStr "rebind") ∧
    keyPermName .ReqForcedOp = ok (toStr "req_forced_op") ∧
    keyPermName .Update = ok (toStr "update") ∧
    keyPermName .Use = ok (toStr "use") ∧
    keyPermName .UseDevId = ok (toStr "use_dev_id") ∧
    keyPermName .ConvertStorageKeyToEphemeral = ok (toStr "convert_storage_key_to_ephemeral")

/-- info: 'Keystore2Verify.Permission.key_perm_name' depends on axioms: [propext, Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_perm_name


recall key_perm_name_injective (p q : permission.KeyPerm) (s : Str)
    (hp : keyPermName p = ok s) (hq : keyPermName q = ok s) : p = q

/-- info: 'Keystore2Verify.Permission.key_perm_name_injective' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_perm_name_injective


recall key_perm_class_name (p : permission.KeyPerm) :
    keyPermClassName p = ok (toStr "keystore2_key")

/-- info: 'Keystore2Verify.Permission.key_perm_class_name' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_perm_class_name


recall key_perm_clone (p : permission.KeyPerm) : keyPermClone p = ok p

/-- info: 'Keystore2Verify.Permission.key_perm_clone' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_perm_clone


recall key_perm_eq (p q : permission.KeyPerm) :
    ∃ b, keyPermEq p q = ok b ∧ (b = true ↔ p = q)

/-- info: 'Keystore2Verify.Permission.key_perm_eq' depends on axioms: [propext, Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_perm_eq


end KeyPerm

section KeystorePerm
open I32.Insts.CoreConvertFromKeystorePerm renaming «from» → i32FromKeystorePerm
open permission.KeystorePerm.Insts
open CoreConvertFromI32 renaming «from» → keystorePermFromI32
open Keystore2_selinuxClassPermission renaming «name» → keystorePermName
open Keystore2_selinuxClassPermission renaming class_name → keystorePermClassName
open CoreCmpPartialEqKeystorePerm renaming eq → keystorePermEq
open CoreCloneClone renaming clone → keystorePermClone

recall keystore_perm_from_i32 (x : Std.I32) :
    ∃ p, keystorePermFromI32 x = ok p ∧
      (x.val ∈ keystorePermNumbers → keystorePermValue p = x.val) ∧
      (x.val ∉ keystorePermNumbers → p = permission.KeystorePerm.None)

/-- info: 'Keystore2Verify.Permission.keystore_perm_from_i32' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keystore_perm_from_i32


recall keystore_perm_into_i32 (p : permission.KeystorePerm) :
    ∃ v, i32FromKeystorePerm p = ok v ∧ v.val = keystorePermValue p

/-- info: 'Keystore2Verify.Permission.keystore_perm_into_i32' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keystore_perm_into_i32


recall keystore_perm_round_trip (p : permission.KeystorePerm) (v : Std.I32)
    (h : i32FromKeystorePerm p = ok v) :
    keystorePermFromI32 v = ok p

/-- info: 'Keystore2Verify.Permission.keystore_perm_round_trip' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keystore_perm_round_trip


recall keystore_perm_into_i32_injective (p q : permission.KeystorePerm) (v : Std.I32)
    (hp : i32FromKeystorePerm p = ok v)
    (hq : i32FromKeystorePerm q = ok v) : p = q

/-- info: 'Keystore2Verify.Permission.keystore_perm_into_i32_injective' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keystore_perm_into_i32_injective


recall keystore_perm_name :
    keystorePermName .None = ok (toStr "none") ∧
    keystorePermName .AddAuth = ok (toStr "add_auth") ∧
    keystorePermName .ClearNs = ok (toStr "clear_ns") ∧
    keystorePermName .List = ok (toStr "list") ∧
    keystorePermName .Lock = ok (toStr "lock") ∧
    keystorePermName .Reset = ok (toStr "reset") ∧
    keystorePermName .Unlock = ok (toStr "unlock") ∧
    keystorePermName .ChangeUser = ok (toStr "change_user") ∧
    keystorePermName .ChangePassword = ok (toStr "change_password") ∧
    keystorePermName .ClearUID = ok (toStr "clear_uid") ∧
    keystorePermName .GetAuthToken = ok (toStr "get_auth_token") ∧
    keystorePermName .EarlyBootEnded = ok (toStr "early_boot_ended") ∧
    keystorePermName .PullMetrics = ok (toStr "pull_metrics") ∧
    keystorePermName .DeleteAllKeys = ok (toStr "delete_all_keys") ∧
    keystorePermName .GetAttestationKey = ok (toStr "get_attestation_key") ∧
    keystorePermName .GetLastAuthTime = ok (toStr "get_last_auth_time")

/-- info: 'Keystore2Verify.Permission.keystore_perm_name' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keystore_perm_name


recall keystore_perm_name_injective (p q : permission.KeystorePerm) (s : Str)
    (hp : keystorePermName p = ok s) (hq : keystorePermName q = ok s) : p = q

/-- info: 'Keystore2Verify.Permission.keystore_perm_name_injective' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keystore_perm_name_injective


recall keystore_perm_class_name (p : permission.KeystorePerm) :
    keystorePermClassName p = ok (toStr "keystore2")

/-- info: 'Keystore2Verify.Permission.keystore_perm_class_name' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keystore_perm_class_name


recall keystore_perm_clone (p : permission.KeystorePerm) : keystorePermClone p = ok p

/-- info: 'Keystore2Verify.Permission.keystore_perm_clone' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keystore_perm_clone


recall keystore_perm_eq (p q : permission.KeystorePerm) :
    ∃ b, keystorePermEq p q = ok b ∧ (b = true ↔ p = q)

/-- info: 'Keystore2Verify.Permission.keystore_perm_eq' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms keystore_perm_eq


end KeystorePerm

section KeyPermSet
open I32.Insts.CoreConvertFromKeyPermSet renaming «from» → i32FromKeyPermSet
open permission.KeyPermSet.Insts
open CoreConvertFromKeyPerm renaming «from» → setFromKeyPerm
open CoreConvertFromI32 renaming «from» → setFromI32
open CoreCloneClone renaming clone → setClone
open CoreCmpPartialEqKeyPermSet renaming eq → setEq
open CoreCmpOrd renaming cmp → setCmp
open CoreCmpPartialOrdKeyPermSet renaming partial_cmp → setPartialCmp

recall key_perm_set_from_key_perm (p : permission.KeyPerm) :
    ∃ s, setFromKeyPerm p = ok s ∧ s.val = keyPermValue p

/-- info: 'Keystore2Verify.Permission.key_perm_set_from_key_perm' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_perm_set_from_key_perm


recall key_perm_set_from_i32 (x : Std.I32) : setFromI32 x = ok x

/-- info: 'Keystore2Verify.Permission.key_perm_set_from_i32' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_perm_set_from_i32


recall i32_from_key_perm_set (s : permission.KeyPermSet) :
    i32FromKeyPermSet s = ok s

/-- info: 'Keystore2Verify.Permission.i32_from_key_perm_set' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms i32_from_key_perm_set


recall key_perm_set_clone (s : permission.KeyPermSet) : setClone s = ok s

/-- info: 'Keystore2Verify.Permission.key_perm_set_clone' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_perm_set_clone


recall key_perm_set_eq (a b : permission.KeyPermSet) :
    ∃ r, setEq a b = ok r ∧ (r = true ↔ a = b)

/-- info: 'Keystore2Verify.Permission.key_perm_set_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_perm_set_eq


recall key_perm_set_cmp (a b : permission.KeyPermSet) :
    setCmp a b = ok (compare a.val b.val)

/-- info: 'Keystore2Verify.Permission.key_perm_set_cmp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_perm_set_cmp


recall key_perm_set_partial_cmp (a b : permission.KeyPermSet) :
    setPartialCmp a b = ok (some (compare a.val b.val))

/-- info: 'Keystore2Verify.Permission.key_perm_set_partial_cmp' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_perm_set_partial_cmp


end KeyPermSet

section Includes
open permission.KeyPermSet.Insts

recall includes_ok {T : Type} (inst : core.convert.Into T permission.KeyPermSet)
    (self : permission.KeyPermSet) (other : T) (o : permission.KeyPermSet)
    (h : inst.into other = ok o) :
    ∃ b, permission.KeyPermSet.includes inst self other = ok b ∧
      (b = true ↔ Includes self o)

/-- info: 'Keystore2Verify.Permission.includes_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms includes_ok

recall includes_fail {T : Type} (inst : core.convert.Into T permission.KeyPermSet)
    (self : permission.KeyPermSet) (other : T) (x : Error)
    (h : inst.into other = fail x) :
    permission.KeyPermSet.includes inst self other = fail x

/-- info: 'Keystore2Verify.Permission.includes_fail' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms includes_fail

recall includes_key_perm (self : permission.KeyPermSet) (p : permission.KeyPerm) :
    ∃ o b, CoreConvertFromKeyPerm.from p = ok o ∧
      permission.KeyPermSet.includes
        (core.convert.IntoFrom CoreConvertFromKeyPerm) self p = ok b ∧
      (b = true ↔ Includes self o)

/-- info: 'Keystore2Verify.Permission.includes_key_perm' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms includes_key_perm


recall includes_i32 (self : permission.KeyPermSet) (x : Std.I32) :
    ∃ b, permission.KeyPermSet.includes
        (core.convert.IntoFrom CoreConvertFromI32) self x = ok b ∧
      (b = true ↔ Includes self x)

/-- info: 'Keystore2Verify.Permission.includes_i32' depends on axioms: [propext, Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms includes_i32


recall includes_key_perm_set (self other : permission.KeyPermSet) :
    ∃ b, permission.KeyPermSet.includes
        (core.convert.IntoFrom (core.convert.FromSame permission.KeyPermSet)) self other = ok b ∧
      (b = true ↔ Includes self other)

/-- info: 'Keystore2Verify.Permission.includes_key_perm_set' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms includes_key_perm_set


recall includes_div {T : Type} (inst : core.convert.Into T permission.KeyPermSet)
    (self : permission.KeyPermSet) (other : T) (h : inst.into other = .div) :
    permission.KeyPermSet.includes inst self other = .div

/-- info: 'Keystore2Verify.Permission.includes_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms includes_div

end Includes

section IntoIter
open permission.perm
open permission.KeyPermSet.Insts
open permission.perm.IntoIter.Insts
open CoreIterTraitsIteratorIteratorKeyPerm renaming next → iterNext
open permission.KeyPerm.Insts.CoreConvertFromI32 renaming «from» → keyPermFromI32

recall into_iter_new (v : permission.KeyPermSet) :
    IntoIter.new v = ok { vec := v, pos := 0#u8 }

/-- info: 'Keystore2Verify.Permission.into_iter_new' depends on axioms: [propext, Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms into_iter_new


recall key_perm_set_into_iter (v : permission.KeyPermSet) :
    CoreIterTraitsCollectIntoIteratorKeyPermIntoIter.into_iter v =
      ok { vec := v, pos := 0#u8 }

/-- info: 'Keystore2Verify.Permission.key_perm_set_into_iter' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_perm_set_into_iter


recall into_iter_next_some (it : permission.perm.IntoIter) (i : Nat)
    (hi : NextBit it.vec it.pos.val i) :
    ∃ kp it', keyPermFromI32 (bitVal i) = ok kp ∧ iterNext it = ok (some kp, it') ∧
      it'.vec = it.vec ∧ it'.pos.val = i + 1

/-- info: 'Keystore2Verify.Permission.into_iter_next_some' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms into_iter_next_some


recall into_iter_next_none (it : permission.perm.IntoIter) (hpos : it.pos.val ≤ 32)
    (hnone : ∀ j, it.pos.val ≤ j → j < 32 → ¬ HasBit it.vec j) :
    ∃ it', iterNext it = ok (none, it') ∧ it'.vec = it.vec ∧ it'.pos.val = 32

/-- info: 'Keystore2Verify.Permission.into_iter_next_none' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms into_iter_next_none


end IntoIter

section CheckKeystorePermission
open core.ffi.c_str
open permission.KeystorePerm.Insts

recall check_keystore_permission_ok (root : anyhow.Error → ErrRoot)
    (hctx : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (caller_ctx : CStr) (perm : permission.KeystorePerm)
    (ctx : keystore2_selinux.Context) (c : CStr)
    (hget : keystore2_selinux.getcon = ok (.Ok ctx)) (hc : contextCStr ctx = ok c)
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      perm = ok (.Ok ())) :
    permission.check_keystore_permission caller_ctx perm = ok (.Ok ())

/-- info: 'Keystore2Verify.Permission.check_keystore_permission_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_selinux.check_permission,
 keystore2_selinux.getcon,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString,
 CStr,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 core.result.Result.Insts.AnyhowContext.context] -/
#guard_msgs (whitespace := lax) in
#print axioms check_keystore_permission_ok

recall check_keystore_permission_getcon_err (root : anyhow.Error → ErrRoot)
    (hctx : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (caller_ctx : CStr) (perm : permission.KeystorePerm)
    (e : anyhow.Error) (hget : keystore2_selinux.getcon = ok (.Err e)) :
    ∃ e', permission.check_keystore_permission caller_ctx perm = ok (.Err e') ∧
      root e' = root e

/-- info: 'Keystore2Verify.Permission.check_keystore_permission_getcon_err'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_selinux.check_permission,
 keystore2_selinux.getcon,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString,
 CStr,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 core.result.Result.Insts.AnyhowContext.context] -/
#guard_msgs (whitespace := lax) in
#print axioms check_keystore_permission_getcon_err

recall check_keystore_permission_check_err (root : anyhow.Error → ErrRoot)
    (hctx : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (caller_ctx : CStr) (perm : permission.KeystorePerm)
    (ctx : keystore2_selinux.Context) (c : CStr) (e : anyhow.Error)
    (hget : keystore2_selinux.getcon = ok (.Ok ctx)) (hc : contextCStr ctx = ok c)
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      perm = ok (.Err e)) :
    permission.check_keystore_permission caller_ctx perm = ok (.Err e)

/-- info: 'Keystore2Verify.Permission.check_keystore_permission_check_err'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_selinux.check_permission,
 keystore2_selinux.getcon,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString,
 CStr,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 core.result.Result.Insts.AnyhowContext.context] -/
#guard_msgs (whitespace := lax) in
#print axioms check_keystore_permission_check_err

recall check_keystore_permission_ok_of_result (root : anyhow.Error → ErrRoot)
    (hctx : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (caller_ctx : CStr) (perm : permission.KeystorePerm)
    (h : permission.check_keystore_permission caller_ctx perm = ok (.Ok ())) :
    ∃ ctx c, keystore2_selinux.getcon = ok (.Ok ctx) ∧ contextCStr ctx = ok c ∧
      keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c perm =
        ok (.Ok ())

/-- info: 'Keystore2Verify.Permission.check_keystore_permission_ok_of_result'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_selinux.check_permission,
 keystore2_selinux.getcon,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString,
 CStr,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 core.result.Result.Insts.AnyhowContext.context] -/
#guard_msgs (whitespace := lax) in
#print axioms check_keystore_permission_ok_of_result

end CheckKeystorePermission

section CheckGrantPermission
open core.ffi.c_str
open permission.KeyPerm.Insts
open CoreConvertFromI32 renaming «from» → keyPermFromI32

recall check_grant_permission_foreign_app (root : anyhow.Error → ErrRoot)
    (hctx : SelinuxStrCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc)
    (hdom : key.domain = domainApp) (hne : caller_uid ≠ key.nspace) :
    ∃ e, permission.check_grant_permission caller_uid caller_ctx access_vec key = ok (.Err e) ∧
      root e = deniedRoot

/-- info: 'Keystore2Verify.Permission.check_grant_permission_foreign_app'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_selinux.check_permission,
 keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context,
 alloc.fmt.format,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString,
 CStr,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt,
 keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_grant_permission_foreign_app

recall check_grant_permission_app_getcon_err (root : anyhow.Error → ErrRoot)
    (hctx : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc)
    (hdom : key.domain = domainApp) (heq : caller_uid = key.nspace)
    (e : anyhow.Error) (hget : keystore2_selinux.getcon = ok (.Err e)) :
    ∃ e', permission.check_grant_permission caller_uid caller_ctx access_vec key =
        ok (.Err e') ∧ root e' = root e

/-- info: 'Keystore2Verify.Permission.check_grant_permission_app_getcon_err'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_selinux.check_permission,
 keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context,
 alloc.fmt.format,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString,
 CStr,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt,
 keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_grant_permission_app_getcon_err

recall check_grant_permission_selinux_lookup_err (root : anyhow.Error → ErrRoot)
    (hctx : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc)
    (hdom : key.domain = domainSelinux)
    (e : anyhow.Error) (hlook : permission.lookup_keystore2_key_context key.nspace = ok (.Err e)) :
    ∃ e', permission.check_grant_permission caller_uid caller_ctx access_vec key =
        ok (.Err e') ∧ root e' = root e

/-- info: 'Keystore2Verify.Permission.check_grant_permission_selinux_lookup_err'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_selinux.check_permission,
 keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context,
 alloc.fmt.format,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString,
 CStr,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt,
 keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_grant_permission_selinux_lookup_err

recall check_grant_permission_selinux_lookup_fail
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc)
    (hdom : key.domain = domainSelinux)
    (x : Error) (hlook : permission.lookup_keystore2_key_context key.nspace = fail x) :
    permission.check_grant_permission caller_uid caller_ctx access_vec key = fail x

/-- info: 'Keystore2Verify.Permission.check_grant_permission_selinux_lookup_fail'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_selinux.check_permission,
 keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context,
 alloc.fmt.format,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString,
 CStr,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt,
 keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_grant_permission_selinux_lookup_fail

recall check_grant_permission_other_domain (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hctx : KsStringCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc)
    (happ : key.domain ≠ domainApp) (hsel : key.domain ≠ domainSelinux) :
    ∃ e, permission.check_grant_permission caller_uid caller_ctx access_vec key = ok (.Err e) ∧
      root e = .ks sysError

/-- info: 'Keystore2Verify.Permission.check_grant_permission_other_domain'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_selinux.check_permission,
 keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context,
 alloc.fmt.format,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString,
 CStr,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt,
 keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_grant_permission_other_domain

recall check_grant_permission_grant_check_err (root : anyhow.Error → ErrRoot)
    (hctxC : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (hctxU : AnyhowStrCtxSpec root Unit)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc) (c : CStr)
    (ctx : keystore2_selinux.Context) (hc : contextCStr ctx = ok c)
    (htarget : (key.domain = domainApp ∧ caller_uid = key.nspace ∧
        keystore2_selinux.getcon = ok (.Ok ctx)) ∨
      (key.domain = domainSelinux ∧
        permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx))) (e : anyhow.Error)
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      permission.KeyPerm.Grant = ok (.Err e)) :
    ∃ e', permission.check_grant_permission caller_uid caller_ctx access_vec key =
        ok (.Err e') ∧ root e' = root e

/-- info: 'Keystore2Verify.Permission.check_grant_permission_grant_check_err'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_selinux.check_permission,
 keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context,
 alloc.fmt.format,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString,
 CStr,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt,
 keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_grant_permission_grant_check_err

recall check_grant_permission_grant_in_set (root : anyhow.Error → ErrRoot)
    (hctxC : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (hctxU : AnyhowStrCtxSpec root Unit) (hsel : SelinuxStrCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc) (c : CStr)
    (ctx : keystore2_selinux.Context) (hc : contextCStr ctx = ok c)
    (htarget : (key.domain = domainApp ∧ caller_uid = key.nspace ∧
        keystore2_selinux.getcon = ok (.Ok ctx)) ∨
      (key.domain = domainSelinux ∧
        permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx)))
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      permission.KeyPerm.Grant = ok (.Ok ()))
    (hbit : HasBit access_vec 3) :
    ∃ e, permission.check_grant_permission caller_uid caller_ctx access_vec key = ok (.Err e) ∧
      root e = deniedRoot

/-- info: 'Keystore2Verify.Permission.check_grant_permission_grant_in_set'
 depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_selinux.check_permission,
 keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context,
 alloc.fmt.format,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString,
 CStr,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt,
 keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_grant_permission_grant_in_set

recall check_grant_permission_ok_empty (root : anyhow.Error → ErrRoot)
    (hctxC : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (hctxU : AnyhowStrCtxSpec root Unit)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc) (c : CStr)
    (ctx : keystore2_selinux.Context) (hc : contextCStr ctx = ok c)
    (htarget : (key.domain = domainApp ∧ caller_uid = key.nspace ∧
        keystore2_selinux.getcon = ok (.Ok ctx)) ∨
      (key.domain = domainSelinux ∧
        permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx)))
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      permission.KeyPerm.Grant = ok (.Ok ()))
    (hempty : ∀ i, i < 32 → ¬ HasBit access_vec i) :
    permission.check_grant_permission caller_uid caller_ctx access_vec key = ok (.Ok ())

/-- info: 'Keystore2Verify.Permission.check_grant_permission_ok_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_selinux.check_permission,
 keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context,
 alloc.fmt.format,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString,
 CStr,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt,
 keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_grant_permission_ok_empty

recall check_grant_permission_ok
    (hfmt : AllocFmtFormatSpec)
    (hctxC : ExternalsMore.AnyStrCtxPreservesOkSpec keystore2_selinux.Context)
    (hctxU : ExternalsMore.AnyStrCtxPreservesOkSpec Unit)
    (hctxS : ExternalsMore.AnyStringCtxPreservesOkSpec Unit)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc) (c : CStr)
    (ctx : keystore2_selinux.Context) (hc : contextCStr ctx = ok c)
    (htarget : (key.domain = domainApp ∧ caller_uid = key.nspace ∧
        keystore2_selinux.getcon = ok (.Ok ctx)) ∨
      (key.domain = domainSelinux ∧
        permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx)))
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      permission.KeyPerm.Grant = ok (.Ok ()))
    (hbit : ¬ HasBit access_vec 3)
    (hloop : ∀ i, i < 32 → HasBit access_vec i → ∃ kp, keyPermFromI32 (bitVal i) = ok kp ∧
      keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c kp =
        ok (.Ok ())) :
    permission.check_grant_permission caller_uid caller_ctx access_vec key = ok (.Ok ())

/-- info: 'Keystore2Verify.Permission.check_grant_permission_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_selinux.check_permission,
 keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context,
 alloc.fmt.format,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString,
 CStr,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt,
 keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_grant_permission_ok

recall check_grant_permission_loop_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec)
    (hctxC : ExternalsMore.AnyStrCtxPreservesOkSpec keystore2_selinux.Context)
    (hctxU : ExternalsMore.AnyStrCtxPreservesOkSpec Unit)
    (hctxS : AnyhowStringCtxSpec walks root Unit)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc) (c : CStr)
    (ctx : keystore2_selinux.Context) (hc : contextCStr ctx = ok c)
    (htarget : (key.domain = domainApp ∧ caller_uid = key.nspace ∧
        keystore2_selinux.getcon = ok (.Ok ctx)) ∨
      (key.domain = domainSelinux ∧
        permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx)))
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      permission.KeyPerm.Grant = ok (.Ok ()))
    (hbit : ¬ HasBit access_vec 3)
    (i : Nat) (hi : i < 32) (hset : HasBit access_vec i)
    (hlow : ∀ j, j < i → HasBit access_vec j → ∃ kp, keyPermFromI32 (bitVal j) = ok kp ∧
      keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c kp =
        ok (.Ok ()))
    (kp : permission.KeyPerm) (hkp : keyPermFromI32 (bitVal i) = ok kp)
    (e : anyhow.Error) (hwe : walks e)
    (hbad : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c kp =
      ok (.Err e)) :
    ∃ e', permission.check_grant_permission caller_uid caller_ctx access_vec key =
        ok (.Err e') ∧ root e' = root e

/-- info: 'Keystore2Verify.Permission.check_grant_permission_loop_err' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_selinux.check_permission,
 keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context,
 alloc.fmt.format,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString,
 CStr,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt,
 keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_grant_permission_loop_err

recall check_grant_permission_of_ok (root : anyhow.Error → ErrRoot)
    (hctxC : ExternalsMore.AnyStrCtxPreservesOkSpec keystore2_selinux.Context)
    (herrC : ExternalsMore.AnyStrCtxPreservesErrSpec keystore2_selinux.Context)
    (hctxU : ExternalsMore.AnyStrCtxPreservesOkSpec Unit)
    (herrU : ExternalsMore.AnyStrCtxPreservesErrSpec Unit)
    (hctxS : ExternalsMore.AnyStringCtxPreservesOkSpec Unit)
    (herr : ExternalsMore.AnyCtxPreservesErrSpec Unit)
    (hsel : SelinuxStrCtxSpec root) (hks : KsStringCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc)
    (hok : permission.check_grant_permission caller_uid caller_ctx access_vec key =
      ok (.Ok ())) :
    ¬ HasBit access_vec 3 ∧
      ∃ ctx c, contextCStr ctx = ok c ∧
        ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
            keystore2_selinux.getcon = ok (.Ok ctx)) ∨
          (key.domain = domainSelinux ∧
            permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx))) ∧
        keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
          permission.KeyPerm.Grant = ok (.Ok ()) ∧
        ∀ i, i < 32 → HasBit access_vec i → ∃ kp, keyPermFromI32 (bitVal i) = ok kp ∧
          keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c kp =
            ok (.Ok ())

/-- info: 'Keystore2Verify.Permission.check_grant_permission_of_ok' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_selinux.check_permission,
 keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context,
 alloc.fmt.format,
 Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString,
 CStr,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt,
 keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_grant_permission_of_ok

end CheckGrantPermission

section CheckKeyPermission
open core.ffi.c_str
open permission.KeyPerm.Insts

recall check_key_permission_covered
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hcov : Covers perm access_vector) :
    permission.check_key_permission caller_uid caller_ctx perm key access_vector = ok (.Ok ())

/-- info: 'Keystore2Verify.Permission.check_key_permission_covered' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context, alloc.fmt.format, Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt, alloc.ffi.c_str.CString, CStr, core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context, error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt, keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt, keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt, anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_key_permission_covered


recall check_key_permission_none_perm
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (key : KeyDesc)
    (av : permission.KeyPermSet) :
    permission.check_key_permission caller_uid caller_ctx permission.KeyPerm.None key (some av) =
      ok (.Ok ())

/-- info: 'Keystore2Verify.Permission.check_key_permission_none_perm' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context, alloc.fmt.format, Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt, alloc.ffi.c_str.CString, CStr, core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context, error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt, keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt, keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt, anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_key_permission_none_perm


recall check_key_permission_foreign_app (root : anyhow.Error → ErrRoot)
    (hctx : SelinuxStrCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector)
    (hdom : key.domain = domainApp) (hne : caller_uid ≠ key.nspace) :
    ∃ e, permission.check_key_permission caller_uid caller_ctx perm key access_vector =
        ok (.Err e) ∧ root e = deniedRoot

/-- info: 'Keystore2Verify.Permission.check_key_permission_foreign_app' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context, alloc.fmt.format, Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt, alloc.ffi.c_str.CString, CStr, core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context, error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt, keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt, keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt, anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_key_permission_foreign_app

recall check_key_permission_app_getcon_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AnyhowStringCtxSpec walks root keystore2_selinux.Context)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector)
    (hdom : key.domain = domainApp) (heq : caller_uid = key.nspace)
    (e : anyhow.Error) (hwe : walks e) (hget : keystore2_selinux.getcon = ok (.Err e)) :
    ∃ e', permission.check_key_permission caller_uid caller_ctx perm key access_vector =
        ok (.Err e') ∧ root e' = root e

/-- info: 'Keystore2Verify.Permission.check_key_permission_app_getcon_err' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context, alloc.fmt.format, Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt, alloc.ffi.c_str.CString, CStr, core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context, error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt, keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt, keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt, anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_key_permission_app_getcon_err

recall check_key_permission_lookup_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AnyhowStringCtxSpec walks root keystore2_selinux.Context)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector)
    (hdom : key.domain = domainSelinux ∨ key.domain = domainBlob)
    (e : anyhow.Error) (hwe : walks e)
    (hlook : permission.lookup_keystore2_key_context key.nspace = ok (.Err e)) :
    ∃ e', permission.check_key_permission caller_uid caller_ctx perm key access_vector =
        ok (.Err e') ∧ root e' = root e

/-- info: 'Keystore2Verify.Permission.check_key_permission_lookup_err' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context, alloc.fmt.format, Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt, alloc.ffi.c_str.CString, CStr, core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context, error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt, keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt, keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt, anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_key_permission_lookup_err

recall check_key_permission_lookup_fail
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector)
    (hdom : key.domain = domainSelinux ∨ key.domain = domainBlob)
    (x : Error) (hlook : permission.lookup_keystore2_key_context key.nspace = fail x) :
    permission.check_key_permission caller_uid caller_ctx perm key access_vector = fail x

/-- info: 'Keystore2Verify.Permission.check_key_permission_lookup_fail' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context, alloc.fmt.format, Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt, alloc.ffi.c_str.CString, CStr, core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context, error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt, keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt, keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt, anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_key_permission_lookup_fail

recall check_key_permission_grant_not_granted (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hctx : SelinuxStringCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (av : permission.KeyPermSet)
    (hnc : ¬ Covers perm (some av)) (hdom : key.domain = domainGrant) :
    ∃ e, permission.check_key_permission caller_uid caller_ctx perm key (some av) =
        ok (.Err e) ∧ root e = deniedRoot

/-- info: 'Keystore2Verify.Permission.check_key_permission_grant_not_granted' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context, alloc.fmt.format, Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt, alloc.ffi.c_str.CString, CStr, core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context, error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt, keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt, keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt, anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_key_permission_grant_not_granted

recall check_key_permission_grant_no_vector (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (hdom : key.domain = domainGrant) :
    ∃ e, permission.check_key_permission caller_uid caller_ctx perm key none = ok (.Err e) ∧
      root e = .ks sysError

/-- info: 'Keystore2Verify.Permission.check_key_permission_grant_no_vector' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context, alloc.fmt.format, Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt, alloc.ffi.c_str.CString, CStr, core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context, error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt, keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt, keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt, anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_key_permission_grant_no_vector

recall check_key_permission_key_id (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : KsStringCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector) (hdom : key.domain = domainKeyId) :
    ∃ e, permission.check_key_permission caller_uid caller_ctx perm key access_vector =
        ok (.Err e) ∧ root e = .ks sysError

/-- info: 'Keystore2Verify.Permission.check_key_permission_key_id' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context, alloc.fmt.format, Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt, alloc.ffi.c_str.CString, CStr, core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context, error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt, keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt, keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt, anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_key_permission_key_id

recall check_key_permission_unknown_domain (root : anyhow.Error → ErrRoot)
    (hfmt : AllocFmtFormatSpec) (hctx : KsStringCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector)
    (h0 : key.domain ≠ domainApp) (h1 : key.domain ≠ domainGrant)
    (h2 : key.domain ≠ domainSelinux) (h3 : key.domain ≠ domainBlob)
    (h4 : key.domain ≠ domainKeyId) :
    ∃ e, permission.check_key_permission caller_uid caller_ctx perm key access_vector =
        ok (.Err e) ∧ root e = .ks invalidArgumentError

/-- info: 'Keystore2Verify.Permission.check_key_permission_unknown_domain' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context, alloc.fmt.format, Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt, alloc.ffi.c_str.CString, CStr, core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context, error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt, keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt, keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt, anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_key_permission_unknown_domain

recall check_key_permission_blob_manage_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AnyhowStringCtxSpec walks root keystore2_selinux.Context)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector) (hdom : key.domain = domainBlob)
    (ctx : keystore2_selinux.Context) (c : CStr) (e : anyhow.Error)
    (hlook : permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx))
    (hc : contextCStr ctx = ok c)
    (hmanage : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      permission.KeyPerm.ManageBlob = ok (.Err e)) :
    permission.check_key_permission caller_uid caller_ctx perm key access_vector =
      ok (.Err e)

/-- info: 'Keystore2Verify.Permission.check_key_permission_blob_manage_err' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context, alloc.fmt.format, Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt, alloc.ffi.c_str.CString, CStr, core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context, error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt, keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt, keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt, anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_key_permission_blob_manage_err

recall check_key_permission_app_selinux_check_ok (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AnyhowStringCtxSpec walks root keystore2_selinux.Context)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector) (c : CStr)
    (ctx : keystore2_selinux.Context) (hc : contextCStr ctx = ok c)
    (htarget : (key.domain = domainApp ∧ caller_uid = key.nspace ∧
        keystore2_selinux.getcon = ok (.Ok ctx)) ∨
      (key.domain = domainSelinux ∧
        permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx)))
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      perm = ok (.Ok ())) :
    permission.check_key_permission caller_uid caller_ctx perm key access_vector =
      ok (.Ok ())

/-- info: 'Keystore2Verify.Permission.check_key_permission_app_selinux_check_ok' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context, alloc.fmt.format, Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt, alloc.ffi.c_str.CString, CStr, core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context, error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt, keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt, keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt, anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_key_permission_app_selinux_check_ok

recall check_key_permission_app_selinux_check_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AnyhowStringCtxSpec walks root keystore2_selinux.Context)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector) (c : CStr)
    (ctx : keystore2_selinux.Context) (hc : contextCStr ctx = ok c)
    (htarget : (key.domain = domainApp ∧ caller_uid = key.nspace ∧
        keystore2_selinux.getcon = ok (.Ok ctx)) ∨
      (key.domain = domainSelinux ∧
        permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx)))
    (e : anyhow.Error)
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      perm = ok (.Err e)) :
    permission.check_key_permission caller_uid caller_ctx perm key access_vector =
      ok (.Err e)

/-- info: 'Keystore2Verify.Permission.check_key_permission_app_selinux_check_err' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context, alloc.fmt.format, Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt, alloc.ffi.c_str.CString, CStr, core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context, error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt, keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt, keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt, anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_key_permission_app_selinux_check_err

recall check_key_permission_blob_check_ok (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AnyhowStringCtxSpec walks root keystore2_selinux.Context)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector) (hdom : key.domain = domainBlob)
    (ctx : keystore2_selinux.Context) (c : CStr)
    (hlook : permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx))
    (hc : contextCStr ctx = ok c)
    (hmanage : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      permission.KeyPerm.ManageBlob = ok (.Ok ()))
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      perm = ok (.Ok ())) :
    permission.check_key_permission caller_uid caller_ctx perm key access_vector =
      ok (.Ok ())

/-- info: 'Keystore2Verify.Permission.check_key_permission_blob_check_ok' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context, alloc.fmt.format, Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt, alloc.ffi.c_str.CString, CStr, core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context, error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt, keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt, keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt, anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_key_permission_blob_check_ok

recall check_key_permission_blob_check_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec) (hfmt : AllocFmtFormatSpec)
    (hctx : AnyhowStringCtxSpec walks root keystore2_selinux.Context)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hnc : ¬ Covers perm access_vector) (hdom : key.domain = domainBlob)
    (ctx : keystore2_selinux.Context) (c : CStr)
    (hlook : permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx))
    (hc : contextCStr ctx = ok c)
    (hmanage : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      permission.KeyPerm.ManageBlob = ok (.Ok ()))
    (e : anyhow.Error)
    (hcheck : keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
      perm = ok (.Err e)) :
    permission.check_key_permission caller_uid caller_ctx perm key access_vector =
      ok (.Err e)

/-- info: 'Keystore2Verify.Permission.check_key_permission_blob_check_err' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context, alloc.fmt.format, Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt, alloc.ffi.c_str.CString, CStr, core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context, error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt, keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt, keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt, anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_key_permission_blob_check_err

recall check_key_permission_of_ok (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (hctx : AnyhowStringCtxSpec walks root keystore2_selinux.Context)
    (herr : ExternalsMore.AnyCtxPreservesErrSpec keystore2_selinux.Context)
    (hselStr : SelinuxStrCtxSpec root) (hselString : SelinuxStringCtxSpec root)
    (hks : KsStringCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (hok : permission.check_key_permission caller_uid caller_ctx perm key access_vector =
      ok (.Ok ())) :
    Covers perm access_vector ∨
      ∃ ctx c, contextCStr ctx = ok c ∧
        keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c perm =
          ok (.Ok ()) ∧
        ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
            keystore2_selinux.getcon = ok (.Ok ctx)) ∨
          (key.domain = domainSelinux ∧
            permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx)) ∨
          (key.domain = domainBlob ∧
            permission.lookup_keystore2_key_context key.nspace = ok (.Ok ctx) ∧
            keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
              permission.KeyPerm.ManageBlob = ok (.Ok ())))

/-- info: 'Keystore2Verify.Permission.check_key_permission_of_ok' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon,
 permission.lookup_keystore2_key_context, alloc.fmt.format, Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt, alloc.ffi.c_str.CString, CStr, core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context, error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt, keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt, keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt, anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_key_permission_of_ok

end CheckKeyPermission

end Keystore2Verify.Permission

namespace keystore2.permission.KeyPermSet.Insts.CoreConvertFromKeyPerm
open Aeneas Aeneas.Std Result Keystore2Verify.Permission

recall from_spec (p : permission.KeyPerm) :
    «from» p ⦃ (result : permission.KeyPermSet) =>
      result.val = keyPermValue p ⦄

/-- info: 'keystore2.permission.KeyPermSet.Insts.CoreConvertFromKeyPerm.from_spec' depends on
 axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms from_spec

end keystore2.permission.KeyPermSet.Insts.CoreConvertFromKeyPerm

namespace keystore2.permission.KeyPermSet.Insts.CoreConvertFromI32
open Aeneas Aeneas.Std Result

recall from_spec (p : Std.I32) :
    «from» p ⦃ (result : permission.KeyPermSet) =>
      result = p ⦄

/-- info: 'keystore2.permission.KeyPermSet.Insts.CoreConvertFromI32.from_spec' depends on axioms:
 [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms from_spec

end keystore2.permission.KeyPermSet.Insts.CoreConvertFromI32

namespace keystore2.I32.Insts.CoreConvertFromKeyPermSet
open Aeneas Aeneas.Std Result

recall from_spec (p : permission.KeyPermSet) :
    «from» p ⦃ (result : Std.I32) =>
      result = p ⦄

/-- info: 'keystore2.I32.Insts.CoreConvertFromKeyPermSet.from_spec' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms from_spec

end keystore2.I32.Insts.CoreConvertFromKeyPermSet

namespace keystore2.permission.KeyPermSet
open Aeneas Aeneas.Std Result Keystore2Verify.Permission

recall includes_spec {T : Type}
    (coreconvertIntoTKeyPermSetInst : core.convert.Into T permission.KeyPermSet)
    (self : permission.KeyPermSet) (other : T) (o : permission.KeyPermSet)
    (h_into : coreconvertIntoTKeyPermSetInst.into other = ok o) :
    includes coreconvertIntoTKeyPermSetInst self other ⦃ (result : Bool) =>
      (result = true ↔ Includes self o) ∧
      (result = true ↔ ∀ i, i < 32 → HasBit o i → HasBit self i) ⦄

/-- info: 'keystore2.permission.KeyPermSet.includes_spec' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms includes_spec

end keystore2.permission.KeyPermSet

namespace keystore2.permission.perm.IntoIter
open Aeneas Aeneas.Std Result

recall new_spec (v : permission.KeyPermSet) :
    new v ⦃ (result : permission.perm.IntoIter) =>
      result = { vec := v, pos := 0#u8 } ⦄

/-- info: 'keystore2.permission.perm.IntoIter.new_spec' depends on axioms: [propext,
 Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms new_spec

end keystore2.permission.perm.IntoIter

namespace keystore2.permission.perm.IntoIter.Insts.CoreIterTraitsIteratorIteratorKeyPerm
open Aeneas Aeneas.Std Result Keystore2Verify.Permission

recall next_spec (self : permission.perm.IntoIter) (hpos : self.pos.val ≤ 32) :
    next self ⦃ (result : Option permission.KeyPerm × permission.perm.IntoIter) =>
      result.2.vec = self.vec ∧
      match result.1 with
      | some kp =>
        ∃ i, NextBit self.vec self.pos.val i ∧
          permission.KeyPerm.Insts.CoreConvertFromI32.from (bitVal i) = ok kp ∧
          result.2.pos.val = i + 1
      | none =>
        (∀ j, self.pos.val ≤ j → j < 32 → ¬ HasBit self.vec j) ∧
        result.2.pos.val = 32 ⦄

/-- info: 'keystore2.permission.perm.IntoIter.Insts.CoreIterTraitsIteratorIteratorKeyPerm.next_spec'
 depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms next_spec

end keystore2.permission.perm.IntoIter.Insts.CoreIterTraitsIteratorIteratorKeyPerm

namespace keystore2.permission.KeyPermSet.Insts.CoreIterTraitsCollectIntoIteratorKeyPermIntoIter
open Aeneas Aeneas.Std Result

recall into_iter_spec (self : permission.KeyPermSet) :
    into_iter self ⦃ (result : permission.perm.IntoIter) =>
      result = { vec := self, pos := 0#u8 } ⦄

/-- info:
 'keystore2.permission.KeyPermSet.Insts.CoreIterTraitsCollectIntoIteratorKeyPermIntoIter.into_iter_spec'
 depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms into_iter_spec

end keystore2.permission.KeyPermSet.Insts.CoreIterTraitsCollectIntoIteratorKeyPermIntoIter

namespace keystore2.permission
open Aeneas Aeneas.Std Result Keystore2Verify.Externals Keystore2Verify.Permission
open core.ffi.c_str

section CheckKeystorePermissionSpec
open permission.KeystorePerm.Insts

recall check_keystore_permission_spec
    (root : anyhow.Error → ErrRoot)
    (h_ctx : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (caller_ctx : CStr) (perm : permission.KeystorePerm)
    (h_getcon : keystore2_selinux.getcon ⦃ fun _ => True ⦄)
    (h_deref : ∀ ctx, keystore2_selinux.getcon = ok (.Ok ctx) → ∃ c, contextCStr ctx = ok c)
    (h_check : ∀ ctx c, keystore2_selinux.getcon = ok (.Ok ctx) → contextCStr ctx = ok c →
      ∃ r, keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c perm =
        ok r) :
    check_keystore_permission caller_ctx perm ⦃ (result : core.result.Result Unit anyhow.Error) =>
      match result with
      | .Ok () =>
        ∃ ctx c, keystore2_selinux.getcon = ok (.Ok ctx) ∧ contextCStr ctx = ok c ∧
          keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c perm =
            ok (.Ok ())
      | .Err e =>
        (∃ e_get, keystore2_selinux.getcon = ok (.Err e_get) ∧ root e = root e_get) ∨
        (∃ ctx c, keystore2_selinux.getcon = ok (.Ok ctx) ∧ contextCStr ctx = ok c ∧
          keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c perm =
            ok (.Err e)) ⦄

/-- info: 'keystore2.permission.check_keystore_permission_spec' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon, Shared0T.Insts.CoreFmtDisplay.fmt,
 Str.Insts.CoreFmtDisplay.fmt, alloc.ffi.c_str.CString, CStr,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 core.result.Result.Insts.AnyhowContext.context] -/
#guard_msgs (whitespace := lax) in
#print axioms check_keystore_permission_spec

end CheckKeystorePermissionSpec

section CheckGrantPermissionSpec
open permission.KeyPerm.Insts
open CoreConvertFromI32 renaming «from» → keyPermFromI32

recall check_grant_permission_spec
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_fmt : AllocFmtFormatSpec)
    (h_ctxC : AnyhowStrCtxSpec root keystore2_selinux.Context)
    (h_ctxU : AnyhowStrCtxSpec root Unit)
    (h_ctxS : AnyhowStringCtxSpec walks root Unit)
    (h_sel : SelinuxStrCtxSpec root)
    (h_ks : KsStringCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr)
    (access_vec : permission.KeyPermSet) (key : KeyDesc)
    (h_getcon : key.domain = domainApp → caller_uid = key.nspace →
      keystore2_selinux.getcon ⦃ fun _ => True ⦄)
    (h_lookup : key.domain = domainSelinux →
      lookup_keystore2_key_context key.nspace ⦃ fun _ => True ⦄)
    (h_deref : ∀ ctx,
      ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
          keystore2_selinux.getcon = ok (.Ok ctx)) ∨
        (key.domain = domainSelinux ∧
          lookup_keystore2_key_context key.nspace = ok (.Ok ctx))) →
      ∃ c, contextCStr ctx = ok c)
    (h_grant_chk : ∀ ctx c,
      ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
          keystore2_selinux.getcon = ok (.Ok ctx)) ∨
        (key.domain = domainSelinux ∧
          lookup_keystore2_key_context key.nspace = ok (.Ok ctx))) →
      contextCStr ctx = ok c →
      ∃ r, keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
        KeyPerm.Grant = ok r)
    (h_loop_chk : ∀ ctx c,
      ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
          keystore2_selinux.getcon = ok (.Ok ctx)) ∨
        (key.domain = domainSelinux ∧
          lookup_keystore2_key_context key.nspace = ok (.Ok ctx))) →
      contextCStr ctx = ok c →
      keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
        KeyPerm.Grant = ok (.Ok ()) →
      ¬ HasBit access_vec 3 →
      ∀ i, i < 32 → HasBit access_vec i → ∀ kp, keyPermFromI32 (bitVal i) = ok kp →
        ∃ r, keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c kp =
          ok r ∧ ∀ e, r = .Err e → walks e) :
    check_grant_permission caller_uid caller_ctx access_vec key
      ⦃ (result : core.result.Result Unit anyhow.Error) =>
        match result with
        | .Ok () =>
          ¬ HasBit access_vec 3 ∧
          ∃ ctx c, contextCStr ctx = ok c ∧
            ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
                keystore2_selinux.getcon = ok (.Ok ctx)) ∨
              (key.domain = domainSelinux ∧
                lookup_keystore2_key_context key.nspace = ok (.Ok ctx))) ∧
            keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
              KeyPerm.Grant = ok (.Ok ()) ∧
            ∀ i, i < 32 → HasBit access_vec i →
              ∃ kp, keyPermFromI32 (bitVal i) = ok kp ∧
                keystore2_selinux.check_permission Keystore2_selinuxClassPermission
                  caller_ctx c kp = ok (.Ok ())
        | .Err e =>
          (key.domain = domainApp ∧ caller_uid ≠ key.nspace ∧ root e = deniedRoot) ∨
          (key.domain = domainApp ∧ caller_uid = key.nspace ∧
            ∃ e_get, keystore2_selinux.getcon = ok (.Err e_get) ∧ root e = root e_get) ∨
          (key.domain = domainSelinux ∧
            ∃ e_look, lookup_keystore2_key_context key.nspace = ok (.Err e_look) ∧
              root e = root e_look) ∨
          (key.domain ≠ domainApp ∧ key.domain ≠ domainSelinux ∧ root e = .ks sysError) ∨
          ∃ ctx c, contextCStr ctx = ok c ∧
            ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
                keystore2_selinux.getcon = ok (.Ok ctx)) ∨
              (key.domain = domainSelinux ∧
                lookup_keystore2_key_context key.nspace = ok (.Ok ctx))) ∧
            ((∃ e_g, keystore2_selinux.check_permission Keystore2_selinuxClassPermission
                caller_ctx c KeyPerm.Grant = ok (.Err e_g) ∧ root e = root e_g) ∨
              (keystore2_selinux.check_permission Keystore2_selinuxClassPermission
                caller_ctx c KeyPerm.Grant = ok (.Ok ()) ∧
                ((HasBit access_vec 3 ∧ root e = deniedRoot) ∨
                  (¬ HasBit access_vec 3 ∧
                    ∃ i kp e_p, i < 32 ∧ HasBit access_vec i ∧
                      keyPermFromI32 (bitVal i) = ok kp ∧
                      (∀ j, j < i → HasBit access_vec j →
                        ∃ kp_j, keyPermFromI32 (bitVal j) = ok kp_j ∧
                          keystore2_selinux.check_permission Keystore2_selinuxClassPermission
                            caller_ctx c kp_j = ok (.Ok ())) ∧
                      keystore2_selinux.check_permission Keystore2_selinuxClassPermission
                        caller_ctx c kp = ok (.Err e_p) ∧
                      root e = root e_p)))) ⦄

/-- info: 'keystore2.permission.check_grant_permission_spec' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon, lookup_keystore2_key_context,
 alloc.fmt.format, Shared0T.Insts.CoreFmtDisplay.fmt, Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString, CStr, anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 error.Error.Insts.CoreFmtDebug.fmt, error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt, keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context, core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_grant_permission_spec

end CheckGrantPermissionSpec

section CheckKeyPermissionSpec
open permission.KeyPerm.Insts

recall check_key_permission_spec
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (h_fmt : AllocFmtFormatSpec)
    (h_ctx : AnyhowStringCtxSpec walks root keystore2_selinux.Context)
    (h_selStr : SelinuxStrCtxSpec root)
    (h_selString : SelinuxStringCtxSpec root)
    (h_ks : KsStringCtxSpec root)
    (caller_uid : utils.AppUid) (caller_ctx : CStr) (perm : permission.KeyPerm)
    (key : KeyDesc) (access_vector : Option permission.KeyPermSet)
    (h_getcon : ¬ Covers perm access_vector → key.domain = domainApp → caller_uid = key.nspace →
      ∃ r, keystore2_selinux.getcon = ok r ∧ ∀ e, r = .Err e → walks e)
    (h_lookup : ¬ Covers perm access_vector →
      (key.domain = domainSelinux ∨ key.domain = domainBlob) →
      ∃ r, lookup_keystore2_key_context key.nspace = ok r ∧ ∀ e, r = .Err e → walks e)
    (h_deref : ¬ Covers perm access_vector → ∀ ctx,
      ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
          keystore2_selinux.getcon = ok (.Ok ctx)) ∨
        ((key.domain = domainSelinux ∨ key.domain = domainBlob) ∧
          lookup_keystore2_key_context key.nspace = ok (.Ok ctx))) →
      ∃ c, contextCStr ctx = ok c)
    (h_manage : ¬ Covers perm access_vector → key.domain = domainBlob → ∀ ctx c,
      lookup_keystore2_key_context key.nspace = ok (.Ok ctx) → contextCStr ctx = ok c →
      ∃ r, keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
        KeyPerm.ManageBlob = ok r)
    (h_check : ¬ Covers perm access_vector → ∀ ctx c, contextCStr ctx = ok c →
      ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
          keystore2_selinux.getcon = ok (.Ok ctx)) ∨
        (key.domain = domainSelinux ∧
          lookup_keystore2_key_context key.nspace = ok (.Ok ctx)) ∨
        (key.domain = domainBlob ∧
          lookup_keystore2_key_context key.nspace = ok (.Ok ctx) ∧
          keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
            KeyPerm.ManageBlob = ok (.Ok ()))) →
      ∃ r, keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c perm =
        ok r) :
    check_key_permission caller_uid caller_ctx perm key access_vector
      ⦃ (result : core.result.Result Unit anyhow.Error) =>
        match result with
        | .Ok () =>
          Covers perm access_vector ∨
          ∃ ctx c, contextCStr ctx = ok c ∧
            keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c perm =
              ok (.Ok ()) ∧
            ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
                keystore2_selinux.getcon = ok (.Ok ctx)) ∨
              (key.domain = domainSelinux ∧
                lookup_keystore2_key_context key.nspace = ok (.Ok ctx)) ∨
              (key.domain = domainBlob ∧
                lookup_keystore2_key_context key.nspace = ok (.Ok ctx) ∧
                keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
                  KeyPerm.ManageBlob = ok (.Ok ())))
        | .Err e =>
          ¬ Covers perm access_vector ∧
          ((key.domain = domainApp ∧ caller_uid ≠ key.nspace ∧ root e = deniedRoot) ∨
            (key.domain = domainApp ∧ caller_uid = key.nspace ∧
              ∃ e_get, keystore2_selinux.getcon = ok (.Err e_get) ∧ root e = root e_get) ∨
            ((key.domain = domainSelinux ∨ key.domain = domainBlob) ∧
              ∃ e_look, lookup_keystore2_key_context key.nspace = ok (.Err e_look) ∧
                root e = root e_look) ∨
            (key.domain = domainGrant ∧
              ((access_vector.isSome ∧ root e = deniedRoot) ∨
                (access_vector = none ∧ root e = .ks sysError))) ∨
            (key.domain = domainKeyId ∧ root e = .ks sysError) ∨
            (key.domain ≠ domainApp ∧ key.domain ≠ domainGrant ∧
              key.domain ≠ domainSelinux ∧ key.domain ≠ domainBlob ∧
              key.domain ≠ domainKeyId ∧ root e = .ks invalidArgumentError) ∨
            (key.domain = domainBlob ∧
              ∃ ctx c, lookup_keystore2_key_context key.nspace = ok (.Ok ctx) ∧
                contextCStr ctx = ok c ∧
                keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
                  KeyPerm.ManageBlob = ok (.Err e)) ∨
            ∃ ctx c, contextCStr ctx = ok c ∧
              keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
                perm = ok (.Err e) ∧
              ((key.domain = domainApp ∧ caller_uid = key.nspace ∧
                  keystore2_selinux.getcon = ok (.Ok ctx)) ∨
                (key.domain = domainSelinux ∧
                  lookup_keystore2_key_context key.nspace = ok (.Ok ctx)) ∨
                (key.domain = domainBlob ∧
                  lookup_keystore2_key_context key.nspace = ok (.Ok ctx) ∧
                  keystore2_selinux.check_permission Keystore2_selinuxClassPermission caller_ctx c
                    KeyPerm.ManageBlob = ok (.Ok ())))) ⦄

/-- info: 'keystore2.permission.check_key_permission_spec' depends on axioms: [propext,
 Classical.choice, Quot.sound, anyhow.Error, binder.ExceptionCode, binder.StatusCode,
 keystore2_selinux.check_permission, keystore2_selinux.getcon, lookup_keystore2_key_context,
 alloc.fmt.format, Shared0T.Insts.CoreFmtDisplay.fmt, Str.Insts.CoreFmtDisplay.fmt,
 alloc.ffi.c_str.CString, CStr, core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context, error.Error.Insts.CoreFmtDebug.fmt,
 error.Error.Insts.CoreFmtDisplay.fmt, keystore2_selinux.Context.Insts.CoreOpsDerefDerefCStr.deref,
 keystore2_selinux.Error.Insts.CoreFmtDebug.fmt, keystore2_selinux.Error.Insts.CoreFmtDisplay.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt, anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 android_system_keystore2.aidl.android.system.keystore2.Domain.Domain.Insts.CoreFmtDebug.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms check_key_permission_spec

end CheckKeyPermissionSpec

end keystore2.permission
