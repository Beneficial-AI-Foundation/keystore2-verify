/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Proofs.BootLevelKeys.BootLevel
import Keystore2Verify.Proofs.BootLevelKeys.Constants
import Keystore2Verify.Proofs.BootLevelKeys.New
import Keystore2Verify.Proofs.BootLevelKeys.LevelAccessible
import Keystore2Verify.Proofs.BootLevelKeys.AdvanceBootLevel
import Keystore2Verify.Proofs.BootLevelKeys.Finish
import Keystore2Verify.Proofs.BootLevelKeys.ExpandKey
import Keystore2Verify.Proofs.BootLevelKeys.AesKey

/-!
# Exported statements for `BootLevelKeys`

The statements of `Proofs/BootLevelKeys/`, restated with `recall`.
-/

namespace Keystore2Verify.BootLevelKeys
open Aeneas Aeneas.Std Result keystore2 keystore2.boot_level_keys Keystore2Verify.Externals
open Aeneas.Std.core.result.Result renaming Ok → ROk, Err → RErr
open keystore2.boot_level_keys.BootLevel.Insts
open CoreCloneClone renaming clone → bootLevelClone
open CoreCmpPartialEqBootLevel renaming eq → bootLevelEq
open CoreCmpOrd renaming cmp → bootLevelCmp
open CoreCmpPartialOrdBootLevel renaming partial_cmp → bootLevelPartialCmp
open keystore2.alloc.collections.vec_deque
open keystore2.keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8 renaming
  deref → zvecDeref

recall boot_level_clone (a : BootLevel) :
    bootLevelClone a = ok a

/-- info: 'Keystore2Verify.BootLevelKeys.boot_level_clone' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boot_level_clone

recall boot_level_eq (a b : BootLevel) :
    ∃ r, bootLevelEq a b = ok r ∧ (r = true ↔ a.val = b.val)

/-- info: 'Keystore2Verify.BootLevelKeys.boot_level_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boot_level_eq

recall boot_level_cmp (a b : BootLevel) :
    bootLevelCmp a b = ok (compare a.val b.val)

/-- info: 'Keystore2Verify.BootLevelKeys.boot_level_cmp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boot_level_cmp

recall boot_level_partial_cmp (a b : BootLevel) :
    bootLevelPartialCmp a b = ok (some (compare a.val b.val))

/-- info: 'Keystore2Verify.BootLevelKeys.boot_level_partial_cmp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boot_level_partial_cmp

recall hkdf_advance_bytes :
    BytesAre BootLevelKeyCache.HKDF_ADVANCE.val "Advance KDF one step"

/-- info: 'Keystore2Verify.BootLevelKeys.hkdf_advance_bytes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hkdf_advance_bytes

recall hkdf_aes_bytes : BytesAre BootLevelKeyCache.HKDF_AES.val "Generate AES-256-GCM key"

/-- info: 'Keystore2Verify.BootLevelKeys.hkdf_aes_bytes' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hkdf_aes_bytes

recall hkdf_key_size_val : BootLevelKeyCache.HKDF_KEY_SIZE.val = 32

/-- info: 'Keystore2Verify.BootLevelKeys.hkdf_key_size_val' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hkdf_key_size_val

recall BootLevelKeyCache_new_current (k : keystore2_crypto.zvec.ZVec) (s : BootLevelKeyCache)
    (h : BootLevelKeyCache.new k = ok s) : s.current.val = 0

/-- info: 'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_new_current' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 VecDeque.push_back,
 VecDequeTGlobal.new] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_new_current

recall BootLevelKeyCache_new_ok (view : View)
    (hnew : ZVecQueueNewSpec view)
    (hpush : ZVecQueuePushBackSpec view)
    (k : keystore2_crypto.zvec.ZVec) :
    ∃ s, BootLevelKeyCache.new k = ok s ∧ s.current.val = 0 ∧ view s.cache = [k]

/-- info: 'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_new_ok' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 VecDeque.push_back,
 VecDequeTGlobal.new] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_new_ok

recall BootLevelKeyCache_level_accessible_lt (s : BootLevelKeyCache) (L : BootLevel)
    (h : L.val < s.current.val) : BootLevelKeyCache.level_accessible s L = ok false

/-- info: 'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_level_accessible_lt' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 VecDeque.is_empty] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_level_accessible_lt

recall BootLevelKeyCache_level_accessible_iff (view : View)
    (hempty : ZVecQueueIsEmptySpec view) (s : BootLevelKeyCache)
    (L : BootLevel) :
    ∃ b, BootLevelKeyCache.level_accessible s L = ok b ∧
      (b = true ↔ s.current.val ≤ L.val ∧ view s.cache ≠ [])

/-- info: 'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_level_accessible_iff' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 VecDeque.is_empty] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_level_accessible_iff

recall BootLevelKeyCache_advance_boot_level_not_accessible
    (s s' : BootLevelKeyCache) (L : BootLevel) (r : core.result.Result Unit anyhow.Error)
    (hacc : BootLevelKeyCache.level_accessible s L = ok false)
    (h : BootLevelKeyCache.advance_boot_level s L = ok (r, s')) :
    r = ROk () ∧ s' = s

/-- info:
'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_advance_boot_level_not_accessible'
depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 log.Metadata,
 log.Record,
 log.max_level,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 core.panic.location.Location,
 VecDeque.is_empty,
 VecDeque.len,
 VecDeque.split_off,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.result.Result.Insts.AnyhowContext.context,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_advance_boot_level_not_accessible

recall BootLevelKeyCache_advance_boot_level_not_accessible_ok (view : View)
    (hmax : LogMaxLevelSpec) (hcmp : LogLevelPartialCmpSpec) (hloc : LogLocSpec)
    (hlog : LogPrivateApiLogSpec) (hlen : ZVecQueueLenSpec view)
    (s : BootLevelKeyCache) (L : BootLevel)
    (hacc : BootLevelKeyCache.level_accessible s L = ok false) :
    BootLevelKeyCache.advance_boot_level s L = ok (ROk (), s)

/-- info:
'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_advance_boot_level_not_accessible_ok'
depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 log.Metadata,
 log.Record,
 log.max_level,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 core.panic.location.Location,
 VecDeque.is_empty,
 VecDeque.len,
 VecDeque.split_off,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.result.Result.Insts.AnyhowContext.context,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_advance_boot_level_not_accessible_ok

recall BootLevelKeyCache_advance_boot_level_below (view : View)
    (hmax : LogMaxLevelSpec) (hcmp : LogLevelPartialCmpSpec) (hloc : LogLocSpec)
    (hlog : LogPrivateApiLogSpec) (hlen : ZVecQueueLenSpec view)
    (s : BootLevelKeyCache) (L : BootLevel) (hlt : L.val < s.current.val) :
    BootLevelKeyCache.advance_boot_level s L = ok (ROk (), s)

/-- info:
'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_advance_boot_level_below' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 log.Metadata,
 log.Record,
 log.max_level,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 core.panic.location.Location,
 VecDeque.is_empty,
 VecDeque.len,
 VecDeque.split_off,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.result.Result.Insts.AnyhowContext.context,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_advance_boot_level_below

recall BootLevelKeyCache_advance_boot_level_accessible_shape
    (s s1 s' : BootLevelKeyCache) (L : BootLevel)
    (r0 : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error)
    (r : core.result.Result Unit anyhow.Error)
    (hacc : BootLevelKeyCache.level_accessible s L = ok true)
    (hget : BootLevelKeyCache.get_hkdf_key s L = ok (r0, s1))
    (h : BootLevelKeyCache.advance_boot_level s L = ok (r, s')) :
    (s' = s1 ∧ ∃ e, r = RErr e) ∨
      (r = ROk () ∧ s'.current = L)

/-- info:
'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_advance_boot_level_accessible_shape'
depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 log.Metadata,
 log.Record,
 log.max_level,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 core.panic.location.Location,
 VecDeque.is_empty,
 VecDeque.len,
 VecDeque.split_off,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.result.Result.Insts.AnyhowContext.context,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_advance_boot_level_accessible_shape

recall BootLevelKeyCache_advance_boot_level_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hctx : ContextKeySpec walks root) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (s s1 : BootLevelKeyCache) (L : BootLevel) (e : anyhow.Error) (hwe : walks e)
    (hacc : BootLevelKeyCache.level_accessible s L = ok true)
    (hget : BootLevelKeyCache.get_hkdf_key s L = ok (RErr e, s1)) :
    ∃ e', BootLevelKeyCache.advance_boot_level s L = ok (RErr e', s1) ∧
      root e' = root e

/-- info:
'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_advance_boot_level_err' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 log.Metadata,
 log.Record,
 log.max_level,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 core.panic.location.Location,
 VecDeque.is_empty,
 VecDeque.len,
 VecDeque.split_off,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.result.Result.Insts.AnyhowContext.context,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_advance_boot_level_err

recall BootLevelKeyCache_advance_boot_level_ok (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (hsplit : ZVecQueueSplitOffSpec view)
    (hctx : ContextKeySpec walks root) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (s s1 : BootLevelKeyCache) (L : BootLevel) (o : Option keystore2_crypto.zvec.ZVec)
    (hacc : BootLevelKeyCache.level_accessible s L = ok true)
    (hget : BootLevelKeyCache.get_hkdf_key s L = ok (ROk o, s1))
    (hle : s1.current.val ≤ L.val)
    (hlen : L.val - s1.current.val ≤ (view s1.cache).length) :
    ∃ s', BootLevelKeyCache.advance_boot_level s L = ok (ROk (), s') ∧
      s'.current = L ∧ view s'.cache = (view s1.cache).drop (L.val - s1.current.val)

/-- info: 'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_advance_boot_level_ok' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 log.Metadata,
 log.Record,
 log.max_level,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 core.panic.location.Location,
 VecDeque.is_empty,
 VecDeque.len,
 VecDeque.split_off,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.result.Result.Insts.AnyhowContext.context,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_advance_boot_level_ok

recall BootLevelKeyCache_advance_boot_level_ok_retained (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (hsplit : ZVecQueueSplitOffSpec view)
    (hctx : ContextKeySpec walks root) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (s s1 : BootLevelKeyCache) (L : BootLevel) (o : Option keystore2_crypto.zvec.ZVec)
    (hacc : BootLevelKeyCache.level_accessible s L = ok true)
    (hget : BootLevelKeyCache.get_hkdf_key s L = ok (ROk o, s1))
    (hle : s1.current.val ≤ L.val)
    (hlong : L.val - s1.current.val < (view s1.cache).length) :
    ∃ s', BootLevelKeyCache.advance_boot_level s L = ok (ROk (), s') ∧
      s'.current = L ∧ view s'.cache ≠ [] ∧
      (view s'.cache).head? = (view s1.cache)[L.val - s1.current.val]?

/-- info:
'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_advance_boot_level_ok_retained' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 log.Metadata,
 log.Record,
 log.max_level,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 core.panic.location.Location,
 VecDeque.is_empty,
 VecDeque.len,
 VecDeque.split_off,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.result.Result.Insts.AnyhowContext.context,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_advance_boot_level_ok_retained

recall BootLevelKeyCache_advance_boot_level_fail_get_hkdf_key
    (s : BootLevelKeyCache) (L : BootLevel) (x : Error)
    (hacc : BootLevelKeyCache.level_accessible s L = ok true)
    (hget : BootLevelKeyCache.get_hkdf_key s L = fail x) :
    BootLevelKeyCache.advance_boot_level s L = fail x

/-- info:
'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_advance_boot_level_fail_get_hkdf_key'
depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 log.Metadata,
 log.Record,
 log.max_level,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 core.panic.location.Location,
 VecDeque.is_empty,
 VecDeque.len,
 VecDeque.split_off,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.result.Result.Insts.AnyhowContext.context,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_advance_boot_level_fail_get_hkdf_key

recall BootLevelKeyCache_finish_current (s s' : BootLevelKeyCache)
    (h : BootLevelKeyCache.finish s = ok s') : s'.current = s.current

/-- info: 'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_finish_current' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 VecDeque.clear] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_finish_current

recall BootLevelKeyCache_finish_ok (view : View)
    (hclear : ZVecQueueClearSpec view) (s : BootLevelKeyCache) :
    ∃ s', BootLevelKeyCache.finish s = ok s' ∧ s'.current = s.current ∧ view s'.cache = []

/-- info: 'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_finish_ok' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 VecDeque.clear] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_finish_ok

recall BootLevelKeyCache_expand_key_state
    (s s1 s' : BootLevelKeyCache) (L : BootLevel) (n : Std.Usize) (info : Slice Std.U8)
    (r0 : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error)
    (r : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error)
    (hget : BootLevelKeyCache.get_hkdf_key s L = ok (r0, s1))
    (h : BootLevelKeyCache.expand_key s L n info = ok (r, s')) : s' = s1

/-- info: 'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_expand_key_state' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 keystore2_crypto.hkdf_expand,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_expand_key_state

recall BootLevelKeyCache_expand_key_err_lookup (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hctx : ContextKeySpec walks root) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (s s1 : BootLevelKeyCache) (L : BootLevel) (n : Std.Usize) (info : Slice Std.U8)
    (e : anyhow.Error) (hwe : walks e)
    (hget : BootLevelKeyCache.get_hkdf_key s L = ok (RErr e, s1)) :
    ∃ e', BootLevelKeyCache.expand_key s L n info = ok (RErr e', s1) ∧
      root e' = root e

/-- info: 'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_expand_key_err_lookup' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.hkdf_expand,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_expand_key_err_lookup

recall BootLevelKeyCache_expand_key_none (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hctx : ContextKeySpec walks root) (hcc : ContextCryptoSpec root) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (s s1 : BootLevelKeyCache) (L : BootLevel) (n : Std.Usize) (info : Slice Std.U8)
    (hget : BootLevelKeyCache.get_hkdf_key s L = ok (ROk none, s1)) :
    BootLevelKeyCache.expand_key s L n info = ok (ROk none, s1)

/-- info: 'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_expand_key_none' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.hkdf_expand,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_expand_key_none

recall BootLevelKeyCache_expand_key_some (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hctx : ContextKeySpec walks root) (hcc : ContextCryptoSpec root) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (s s1 : BootLevelKeyCache) (L : BootLevel) (n : Std.Usize) (info sl : Slice Std.U8)
    (k z : keystore2_crypto.zvec.ZVec)
    (hget : BootLevelKeyCache.get_hkdf_key s L = ok (ROk (some k), s1))
    (hderef : zvecDeref k = ok sl)
    (hexp : keystore2_crypto.hkdf_expand n sl info = ok (ROk z)) :
    BootLevelKeyCache.expand_key s L n info = ok (ROk (some z), s1)

/-- info: 'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_expand_key_some' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.hkdf_expand,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_expand_key_some

recall BootLevelKeyCache_expand_key_err_expand (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hctx : ContextKeySpec walks root) (hcc : ContextCryptoSpec root) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (s s1 : BootLevelKeyCache) (L : BootLevel) (n : Std.Usize) (info sl : Slice Std.U8)
    (k : keystore2_crypto.zvec.ZVec) (ce : keystore2_crypto.error.Error)
    (hget : BootLevelKeyCache.get_hkdf_key s L = ok (ROk (some k), s1))
    (hderef : zvecDeref k = ok sl)
    (hexp : keystore2_crypto.hkdf_expand n sl info = ok (RErr ce)) :
    ∃ e, BootLevelKeyCache.expand_key s L n info = ok (RErr e, s1) ∧
      root e = ErrRoot.crypto ce

/-- info: 'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_expand_key_err_expand' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.hkdf_expand,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_expand_key_err_expand

recall BootLevelKeyCache_expand_key_len (root : anyhow.Error → ErrRoot)
    (hhkdf : KeystoreCryptoHkdfExpandSpec) (hcc : ContextCryptoSpec root)
    (s s' : BootLevelKeyCache) (L : BootLevel) (n : Std.Usize) (info : Slice Std.U8)
    (z : keystore2_crypto.zvec.ZVec)
    (h : BootLevelKeyCache.expand_key s L n info = ok (ROk (some z), s')) :
    ∃ sl, zvecDeref z = ok sl ∧ sl.length = n.val

/-- info: 'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_expand_key_len' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.hkdf_expand,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_expand_key_len

recall BootLevelKeyCache_expand_key_fail_get_hkdf_key
    (s : BootLevelKeyCache) (L : BootLevel) (n : Std.Usize) (info : Slice Std.U8) (x : Error)
    (hget : BootLevelKeyCache.get_hkdf_key s L = fail x) :
    BootLevelKeyCache.expand_key s L n info = fail x

/-- info:
'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_expand_key_fail_get_hkdf_key' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 keystore2_crypto.hkdf_expand,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_expand_key_fail_get_hkdf_key

recall BootLevelKeyCache_aes_key_state
    (s s1 s' : BootLevelKeyCache) (L : BootLevel)
    (r0 r : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error)
    (hexp : BootLevelKeyCache.expand_key s L keystore2_crypto.AES_256_KEY_LENGTH
      BootLevelKeyCache.HKDF_AES = ok (r0, s1))
    (h : BootLevelKeyCache.aes_key s L = ok (r, s')) : s' = s1

/-- info: 'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_aes_key_state' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 keystore2_crypto.hkdf_expand,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_aes_key_state

recall BootLevelKeyCache_aes_key_err (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hctx : ContextKeySpec walks root) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (s s1 : BootLevelKeyCache) (L : BootLevel) (e : anyhow.Error) (hwe : walks e)
    (hexp : BootLevelKeyCache.expand_key s L keystore2_crypto.AES_256_KEY_LENGTH
      BootLevelKeyCache.HKDF_AES = ok (RErr e, s1)) :
    ∃ e', BootLevelKeyCache.aes_key s L = ok (RErr e', s1) ∧
      root e' = root e

/-- info: 'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_aes_key_err' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.hkdf_expand,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_aes_key_err

recall BootLevelKeyCache_aes_key_ok (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hctx : ContextKeySpec walks root) (hfmt : AllocFmtFormatSpec)
    (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (s s1 : BootLevelKeyCache) (L : BootLevel) (v : Option keystore2_crypto.zvec.ZVec)
    (hexp : BootLevelKeyCache.expand_key s L keystore2_crypto.AES_256_KEY_LENGTH
      BootLevelKeyCache.HKDF_AES = ok (ROk v, s1)) :
    BootLevelKeyCache.aes_key s L = ok (ROk v, s1)

/-- info: 'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_aes_key_ok' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.hkdf_expand,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_aes_key_ok

recall BootLevelKeyCache_aes_key_len (walks : anyhow.Error → Prop)
    (root : anyhow.Error → ErrRoot)
    (hhkdf : KeystoreCryptoHkdfExpandSpec) (hctx : ContextKeySpec walks root)
    (herr : ExternalsMore.AnyCtxPreservesErrSpec (Option keystore2_crypto.zvec.ZVec))
    (hcc : ContextCryptoSpec root)
    (s s' : BootLevelKeyCache) (L : BootLevel) (z : keystore2_crypto.zvec.ZVec)
    (h : BootLevelKeyCache.aes_key s L = ok (ROk (some z), s')) :
    ∃ sl, zvecDeref z = ok sl ∧ sl.length = 32

/-- info: 'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_aes_key_len' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.hkdf_expand,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_aes_key_len

recall BootLevelKeyCache_aes_key_fail_expand_key
    (s : BootLevelKeyCache) (L : BootLevel) (x : Error)
    (hexp : BootLevelKeyCache.expand_key s L keystore2_crypto.AES_256_KEY_LENGTH
      BootLevelKeyCache.HKDF_AES = fail x) :
    BootLevelKeyCache.aes_key s L = fail x

/-- info:
'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_aes_key_fail_expand_key' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 keystore2_crypto.hkdf_expand,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_aes_key_fail_expand_key

recall BootLevelKeyCache_aes_key_fail_get_hkdf_key
    (s : BootLevelKeyCache) (L : BootLevel) (x : Error)
    (hget : BootLevelKeyCache.get_hkdf_key s L = fail x) :
    BootLevelKeyCache.aes_key s L = fail x

/-- info:
'Keystore2Verify.BootLevelKeys.BootLevelKeyCache_aes_key_fail_get_hkdf_key' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 keystore2_crypto.hkdf_expand,
 alloc.fmt.format,
 BootLevelKeyCache.get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms BootLevelKeyCache_aes_key_fail_get_hkdf_key

end Keystore2Verify.BootLevelKeys

namespace keystore2.boot_level_keys.BootLevelKeyCache
open Aeneas Aeneas.Std Result keystore2 keystore2.boot_level_keys
open Keystore2Verify.Externals Keystore2Verify.BootLevelKeys
open keystore2.keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8 renaming
  deref → zvecDeref

recall new_spec (view : View)
    (h_new : ZVecQueueNewSpec view)
    (h_push : ZVecQueuePushBackSpec view)
    (level_zero_key : keystore2_crypto.zvec.ZVec) :
    new level_zero_key ⦃ (result : BootLevelKeyCache) =>
      result.current.val = 0 ∧
      view result.cache = [level_zero_key] ⦄

/-- info: 'keystore2.boot_level_keys.BootLevelKeyCache.new_spec' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec,
 alloc.collections.vec_deque.VecDeque,
 alloc.collections.vec_deque.VecDeque.push_back,
 alloc.collections.vec_deque.VecDequeTGlobal.new] -/
#guard_msgs (whitespace := lax) in
#print axioms new_spec

recall level_accessible_spec (view : View)
    (h_empty : ZVecQueueIsEmptySpec view)
    (self : BootLevelKeyCache)
    (boot_level : BootLevel) :
    level_accessible self boot_level ⦃ (result : Bool) =>
      result = true ↔ self.current.val ≤ boot_level.val ∧ view self.cache ≠ [] ⦄

/-- info: 'keystore2.boot_level_keys.BootLevelKeyCache.level_accessible_spec' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec,
 alloc.collections.vec_deque.VecDeque,
 alloc.collections.vec_deque.VecDeque.is_empty] -/
#guard_msgs (whitespace := lax) in
#print axioms level_accessible_spec

recall advance_boot_level_spec (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_get_c : GetHkdfKeyContract view walks root)
    (h_empty : ZVecQueueIsEmptySpec view)
    (h_len : ZVecQueueLenSpec view)
    (h_split : ZVecQueueSplitOffSpec view)
    (h_max : LogMaxLevelSpec) (h_cmp : LogLevelPartialCmpSpec)
    (h_loc : LogLocSpec) (h_log : LogPrivateApiLogSpec)
    (h_ctx : ContextKeySpec walks root)
    (h_fmt : AllocFmtFormatSpec)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (self : BootLevelKeyCache)
    (new_boot_level : BootLevel)
    (h_get : self.current.val ≤ new_boot_level.val → view self.cache ≠ [] →
      ∃ r0 self1, get_hkdf_key self new_boot_level = ok (r0, self1)) :
    advance_boot_level self new_boot_level
      ⦃ (result : core.result.Result Unit anyhow.Error × BootLevelKeyCache) =>
      (¬ (self.current.val ≤ new_boot_level.val ∧ view self.cache ≠ []) →
        result = (.Ok (), self)) ∧
      (self.current.val ≤ new_boot_level.val ∧ view self.cache ≠ [] →
        match result.1 with
        | .Ok () =>
          result.2.current = new_boot_level ∧
          ∃ last extra, (view self.cache).getLast? = some last ∧
            HkdfAdvanceChain zvecDeref keystore2_crypto.hkdf_expand last
              (new_boot_level.val + 1 - self.current.val - (view self.cache).length) extra ∧
            view result.2.cache =
              (view self.cache ++ extra).drop (new_boot_level.val - self.current.val)
        | .Err e' =>
          (∃ r0, get_hkdf_key self new_boot_level = ok (r0, result.2)) ∧
          result.2.current = self.current ∧
          ∃ last extra ce, (view self.cache).getLast? = some last ∧
            HkdfAdvanceFail zvecDeref keystore2_crypto.hkdf_expand last
              (new_boot_level.val + 1 - self.current.val - (view self.cache).length) extra ce ∧
            view result.2.cache = view self.cache ++ extra ∧
            root e' = ErrRoot.crypto ce) ⦄

/-- info: 'keystore2.boot_level_keys.BootLevelKeyCache.advance_boot_level_spec' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.hkdf_expand,
 log.Metadata,
 log.Record,
 log.max_level,
 alloc.fmt.format,
 get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 log.__private_api.loc,
 log.__private_api.log,
 Tuple.Insts.Log__private_apiSealedKVs.into_kvs,
 alloc.collections.vec_deque.VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 core.panic.location.Location,
 alloc.collections.vec_deque.VecDeque.is_empty,
 alloc.collections.vec_deque.VecDeque.len,
 alloc.collections.vec_deque.VecDeque.split_off,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 log.Level.Insts.CoreCmpPartialEqLevelFilter.eq,
 log.Level.Insts.CoreCmpPartialOrdLevelFilter.partial_cmp,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref,
 log.__private_api.GlobalLogger.Insts.LogLog.enabled,
 log.__private_api.GlobalLogger.Insts.LogLog.flush,
 log.__private_api.GlobalLogger.Insts.LogLog.log] -/
#guard_msgs (whitespace := lax) in
#print axioms advance_boot_level_spec

recall finish_spec (view : View)
    (h_clear : ZVecQueueClearSpec view)
    (self : BootLevelKeyCache) :
    finish self ⦃ (result : BootLevelKeyCache) =>
      result.current = self.current ∧
      view result.cache = [] ⦄

/-- info: 'keystore2.boot_level_keys.BootLevelKeyCache.finish_spec' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 keystore2_crypto.zvec.ZVec,
 alloc.collections.vec_deque.VecDeque,
 alloc.collections.vec_deque.VecDeque.clear] -/
#guard_msgs (whitespace := lax) in
#print axioms finish_spec

recall expand_key_spec (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_get_c : GetHkdfKeyContract view walks root)
    (h_ctx : ContextKeySpec walks root)
    (h_cc : ContextCryptoSpec root)
    (h_hkdf : KeystoreCryptoHkdfExpandSpec)
    (h_fmt : AllocFmtFormatSpec)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (self : BootLevelKeyCache)
    (boot_level : BootLevel) (out_len : Std.Usize) (info : Slice Std.U8)
    (h_get : self.current.val ≤ boot_level.val → view self.cache ≠ [] →
      ∃ r0 self1, get_hkdf_key self boot_level = ok (r0, self1))
    (h_exp : ∀ k self1, get_hkdf_key self boot_level = ok (.Ok (some k), self1) →
      ∃ sl r_exp, zvecDeref k = ok sl ∧ keystore2_crypto.hkdf_expand out_len sl info = ok r_exp) :
    expand_key self boot_level out_len info
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error ×
          BootLevelKeyCache) =>
      (¬ (self.current.val ≤ boot_level.val ∧ view self.cache ≠ []) →
        result = (.Ok none, self)) ∧
      (self.current.val ≤ boot_level.val ∧ view self.cache ≠ [] →
        (∃ r0, get_hkdf_key self boot_level = ok (r0, result.2)) ∧
        result.2.current = self.current ∧
        match result.1 with
        | .Ok none => False
        | .Ok (some z) =>
          ∃ last extra k sl, (view self.cache).getLast? = some last ∧
            HkdfAdvanceChain zvecDeref keystore2_crypto.hkdf_expand last
              (boot_level.val + 1 - self.current.val - (view self.cache).length) extra ∧
            view result.2.cache = view self.cache ++ extra ∧
            (view result.2.cache)[boot_level.val - self.current.val]? = some k ∧
            zvecDeref k = ok sl ∧
            keystore2_crypto.hkdf_expand out_len sl info = ok (.Ok z) ∧
            ∃ s, zvecDeref z = ok s ∧ s.length = out_len.val
        | .Err e' =>
          (∃ last extra ce, (view self.cache).getLast? = some last ∧
            HkdfAdvanceFail zvecDeref keystore2_crypto.hkdf_expand last
              (boot_level.val + 1 - self.current.val - (view self.cache).length) extra ce ∧
            view result.2.cache = view self.cache ++ extra ∧
            root e' = ErrRoot.crypto ce) ∨
          (∃ last extra k sl ce, (view self.cache).getLast? = some last ∧
            HkdfAdvanceChain zvecDeref keystore2_crypto.hkdf_expand last
              (boot_level.val + 1 - self.current.val - (view self.cache).length) extra ∧
            view result.2.cache = view self.cache ++ extra ∧
            (view result.2.cache)[boot_level.val - self.current.val]? = some k ∧
            zvecDeref k = ok sl ∧
            keystore2_crypto.hkdf_expand out_len sl info = ok (.Err ce) ∧
            root e' = ErrRoot.crypto ce)) ⦄

/-- info: 'keystore2.boot_level_keys.BootLevelKeyCache.expand_key_spec' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.hkdf_expand,
 alloc.fmt.format,
 get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 alloc.collections.vec_deque.VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms expand_key_spec

recall aes_key_spec (view : View)
    (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot)
    (h_get_c : GetHkdfKeyContract view walks root)
    (h_ctx : ContextKeySpec walks root)
    (h_cc : ContextCryptoSpec root)
    (h_hkdf : KeystoreCryptoHkdfExpandSpec)
    (h_fmt : AllocFmtFormatSpec)
    (h_args : CoreFmtArgumentsFromStrNonconstSpec)
    (self : BootLevelKeyCache)
    (boot_level : BootLevel)
    (h_get : self.current.val ≤ boot_level.val → view self.cache ≠ [] →
      ∃ r0 self1, get_hkdf_key self boot_level = ok (r0, self1))
    (h_exp : ∀ k self1, get_hkdf_key self boot_level = ok (.Ok (some k), self1) →
      ∃ sl r_exp, zvecDeref k = ok sl ∧
        keystore2_crypto.hkdf_expand keystore2_crypto.AES_256_KEY_LENGTH sl HKDF_AES = ok r_exp)
    (h_walk_exp : ∀ e self1,
      expand_key self boot_level keystore2_crypto.AES_256_KEY_LENGTH HKDF_AES =
        ok (.Err e, self1) → walks e) :
    aes_key self boot_level
      ⦃ (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error ×
          BootLevelKeyCache) =>
      (¬ (self.current.val ≤ boot_level.val ∧ view self.cache ≠ []) →
        result = (.Ok none, self)) ∧
      (self.current.val ≤ boot_level.val ∧ view self.cache ≠ [] →
        (∃ r0, get_hkdf_key self boot_level = ok (r0, result.2)) ∧
        result.2.current = self.current ∧
        match result.1 with
        | .Ok none => False
        | .Ok (some z) =>
          ∃ last extra k sl, (view self.cache).getLast? = some last ∧
            HkdfAdvanceChain zvecDeref keystore2_crypto.hkdf_expand last
              (boot_level.val + 1 - self.current.val - (view self.cache).length) extra ∧
            view result.2.cache = view self.cache ++ extra ∧
            (view result.2.cache)[boot_level.val - self.current.val]? = some k ∧
            zvecDeref k = ok sl ∧
            keystore2_crypto.hkdf_expand keystore2_crypto.AES_256_KEY_LENGTH sl HKDF_AES =
              ok (.Ok z) ∧
            ∃ s, zvecDeref z = ok s ∧ s.length = 32
        | .Err e' =>
          (∃ last extra ce, (view self.cache).getLast? = some last ∧
            HkdfAdvanceFail zvecDeref keystore2_crypto.hkdf_expand last
              (boot_level.val + 1 - self.current.val - (view self.cache).length) extra ce ∧
            view result.2.cache = view self.cache ++ extra ∧
            root e' = ErrRoot.crypto ce) ∨
          (∃ last extra k sl ce, (view self.cache).getLast? = some last ∧
            HkdfAdvanceChain zvecDeref keystore2_crypto.hkdf_expand last
              (boot_level.val + 1 - self.current.val - (view self.cache).length) extra ∧
            view result.2.cache = view self.cache ++ extra ∧
            (view result.2.cache)[boot_level.val - self.current.val]? = some k ∧
            zvecDeref k = ok sl ∧
            keystore2_crypto.hkdf_expand keystore2_crypto.AES_256_KEY_LENGTH sl HKDF_AES =
              ok (.Err ce) ∧
            root e' = ErrRoot.crypto ce)) ⦄

/-- info: 'keystore2.boot_level_keys.BootLevelKeyCache.aes_key_spec' depends on axioms:
[propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 keystore2_crypto.hkdf_expand,
 alloc.fmt.format,
 get_hkdf_key,
 keystore2_crypto.zvec.ZVec,
 alloc.collections.vec_deque.VecDeque,
 core.fmt.Arguments.from_str_nonconst,
 anyhow.Error.Insts.AnyhowContextExtStdError.ext_context,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.context,
 keystore2_crypto.error.Error.Insts.CoreFmtDebug.fmt,
 keystore2_crypto.error.Error.Insts.CoreFmtDisplay.fmt,
 keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref] -/
#guard_msgs (whitespace := lax) in
#print axioms aes_key_spec

end keystore2.boot_level_keys.BootLevelKeyCache
