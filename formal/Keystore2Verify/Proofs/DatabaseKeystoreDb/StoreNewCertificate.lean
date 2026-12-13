import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.Permission (KeyDesc)
open database.KeystoreDB.store_new_certificate.closure.Insts renaming
  CoreOpsFunctionFnTupleShared6TransactionResultPairBoolKeyIdGuardError → newCertFn
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
  renaming INVALID_ARGUMENT → invalidArgument

/-! The check of the descriptor is the one of `store_new_key`: an alias, the domain `APP` (0) or
`SELINUX` (2), and no blob. Every other descriptor returns the same error before the transaction
starts. An accepted descriptor goes to an immediate transaction `TX_store_new_certificate`. Its
closure creates the key entry, stores the certificate as the certificate chain (`CERT_CHAIN`),
stores metadata with the creation date read from the clock, and binds the alias to the new entry;
it asks for garbage collection when the alias displaced a key. The helpers it calls are not
translated, and their SQLite effects are not modelled. -/

/-- conditional: a descriptor without an alias is rejected. The result is an `Err` whose root cause
is the keystore2 error `Rc INVALID_ARGUMENT`, and the database is returned unchanged. In the
Rust source this path returns before `with_transaction` is called. Hypotheses: `watch` returns,
and so does the drop of its watch point when the method returns (`WatchDropReturns drops w`);
`format` and `from_str_nonconst` do not panic; the `context` assumption for a keystore2 error.
message text not specified (idealisation I6)
Intent: the context message database.rs:2028 ("Need alias and domain must be APP or SELINUX.") of
the check database.rs:2021-2030, and the doc comment database.rs:2009-2011 (the new entry is bound to
the given alias). -/
theorem store_new_certificate_no_alias (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (cert : Slice Std.U8) (km_uuid : database.Uuid)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (halias : key.alias = none)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : KsErrCtxSpec root database.KeyIdGuard) :
    ∃ e, database.KeystoreDB.store_new_certificate self key key_type cert km_uuid =
        ok (.Err e, self) ∧ root e = ErrRoot.ks (error.Error.Rc invalidArgument) := by
  sorry

/-- conditional: a descriptor with an alias and a domain that is neither `APP` (0) nor `SELINUX`
(2) is rejected, with the same result as in `store_new_certificate_no_alias`. Hypotheses as
there.
message text not specified (idealisation I6)
Intent: the context message database.rs:2028 ("Need alias and domain must be APP or SELINUX."). -/
theorem store_new_certificate_bad_domain (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (cert : Slice Std.U8) (km_uuid : database.Uuid) (a : String)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (halias : key.alias = some a) (h0 : key.domain ≠ 0#i32) (h2 : key.domain ≠ 2#i32)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : KsErrCtxSpec root database.KeyIdGuard) :
    ∃ e, database.KeystoreDB.store_new_certificate self key key_type cert km_uuid =
        ok (.Err e, self) ∧ root e = ErrRoot.ks (error.Error.Rc invalidArgument) := by
  sorry

/-- conditional: a descriptor with an alias and the domain `APP` (0) or `SELINUX` (2), but with a
blob, is rejected, with the same result as in `store_new_certificate_no_alias`. Hypotheses as
there.
message text not specified (idealisation I6)
Intent: the check database.rs:2021-2030, whose accepted patterns require `blob: None` (a new entry
is addressed by its alias, not by a blob). -/
theorem store_new_certificate_has_blob (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (cert : Slice Std.U8) (km_uuid : database.Uuid) (a : String)
    (b : alloc.vec.Vec Std.U8) (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (halias : key.alias = some a) (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hblob : key.blob = some b)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : KsErrCtxSpec root database.KeyIdGuard) :
    ∃ e, database.KeystoreDB.store_new_certificate self key key_type cert km_uuid =
        ok (.Err e, self) ∧ root e = ErrRoot.ks (error.Error.Rc invalidArgument) := by
  sorry

/-- boundary(KeystoreDB::create_key_entry_internal, set_blob_internal, KeyMetaData::store_in_db,
rebind_alias): the statement pins the arguments and the outcome of each helper call of the
closure. The rows they write are SQLite state that the model does not represent.
conditional: the transaction closure of `store_new_certificate`, on the domain `d`, the namespace
`ns`, the key type `kt`, the uuid `u`, the certificate `cert` and the alias `a`, returns `Ok (b, g)`
when every step returns: `g` is the guard of the new key entry and `b` is what `rebind_alias`
returned (a key was displaced). The certificate is stored with the new key id `g` as `CERT_CHAIN`
with no metadata; the stored metadata `m1` is the empty metadata `m0` of `KeyMetaData::new` with the
creation date `t` read once from the clock (`DateTime::now`). Hypotheses: the outcomes of the
helper calls, of `KeyMetaData::new`, `DateTime::now` and `KeyMetaData::add`; `deref` of the alias
gives `sa` (`StringDerefSpec`); the `context` assumptions.
Intent: doc comment database.rs:2009-2011 (the function creates a new key entry, populates the
blob field and metadata, and rebinds the alias) and the test
`test_insert_and_load_certificate_entry_domain_app` (database/tests.rs:565-598), which loads a pure
certificate entry with the chain set to the certificate. -/
theorem store_new_certificate_closure_ok (root : anyhow.Error → ErrRoot)
    (rootDt : database.DateTimeError → ErrRoot)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8) (a : String)
    (g : database.KeyIdGuard) (m0 m1 : database.KeyMetaData) (t : database.DateTime)
    (sa : Str) (b : Bool)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (hset : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some cert) none = ok (.Ok ()))
    (hnew : database.KeyMetaData.new = ok m0) (hnow : database.DateTime.now = ok (.Ok t))
    (hadd : database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) = ok m1)
    (hmeta : database.KeyMetaData.store_in_db m1 g tx = ok (.Ok ()))
    (hsd : ExternalsMore.StringDerefSpec) (hsa : sa.val = ExternalsMore.utf8Bytes a)
    (updated : rusqlite.transaction.Transaction → database.KeyIdGuard → Str → Std.I32 →
      Std.I64 → database.KeyType → Nat) (hflag : RebindAliasFlagContract updated)
    (hrebind : database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Ok b))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec Unit)
    (h3 : ExternalsMore.AnyStrCtxPreservesOkSpec Bool)
    (hdt : DateTimeStrCtxSpec rootDt root) :
    newCertFn.call (d, ns, kt, u, cert, a) tx = ok (.Ok (b, g)) ∧
      b = decide (0 < updated tx g sa d ns kt) := by
  sorry

/-- boundary(KeystoreDB::create_key_entry_internal): the statement pins the arguments and the outcome
of the call. conditional: if creating the key entry returns an error `e`, the transaction closure
of `store_new_certificate` returns an error with the root cause of `e`, and no other step runs.
Hypotheses: `create_key_entry_internal` returns `Err e`; the `context` assumption for
`anyhow::Error`.
Walked errors: the error `e` of the failing call has a cause chain that can be walked
(`walks e`, the domain of `AnyWalkedStrCtxSpec`).
message text not specified (idealisation I6)
Intent: the code database.rs:2032-2033 (`.context(..)?` returns at once), so that
`with_transaction` rolls the transaction back. -/
theorem store_new_certificate_closure_create_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8) (a : String)
    (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Err e))
    (h1 : ExternalsMore.AnyWalkedStrCtxSpec walks root database.KeyIdGuard)
    (hwe : walks e) :
    ∃ e', newCertFn.call (d, ns, kt, u, cert, a) tx = ok (.Err e') ∧ root e' = root e := by
  sorry

/-- boundary(KeystoreDB::create_key_entry_internal, set_blob_internal): the statement pins the
arguments and the outcome of each step up to the failing one.
conditional: if the key entry is created with the guard `g`, and storing the certificate `cert` as
`CERT_CHAIN` returns an error `e`, the transaction closure of `store_new_certificate` returns an
error with the root cause of `e`, and no later step runs. Hypotheses: the outcomes of the steps up
to that one; the `context` assumptions.
The closure returns its error after the key entry was created, so the guard `g` is dropped on
this path; its drop locks the mutex of the key id lock and panics when that lock is poisoned
(database.rs:629-636), which the translation does not represent (idealisation I1): the premise
`dropsGuard g` says that the drop returns, and the run in which it panics is not stated.
Walked errors: the error `e` of the failing call has a cause chain that can be walked
(`walks e`, the domain of `AnyWalkedStrCtxSpec`); the `context` calls before it keep an
`Ok` (`AnyStrCtxPreservesOkSpec`).
message text not specified (idealisation I6)
Intent: the code database.rs:2034-2042 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new entry stays (doc comment database.rs:2009-2011).
-/
theorem store_new_certificate_closure_set_blob_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8) (a : String)
    (g : database.KeyIdGuard) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hset : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some cert) none = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyWalkedStrCtxSpec walks root Unit)
    (hwe : walks e) :
    ∃ e', newCertFn.call (d, ns, kt, u, cert, a) tx = ok (.Err e') ∧ root e' = root e := by
  sorry

/-- boundary(KeystoreDB::create_key_entry_internal, set_blob_internal): the statement pins the
arguments and the outcome of each step up to the failing one.
conditional: if the key entry is created with the guard `g`, the certificate `cert` is stored as
`CERT_CHAIN`, and `KeyMetaData::new` fails with `err` (it builds a `HashMap` with a `RandomState`,
which reads its seed from the OS on its first use in a thread and panics when that read fails; the
seeding is not idealised, I5), the transaction closure of `store_new_certificate` fails with `err`:
the panic is passed on, and no later step runs. Hypotheses: the outcomes of the steps up to that
one; the `context` assumptions.
The guard `g` is dropped while the panic unwinds; its drop locks the mutex of the key id lock and
panics when that lock is poisoned (database.rs:629-636), which aborts the process. The translation
does not represent the drop (idealisation I1): the premise `dropsGuard g` says that the drop
returns, and the run in which it panics is not stated.
Intent: the code database.rs:2044 (`KeyMetaData::new()` has no error path, and the closure does not
catch a panic). -/
theorem store_new_certificate_closure_metadata_new_fails
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8) (a : String)
    (g : database.KeyIdGuard) (err : Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (hset : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some cert) none = ok (.Ok ()))
    (hnew : database.KeyMetaData.new = fail err)
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec Unit) :
    newCertFn.call (d, ns, kt, u, cert, a) tx = fail err := by
  sorry

/-- boundary(KeystoreDB::create_key_entry_internal, set_blob_internal): the statement pins the
arguments and the outcome of each step up to the failing one.
conditional: if the key entry is created with the guard `g`, the certificate is stored and the empty
metadata `m0` is made, and reading the clock (`DateTime::now`, which fails before the epoch or when
the milliseconds overflow `i64`) returns an error `x`, the transaction closure of
`store_new_certificate` returns an error with the root cause of `x`, and no later step runs.
Hypotheses: the outcomes of the steps up to that one; the `context` assumptions.
The closure returns its error after the key entry was created, so the guard `g` is dropped on
this path; its drop locks the mutex of the key id lock and panics when that lock is poisoned
(database.rs:629-636), which the translation does not represent (idealisation I1): the premise
`dropsGuard g` says that the drop returns, and the run in which it panics is not stated.
message text not specified (idealisation I6)
Intent: the code database.rs:2044-2046 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new entry stays (doc comment database.rs:2009-2011).
-/
theorem store_new_certificate_closure_now_error (root : anyhow.Error → ErrRoot)
    (rootDt : database.DateTimeError → ErrRoot)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8) (a : String)
    (g : database.KeyIdGuard) (m0 : database.KeyMetaData)
    (x : database.DateTimeError)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hset : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some cert) none = ok (.Ok ()))
    (hnew : database.KeyMetaData.new = ok m0) (hnow : database.DateTime.now = ok (.Err x))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec Unit)
    (hdt : DateTimeStrCtxSpec rootDt root) :
    ∃ e', newCertFn.call (d, ns, kt, u, cert, a) tx = ok (.Err e') ∧ root e' = rootDt x := by
  sorry

/-- boundary(KeystoreDB::create_key_entry_internal, set_blob_internal, KeyMetaData::store_in_db):
the statement pins the arguments and the outcome of each step up to the failing one.
conditional: if the key entry is created with the guard `g`, the certificate is stored, the metadata
`m1` holds the creation date `t` read from the clock, and storing `m1` returns an error `e`, the
transaction closure of `store_new_certificate` returns an error with the root cause of `e`, and no
later step runs. Hypotheses: the outcomes of the steps up to that one; the `context` assumptions.
The closure returns its error after the key entry was created, so the guard `g` is dropped on
this path; its drop locks the mutex of the key id lock and panics when that lock is poisoned
(database.rs:629-636), which the translation does not represent (idealisation I1): the premise
`dropsGuard g` says that the drop returns, and the run in which it panics is not stated.
Walked errors: the error `e` of the failing call has a cause chain that can be walked
(`walks e`, the domain of `AnyWalkedStrCtxSpec`); the `context` calls before it keep an
`Ok` (`AnyStrCtxPreservesOkSpec`).
message text not specified (idealisation I6)
Intent: the code database.rs:2047-2049 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new entry stays (doc comment database.rs:2009-2011).
-/
theorem store_new_certificate_closure_metadata_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (rootDt : database.DateTimeError → ErrRoot)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8) (a : String)
    (g : database.KeyIdGuard) (m0 m1 : database.KeyMetaData)
    (t : database.DateTime) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hset : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some cert) none = ok (.Ok ()))
    (hnew : database.KeyMetaData.new = ok m0) (hnow : database.DateTime.now = ok (.Ok t))
    (hadd : database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) = ok m1)
    (hmeta : database.KeyMetaData.store_in_db m1 g tx = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyWalkedStrCtxSpec walks root Unit)
    (hdt : DateTimeStrCtxSpec rootDt root)
    (hwe : walks e) :
    ∃ e', newCertFn.call (d, ns, kt, u, cert, a) tx = ok (.Err e') ∧ root e' = root e := by
  sorry

/-- boundary(KeystoreDB::create_key_entry_internal, set_blob_internal, KeyMetaData::store_in_db,
rebind_alias): the statement pins the arguments and the outcome of each step up to the failing one.
conditional: if the key entry is created with the guard `g`, the certificate and the metadata are
stored, and binding the alias (the bytes `sa` of `a`) to the new entry returns an error `e`, the
transaction closure of `store_new_certificate` returns an error with the root cause of `e`, and no
later step runs. Hypotheses: the outcomes of the steps up to that one; the `context` assumptions.
The closure returns its error after the key entry was created, so the guard `g` is dropped on
this path; its drop locks the mutex of the key id lock and panics when that lock is poisoned
(database.rs:629-636), which the translation does not represent (idealisation I1): the premise
`dropsGuard g` says that the drop returns, and the run in which it panics is not stated.
Walked errors: the error `e` of the failing call has a cause chain that can be walked
(`walks e`, the domain of `AnyWalkedStrCtxSpec`); the `context` calls before it keep an
`Ok` (`AnyStrCtxPreservesOkSpec`).
message text not specified (idealisation I6)
Intent: the code database.rs:2051-2052 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new entry stays (doc comment database.rs:2009-2011).
-/
theorem store_new_certificate_closure_rebind_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (rootDt : database.DateTimeError → ErrRoot)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8) (a : String)
    (g : database.KeyIdGuard) (m0 m1 : database.KeyMetaData)
    (t : database.DateTime) (sa : Str) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hset : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some cert) none = ok (.Ok ()))
    (hnew : database.KeyMetaData.new = ok m0) (hnow : database.DateTime.now = ok (.Ok t))
    (hadd : database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) = ok m1)
    (hmeta : database.KeyMetaData.store_in_db m1 g tx = ok (.Ok ()))
    (hsd : ExternalsMore.StringDerefSpec) (hsa : sa.val = ExternalsMore.utf8Bytes a)
    (hrebind : database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec Unit)
    (h3 : ExternalsMore.AnyWalkedStrCtxSpec walks root Bool)
    (hdt : DateTimeStrCtxSpec rootDt root)
    (hwe : walks e) :
    ∃ e', newCertFn.call (d, ns, kt, u, cert, a) tx = ok (.Err e') ∧ root e' = root e := by
  sorry

/-- dropped effect: key-id lock release (the drop of the `KeyIdGuard` that the closure took, when a
later step or the commit fails, database.rs:629-636) and the rollback of the transaction when it is
dropped; the model does not represent these drops (idealisations I1, I2).
conditional: an accepted descriptor (alias `a`, domain `APP` or `SELINUX`, no blob). When the first
attempt of `with_transaction` returns and is final with the result `r0` (`TxFirstAttempt`) and the
method returns `r1`, `r1` is `r0` with context messages added to an error (`ContextOutcome`). The
database returned keeps the `gc` and `perboot` of `self` (`DbFrame`); its connection is SQLite state
that the model does not represent. The transaction is run in the immediate mode
`TX_store_new_certificate` on the tuple of the domain, the namespace, the key type, the uuid, the
certificate and the alias. Hypotheses: `watch` returns, and so does the drop of its watch point when
the method returns (`WatchDropReturns drops w`); the contract for `with_transaction`, and the
connection of `self` is one of keystore2 (`KeystoreConn stock`); the first attempt with that closure
and the observations `begin`, `commit` (after the closure) and `drops` (the drop of the watch point
returns); the method returns `r1` (the contract for `with_transaction` is stated on its returning
path: a run in which the drop of a guard panics on a poisoned key id mutex, database.rs:629-636,
does not return); `format` and `from_str_nonconst` do not panic. If this call to
`with_transaction` returns an error, its cause chain is stable and
terminates, and the outer String context preserves its root.
Intent: doc comment database.rs:2009-2011, the struct database.rs:823-827 (no method assigns `gc`
or `perboot`) and the test `test_insert_and_load_certificate_entry_domain_app`
(database/tests.rs:565-598). -/
theorem store_new_certificate_transaction (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (cert : Slice Std.U8) (km_uuid : database.Uuid) (a : String)
    (w : Option watchdog_rs.WatchPoint)
    (r0 : core.result.Result database.KeyIdGuard anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (halias : key.alias = some a) (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hblob : key.blob = none)
    (hfirst : TxFirstAttempt walks code begin commit drops newCertFn
      (key.domain, key.nspace, key_type, km_uuid, cert, a)
      self (database.TransactionBehavior.Immediate (toStr "TX_store_new_certificate")) r0)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard)
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction newCertFn self
        (.Immediate (toStr "TX_store_new_certificate")) (key.domain, key.nspace, key_type, km_uuid, cert, a) =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result database.KeyIdGuard anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.store_new_certificate self key key_type cert km_uuid =
      ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1 := by
  sorry

/-- dropped effect: key-id lock release (a `KeyIdGuard` that the closure took is dropped while the
panic unwinds, database.rs:629-636) and the rollback of the transaction when it is dropped; the
model does not represent these drops (idealisations I1, I2).
conditional: an accepted descriptor (alias `a`, domain `APP` or `SELINUX`, no blob). When the
transaction `TX_store_new_certificate` starts with `tx`, the watch point of `with_transaction` and
its drop return, and the transaction closure fails with `err` on `tx` (a panic, for example of
`KeyMetaData::new`, see `store_new_certificate_closure_metadata_new_fails`), the call fails with
`err`: the panic is passed on. Hypotheses: `watch` returns, and the drop of its watch point, which
runs while the panic unwinds, returns (`WatchDropReturns drops w`); the contract for
`with_transaction`, and the connection of `self` is one of keystore2 (`KeystoreConn stock`); the
start of the transaction (`begin`), its watch point (`TxWatchReturns`), the drop of the transaction
while the panic unwinds (`dropsTx tx`: it rolls back, and a run in which it blocks forever does not
fail) and the failure of the closure.
Intent: the code database.rs:2031-2055 (neither `with_transaction` nor `store_new_certificate`
catches a panic of the closure). -/
theorem store_new_certificate_transaction_fails (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (cert : Slice Std.U8) (km_uuid : database.Uuid) (a : String)
    (w : Option watchdog_rs.WatchPoint) (tx : rusqlite.transaction.Transaction) (err : Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (halias : key.alias = some a) (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hblob : key.blob = none)
    (hbegin : begin self
      (database.TransactionBehavior.Immediate (toStr "TX_store_new_certificate")) = .Ok tx)
    (htw : TxWatchReturns drops
      (database.TransactionBehavior.Immediate (toStr "TX_store_new_certificate")))
    (hdtx : dropsTx tx)
    (hfail : newCertFn.call (key.domain, key.nspace, key_type, km_uuid, cert, a) tx = fail err) :
    database.KeystoreDB.store_new_certificate self key key_type cert km_uuid = fail err := by
  sorry
