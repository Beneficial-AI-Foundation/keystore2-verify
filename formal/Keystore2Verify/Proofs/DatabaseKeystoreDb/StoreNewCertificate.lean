import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorems for `keystore2::database::KeystoreDB::store_new_certificate`

`store_new_certificate` stores a certificate as a new key entry with an alias. It rejects a
descriptor that is not valid before the transaction starts. The closure of the transaction creates
the entry, stores the certificate and its metadata, and binds the alias.

The check of the descriptor is the one of `store_new_key`: an alias, the domain `APP` (0) or
`SELINUX` (2), and no blob. Every other descriptor returns the same error before the transaction
starts (the spec theorem of the method). An accepted descriptor goes to an immediate transaction
`TX_store_new_certificate` (`store_new_certificate_transaction`). Its closure creates the key entry,
stores the certificate as the certificate chain (`CERT_CHAIN`), stores metadata with the creation
date read from the clock, and binds the alias to the new entry; it asks for garbage collection when
the alias displaced a key. The helpers it calls are not translated, and their SQLite effects are
not modelled.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
  renaming INVALID_ARGUMENT → invalidArgument

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::store_new_certificate`**

conditional: a descriptor without an alias, with an alias and a domain that is neither `APP` (0)
nor `SELINUX` (2), or with an alias, the domain `APP` or `SELINUX` and a blob, is rejected. The
result is an `Err` whose root cause is the keystore2 error `Rc INVALID_ARGUMENT`, and the database
is returned unchanged. In the Rust source this path returns before `with_transaction` is called;
an accepted descriptor is `store_new_certificate_transaction`. Hypotheses: `watch` returns, and so
does the drop of its watch point when the method returns (`WatchDropReturns drops w`); `format` and
`from_str_nonconst` do not panic; the `context` assumption for a keystore2 error; the descriptor is
rejected.
message text not specified (idealisation I6)
Intent: the context message database.rs:2028 ("Need alias and domain must be APP or SELINUX.") of
the check database.rs:2021-2030, and the doc comment database.rs:2009-2011 (the new entry is
bound to the given alias).
Intent: the context message database.rs:2028 ("Need alias and domain must be APP or SELINUX.").
Intent: the check database.rs:2021-2030, whose accepted patterns require `blob: None` (a new entry
is addressed by its alias, not by a blob). -/
@[step]
theorem store_new_certificate_spec (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (cert : Slice Std.U8) (km_uuid : database.Uuid)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_certificate") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hkey : key.alias = none ∨ (key.domain ≠ 0#i32 ∧ key.domain ≠ 2#i32) ∨
      key.blob ≠ none)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : KsErrCtxSpec root database.KeyIdGuard) :
    store_new_certificate self key key_type cert km_uuid ⦃ (res, db1) =>
      db1 = self ∧
      match res with
      | .Ok _ => False
      | .Err e => root e = ErrRoot.ks (error.Error.Rc invalidArgument) ⦄ := by
  sorry

end keystore2.database.KeystoreDB

namespace keystore2.database.KeystoreDB.store_new_certificate.closure.Insts.CoreOpsFunctionFnTupleShared6TransactionResultPairBoolKeyIdGuardError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.SpecStyle

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::store_new_certificate::{impl core::ops::function::Fn<(&'_6 rusqlite::transaction::Transaction<'_7>,), core::result::Result<(bool, keystore2::database::KeyIdGuard), anyhow::Error>> for keystore2::database::{keystore2::database::KeystoreDB}::store_new_certificate::{closure}<'_0, '_1, '_2, '_3, '_4, '_5>}::call`**

boundary(KeystoreDB::create_key_entry_internal, set_blob_internal, KeyMetaData::store_in_db,
rebind_alias): the statement pins the arguments and the outcome of each helper call of the
closure. The rows they write are SQLite state that the model does not represent.
conditional: the transaction closure of `store_new_certificate`, on the domain `d`, the namespace
`ns`, the key type `kt`, the uuid `u`, the certificate `cert` and the alias `a`, runs its steps in
order: create the key entry, store the certificate with the new key id `g` as `CERT_CHAIN` with no
metadata, make the empty metadata `m0` (`KeyMetaData::new`), read the creation date `t` once from
the clock (`DateTime::now`, which fails before the epoch or when the milliseconds overflow `i64`),
add it (`m1`), store `m1`, and bind the alias (the bytes `sa` of `a`) to the new entry. It returns
`Ok (b, g)` when every step returns: `g` is the guard of the new key entry and `b` is what
`rebind_alias` returned (a key was displaced); with the contract for `rebind_alias`
(`RebindAliasFlagContract`, with the observation `updated` of the count of rows that its first
`UPDATE` changes), `b` is true exactly when that count is positive. If a step returns an error `x`, the closure returns an error `e` with
the root cause of `x` (for the store steps, `x` with a context added, `WithStrContext`), and no
later step runs.
Hypotheses: each step that the path reaches returns, and the `context` call after a store step
keeps its result (`StrCtxKeeps root`: an `Ok` stays the same, an `Err x` gets the root cause of
`x`): creating the entry always; storing the certificate when the entry was created; when the
certificate was stored, `KeyMetaData::new` and `DateTime::now` return (a panic of
`KeyMetaData::new` is `store_new_certificate_closure_metadata_new_fails`) and the `context`
assumption for a `DateTimeError` (`DateTimeStrCtxSpec`); `KeyMetaData::add` when the clock was
read; storing the metadata when it was made; when it was stored, `deref` of the alias
(`StringDerefSpec`) and the rebind for the bytes `sa` of `a`; when the rebind returns `Ok b`, the
contract for `rebind_alias` (`RebindAliasFlagContract`). Only when the key entry was created
and a later step returns an error (storing the certificate, `DateTime::now`, storing the metadata
or the rebind): `dropsGuard g`. On such a path the closure returns its error after the key entry
was created, so the guard `g` is dropped; its drop locks the mutex of the key id lock and panics
when that lock is poisoned (database.rs:629-636), which the translation does not represent
(idealisation I1): the premise `dropsGuard g` says that the drop returns, and the run in which it
panics is not stated. On a successful return the closure moves `g` into its result
(database.rs:2053) and does not drop it, so no premise about the drop is needed there.
Walked errors: `StrCtxKeeps root` on an error follows from `AnyWalkedStrCtxSpec` when the error
has a cause chain that can be walked (`walks e`), and on an `Ok` from `AnyStrCtxPreservesOkSpec`.
message text not specified (idealisation I6)
Intent: doc comment database.rs:2009-2011 (the function creates a new key entry, populates the
blob field and metadata, and rebinds the alias) and the test
`test_insert_and_load_certificate_entry_domain_app` (database/tests.rs:565-598), which loads a pure
certificate entry with the chain set to the certificate.
Intent: the code database.rs:2032-2033 (`.context(..)?` returns at once), so that
`with_transaction` rolls the transaction back.
Intent: the code database.rs:2034-2042 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new entry stays (doc comment database.rs:2009-2011).
Intent: the code database.rs:2044-2046 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new entry stays (doc comment database.rs:2009-2011).
Intent: the code database.rs:2047-2049 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new entry stays (doc comment database.rs:2009-2011).
Intent: the code database.rs:2051-2052 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new entry stays (doc comment database.rs:2009-2011).
-/
@[step]
theorem call_spec (root : anyhow.Error → ErrRoot)
    (rootDt : database.DateTimeError → ErrRoot)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (cert : Slice Std.U8) (a : String)
    (dropsGuard : database.KeyIdGuard → Prop)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u ⦃ StrCtxKeeps root ⦄)
    (hdropg : ∀ g, database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) →
      ((∃ x, database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
          (some cert) none = ok (.Err x)) ∨
        (∃ m0 x, database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
            (some cert) none = ok (.Ok ()) ∧
          database.KeyMetaData.new = ok m0 ∧ database.DateTime.now = ok (.Err x)) ∨
        (∃ m0 t m1 x, database.KeystoreDB.set_blob_internal tx g
            database.SubComponentType.CERT_CHAIN (some cert) none = ok (.Ok ()) ∧
          database.KeyMetaData.new = ok m0 ∧ database.DateTime.now = ok (.Ok t) ∧
          database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) = ok m1 ∧
          database.KeyMetaData.store_in_db m1 g tx = ok (.Err x)) ∨
        (∃ (m0 : database.KeyMetaData) (t : database.DateTime) (m1 : database.KeyMetaData)
            (sa : Str) (x : anyhow.Error),
          database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
            (some cert) none = ok (.Ok ()) ∧
          database.KeyMetaData.new = ok m0 ∧ database.DateTime.now = ok (.Ok t) ∧
          database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) = ok m1 ∧
          database.KeyMetaData.store_in_db m1 g tx = ok (.Ok ()) ∧
          sa.val = ExternalsMore.utf8Bytes a ∧
          database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Err x))) →
      dropsGuard g)
    (hset : ∀ g, database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
        (some cert) none ⦃ StrCtxKeeps root ⦄)
    (hnew : ∀ g, database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
        (some cert) none = ok (.Ok ()) →
      database.KeyMetaData.new ⦃ fun _ => True ⦄ ∧
      database.DateTime.now ⦃ fun _ => True ⦄ ∧
      DateTimeStrCtxSpec rootDt root)
    (hadd : ∀ g m0 t, database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
        (some cert) none = ok (.Ok ()) →
      database.KeyMetaData.new = ok m0 → database.DateTime.now = ok (.Ok t) →
      database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) ⦃ fun _ => True ⦄)
    (hmeta : ∀ g m0 t m1, database.KeystoreDB.create_key_entry_internal tx d ns kt u =
        ok (.Ok g) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
        (some cert) none = ok (.Ok ()) →
      database.KeyMetaData.new = ok m0 → database.DateTime.now = ok (.Ok t) →
      database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) = ok m1 →
      database.KeyMetaData.store_in_db m1 g tx ⦃ StrCtxKeeps root ⦄)
    (hrebind : ∀ g m0 t m1, database.KeystoreDB.create_key_entry_internal tx d ns kt u =
        ok (.Ok g) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
        (some cert) none = ok (.Ok ()) →
      database.KeyMetaData.new = ok m0 → database.DateTime.now = ok (.Ok t) →
      database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) = ok m1 →
      database.KeyMetaData.store_in_db m1 g tx = ok (.Ok ()) →
      ExternalsMore.StringDerefSpec ∧ ∀ sa : Str, sa.val = ExternalsMore.utf8Bytes a →
        database.KeystoreDB.rebind_alias tx g sa d ns kt ⦃ StrCtxKeeps root ⦄)
    (updated : rusqlite.transaction.Transaction → database.KeyIdGuard → Str → Std.I32 →
      Std.I64 → database.KeyType → Nat)
    (hflag : ∀ g m0 t m1 (sa : Str) b,
      database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
        (some cert) none = ok (.Ok ()) →
      database.KeyMetaData.new = ok m0 → database.DateTime.now = ok (.Ok t) →
      database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) = ok m1 →
      database.KeyMetaData.store_in_db m1 g tx = ok (.Ok ()) →
      sa.val = ExternalsMore.utf8Bytes a →
      database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Ok b) →
      RebindAliasFlagContract updated) :
    call (d, ns, kt, u, cert, a) tx ⦃ (result :
        core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      match result with
      | .Ok (b, g) =>
          database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) ∧
          database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
            (some cert) none = ok (.Ok ()) ∧
          ∃ (m0 : database.KeyMetaData) (t : database.DateTime) (m1 : database.KeyMetaData)
            (sa : Str), database.KeyMetaData.new = ok m0 ∧
            database.DateTime.now = ok (.Ok t) ∧
            database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) = ok m1 ∧
            database.KeyMetaData.store_in_db m1 g tx = ok (.Ok ()) ∧
            sa.val = ExternalsMore.utf8Bytes a ∧
            database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Ok b) ∧
            b = decide (0 < updated tx g sa d ns kt)
      | .Err e =>
          (∃ x, database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Err x) ∧
            WithStrContext database.KeyIdGuard x e ∧ root e = root x) ∨
          (∃ g x, database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) ∧
            database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
              (some cert) none = ok (.Err x) ∧
            WithStrContext Unit x e ∧ root e = root x) ∨
          (∃ g m0 x, database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) ∧
            database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
              (some cert) none = ok (.Ok ()) ∧
            database.KeyMetaData.new = ok m0 ∧ database.DateTime.now = ok (.Err x) ∧
            root e = rootDt x) ∨
          (∃ g m0 t m1 x, database.KeystoreDB.create_key_entry_internal tx d ns kt u =
              ok (.Ok g) ∧
            database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
              (some cert) none = ok (.Ok ()) ∧
            database.KeyMetaData.new = ok m0 ∧ database.DateTime.now = ok (.Ok t) ∧
            database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) = ok m1 ∧
            database.KeyMetaData.store_in_db m1 g tx = ok (.Err x) ∧
            WithStrContext Unit x e ∧ root e = root x) ∨
          (∃ (g : database.KeyIdGuard) (m0 : database.KeyMetaData) (t : database.DateTime)
              (m1 : database.KeyMetaData) (sa : Str) (x : anyhow.Error),
            database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g) ∧
            database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
              (some cert) none = ok (.Ok ()) ∧
            database.KeyMetaData.new = ok m0 ∧ database.DateTime.now = ok (.Ok t) ∧
            database.KeyMetaData.add m0 (database.KeyMetaEntry.CreationDate t) = ok m1 ∧
            database.KeyMetaData.store_in_db m1 g tx = ok (.Ok ()) ∧
            sa.val = ExternalsMore.utf8Bytes a ∧
            database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Err x) ∧
            WithStrContext Bool x e ∧ root e = root x) ⦄ := by
  sorry

end keystore2.database.KeystoreDB.store_new_certificate.closure.Insts.CoreOpsFunctionFnTupleShared6TransactionResultPairBoolKeyIdGuardError

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.Permission (KeyDesc)
open database.KeystoreDB.store_new_certificate.closure.Insts renaming
  CoreOpsFunctionFnTupleShared6TransactionResultPairBoolKeyIdGuardError → newCertFn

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

end Keystore2Verify.DatabaseKeystoreDb
