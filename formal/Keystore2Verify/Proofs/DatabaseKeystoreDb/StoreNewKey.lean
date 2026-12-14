import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorems for `keystore2::database::KeystoreDB::store_new_key`

`store_new_key` stores a new key with an alias. It rejects a descriptor that is not valid before
the transaction starts. The closure of the transaction creates the key entry, stores the blobs,
the certificates, the parameters and the metadata, and binds the alias.

An accepted descriptor has an alias, the domain `APP` (0) or `SELINUX` (2), and no blob. Every
other descriptor returns the same error before the transaction starts (the spec theorem of the
method). An accepted descriptor goes to an immediate transaction `TX_store_new_key`
(`store_new_key_transaction`). The helpers that the closure calls are not translated, and their
SQLite effects are not modelled.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)
open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode
  renaming INVALID_ARGUMENT → invalidArgument

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::store_new_key`**

conditional: a descriptor without an alias, with an alias and a domain that is neither `APP` (0)
nor `SELINUX` (2) (whatever its blob), or with an alias, the domain `APP` or `SELINUX` and a blob,
is rejected. The result is an `Err` whose root cause is the keystore2 error `Rc INVALID_ARGUMENT`,
and the database is returned unchanged. In the Rust source this path returns before
`with_transaction` is called; an accepted descriptor is `store_new_key_transaction`. Hypotheses:
`watch` returns, and so does the drop of its watch point when the method returns
(`WatchDropReturns drops w`); `format` and `from_str_nonconst` do not panic; the `context`
assumption for a keystore2 error; the descriptor is rejected.
message text not specified (idealisation I6)
Intent: the context message database.rs:1949 ("Need alias and domain must be APP or SELINUX.") of
the check database.rs:1942-1951, and the doc comment database.rs:1925-1926 (the new key is bound to
the given alias).
Intent: the context message database.rs:1949 ("Need alias and domain must be APP or SELINUX.").
Intent: the check database.rs:1942-1951, whose accepted patterns require `blob: None` (a new key
is addressed by its alias, not by a blob). -/
@[step]
theorem store_new_key_spec (root : anyhow.Error → ErrRoot)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blob_info : database.BlobInfo) (cert_info : database.CertificateInfo)
    (metadata : database.KeyMetaData) (km_uuid : database.Uuid)
    (w : Option watchdog_rs.WatchPoint)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (drops : watchdog_rs.WatchPoint → Prop) (hwdrop : WatchDropReturns drops w)
    (hkey : key.alias = none ∨ (key.domain ≠ 0#i32 ∧ key.domain ≠ 2#i32) ∨
      key.blob ≠ none)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : KsErrCtxSpec root database.KeyIdGuard) :
    store_new_key self key key_type params blob_info cert_info metadata km_uuid
        ⦃ ((res : core.result.Result database.KeyIdGuard anyhow.Error),
          (db1 : database.KeystoreDB)) =>
      db1 = self ∧
      match res with
      | .Ok _ => False
      | .Err e => root e = ErrRoot.ks (error.Error.Rc invalidArgument) ⦄ := by
  sorry

end keystore2.database.KeystoreDB

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.Permission (KeyDesc)
open database.KeystoreDB.store_new_key.closure.Insts renaming
  CoreOpsFunctionFnTupleShared10TransactionResultPairBoolKeyIdGuardError → newKeyFn

/-! The transaction closure of `store_new_key` has no single spec theorem. Its statements are one
triple per outcome (`store_new_key_closure_ok` and the eight `store_new_key_closure_*_error`
triples) and the equation `store_new_key_closure_create_fails` for a panic.

What the model does not observe: the translation models `set_blob_internal` as a function of its
arguments. When the superseded blob and its metadata equal the key blob and its metadata
(`BlobInfo::new_with_superseded(b, m, Some((b, m)))`, database.rs:667), the two successive writes
of database.rs:1962-1983 are one Lean term, so the model gives both calls the same outcome. SQLite
can accept the first write and return an error (for example `SQLITE_FULL`) on the second. No
statement about the translation can describe that run, in this form or in any other.

Why the nine triples stay separate: this is a choice of presentation, not a consequence of that
limit. One triple whose domain is the union of their guards, with the post-condition of each case
whose guard holds, states the same as the nine triples and needs no premise that keeps the two
writes apart. On equal arguments it still allows success, as `store_new_key_closure_ok` does, and
`store_new_key_closure_key_blob_error`, the case in which the two calls must have different
results, already has hypotheses that contradict each other on that input (`hsup` gives `Ok` and
`hkey` gives `Err` for the same term). That triple would only restate the nine guards in one
hypothesis, so the cases keep their own statements. -/

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{impl core::ops::function::Fn<(&'_10 rusqlite::transaction::Transaction<'_11>,), core::result::Result<(bool, keystore2::database::KeyIdGuard), anyhow::Error>> for keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{closure}<'_0, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9>}::call`**

boundary(KeystoreDB::create_key_entry_internal, set_blob_internal, insert_keyparameter_internal,
KeyMetaData::store_in_db, rebind_alias): the statement pins the arguments and the outcome of each
helper call of the closure. The rows they write are SQLite state that the model does not represent.
conditional: the transaction closure of `store_new_key`, on the domain `d`, the namespace `ns`, the
key type `kt`, the uuid `u`, the blob information `bi`, the certificate information `ci`, the
parameters, the metadata `md` and the alias `a`, returns `Ok (b || superseded, g)` when every helper
call returns `Ok`: `g` is the guard of the new key entry, `b` is what `rebind_alias` returned (a key
was displaced), and `superseded` says that `bi` has a superseded blob. The helpers are called with
the new key id `g`: the superseded blob (if any) and then the key blob, with their metadata, as
`KEY_BLOB`; the certificate as `CERT` and the chain as `CERT_CHAIN` (if any); the parameters; the
metadata; and `rebind_alias` with the alias, the domain, the namespace and the key type.
Hypotheses: the outcomes of the helper calls; `deref` of the alias gives `sa` (`StringDerefSpec`);
the `context` assumption for `anyhow::Error` at the three result types.
Intent: doc comment database.rs:1924-1928 (the function creates a new key entry, populates the blob,
key parameter and metadata fields, rebinds the alias, and returns a hint for the garbage collector),
the comment database.rs:1957-1961 (the superseded blob is stored first so that the collector deletes
it), and the test `test_many_rebind_same_alias` (database/tests.rs:3150), which sees one live key
per alias. -/
theorem store_new_key_closure_ok
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (g : database.KeyIdGuard) (sa : Str) (b : Bool)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (hsup : ∀ sb smd, bi.superseded_blob = some (sb, smd) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB (some sb)
        (some smd) = ok (.Ok ()))
    (hkey : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
      (some bi.blob) (some bi.metadata) = ok (.Ok ()))
    (hcert : ∀ c, ci.cert = some c →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT
        (some (alloc.vec.Vec.deref c)) none = ok (.Ok ()))
    (hchain : ∀ c, ci.cert_chain = some c →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
        (some (alloc.vec.Vec.deref c)) none = ok (.Ok ()))
    (hparams : database.KeystoreDB.insert_keyparameter_internal tx g params = ok (.Ok ()))
    (hmeta : database.KeyMetaData.store_in_db md g tx = ok (.Ok ()))
    (hsd : ExternalsMore.StringDerefSpec) (hsa : sa.val = ExternalsMore.utf8Bytes a)
    (updated : rusqlite.transaction.Transaction → database.KeyIdGuard → Str → Std.I32 →
      Std.I64 → database.KeyType → Nat) (hflag : RebindAliasFlagContract updated)
    (hrebind : database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Ok b))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec Unit)
    (h3 : ExternalsMore.AnyStrCtxPreservesOkSpec Bool) :
    newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃ (result :
        core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      result = .Ok (b || bi.superseded_blob.isSome, g) ∧
      b = decide (0 < updated tx g sa d ns kt) ⦄ := by
  sorry


/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{impl core::ops::function::Fn<(&'_10 rusqlite::transaction::Transaction<'_11>,), core::result::Result<(bool, keystore2::database::KeyIdGuard), anyhow::Error>> for keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{closure}<'_0, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9>}::call`**

boundary(KeystoreDB::create_key_entry_internal): the statement pins the arguments and the outcome
of the call. conditional: if creating the key entry returns an error `e`, the transaction closure
of `store_new_key` returns an error with the root cause of `e`, and no other helper is called.
Hypotheses: `create_key_entry_internal` returns `Err e`; the `context` assumption for
`anyhow::Error`.
Walked errors: the error `e` of the failing call has a cause chain that can be walked
(`walks e`, the domain of `AnyWalkedStrCtxSpec`).
message text not specified (idealisation I6)
Intent: the code database.rs:1953-1954 (`.context(..)?` returns at once), so that
`with_transaction` rolls the transaction back. -/
theorem store_new_key_closure_create_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Err e))
    (h1 : ExternalsMore.AnyWalkedStrCtxSpec walks root database.KeyIdGuard)
    (hwe : walks e) :
    newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃ (result :
        core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = root e ⦄ := by
  sorry


/-- boundary(KeystoreDB::create_key_entry_internal): the statement pins the arguments and the
outcome of the call. conditional: if creating the key entry fails with `err` (a panic:
`rand::random` in `insert_with_retry`, database.rs:2997, seeds the thread's generator from the OS on
its first use in a thread and panics when that read fails, a seeding that is not idealised, I5; or
the mutex of the key id lock is poisoned, database.rs:600-602), the transaction closure of
`store_new_key` fails with `err`: the panic is passed on, and no other helper is called. No guard
exists yet on this path. Hypothesis: the outcome of `create_key_entry_internal`.
Intent: the code database.rs:1953-1954 (the closure calls `create_key_entry_internal` first and does
not catch a panic). -/
theorem store_new_key_closure_create_fails
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (err : Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = fail err) :
    newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx = fail err := by
  sorry


/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{impl core::ops::function::Fn<(&'_10 rusqlite::transaction::Transaction<'_11>,), core::result::Result<(bool, keystore2::database::KeyIdGuard), anyhow::Error>> for keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{closure}<'_0, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9>}::call`**

boundary(KeystoreDB::create_key_entry_internal, set_blob_internal): the statement pins the
arguments and the outcome of each helper call up to the failing one.
conditional: if the key entry is created with the guard `g`, and storing the superseded blob `sb`
(with its metadata `smd`) as `KEY_BLOB` returns an error `e`, the transaction closure of
`store_new_key` returns an error with the root cause of `e`, and no later step runs. Hypotheses: the
outcomes of the calls up to that one; the `context` assumptions for `anyhow::Error`.
The closure returns its error after the key entry was created, so the guard `g` is dropped on
this path; its drop locks the mutex of the key id lock and panics when that lock is poisoned
(database.rs:629-636), which the translation does not represent (idealisation I1): the premise
`dropsGuard g` says that the drop returns, and the run in which it panics is not stated.
Walked errors: the error `e` of the failing call has a cause chain that can be walked
(`walks e`, the domain of `AnyWalkedStrCtxSpec`); the `context` calls before it keep an
`Ok` (`AnyStrCtxPreservesOkSpec`).
message text not specified (idealisation I6)
Intent: the code database.rs:1962-1970 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new key stays (doc comment database.rs:1924-1928). -/
theorem store_new_key_closure_superseded_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (g : database.KeyIdGuard)
    (sb : Slice Std.U8) (smd : database.BlobMetaData) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hsb : bi.superseded_blob = some (sb, smd))
    (hset : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB (some sb)
      (some smd) = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyWalkedStrCtxSpec walks root Unit)
    (hwe : walks e) :
    newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃ (result :
        core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = root e ⦄ := by
  sorry


/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{impl core::ops::function::Fn<(&'_10 rusqlite::transaction::Transaction<'_11>,), core::result::Result<(bool, keystore2::database::KeyIdGuard), anyhow::Error>> for keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{closure}<'_0, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9>}::call`**

boundary(KeystoreDB::create_key_entry_internal, set_blob_internal): the statement pins the
arguments and the outcome of each helper call up to the failing one.
conditional: if the key entry is created with the guard `g`, the superseded blob (if any) is stored,
and storing the key blob with its metadata as `KEY_BLOB` returns an error `e`, the transaction
closure of `store_new_key` returns an error with the root cause of `e`, and no later step runs.
Hypotheses: the outcomes of the calls up to that one; the `context` assumptions for `anyhow::Error`.
The closure returns its error after the key entry was created, so the guard `g` is dropped on
this path; its drop locks the mutex of the key id lock and panics when that lock is poisoned
(database.rs:629-636), which the translation does not represent (idealisation I1): the premise
`dropsGuard g` says that the drop returns, and the run in which it panics is not stated.
Walked errors: the error `e` of the failing call has a cause chain that can be walked
(`walks e`, the domain of `AnyWalkedStrCtxSpec`); the `context` calls before it keep an
`Ok` (`AnyStrCtxPreservesOkSpec`).
message text not specified (idealisation I6)
Intent: the code database.rs:1976-1983 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new key stays (doc comment database.rs:1924-1928). -/
theorem store_new_key_closure_key_blob_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (g : database.KeyIdGuard) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hsup : ∀ sb smd, bi.superseded_blob = some (sb, smd) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB (some sb)
        (some smd) = ok (.Ok ()))
    (hkey : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
      (some bi.blob) (some bi.metadata) = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyWalkedStrCtxSpec walks root Unit)
    (hwe : walks e) :
    newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃ (result :
        core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = root e ⦄ := by
  sorry


/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{impl core::ops::function::Fn<(&'_10 rusqlite::transaction::Transaction<'_11>,), core::result::Result<(bool, keystore2::database::KeyIdGuard), anyhow::Error>> for keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{closure}<'_0, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9>}::call`**

boundary(KeystoreDB::create_key_entry_internal, set_blob_internal): the statement pins the
arguments and the outcome of each helper call up to the failing one.
conditional: if the key entry is created with the guard `g`, the superseded blob (if any) and the
key blob are stored, and storing the certificate `c` as `CERT` returns an error `e`, the transaction
closure of `store_new_key` returns an error with the root cause of `e`, and no later step runs.
Hypotheses: the outcomes of the calls up to that one; the `context` assumptions for `anyhow::Error`.
The closure returns its error after the key entry was created, so the guard `g` is dropped on
this path; its drop locks the mutex of the key id lock and panics when that lock is poisoned
(database.rs:629-636), which the translation does not represent (idealisation I1): the premise
`dropsGuard g` says that the drop returns, and the run in which it panics is not stated.
Walked errors: the error `e` of the failing call has a cause chain that can be walked
(`walks e`, the domain of `AnyWalkedStrCtxSpec`); the `context` calls before it keep an
`Ok` (`AnyStrCtxPreservesOkSpec`).
message text not specified (idealisation I6)
Intent: the code database.rs:1984-1987 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new key stays (doc comment database.rs:1924-1928). -/
theorem store_new_key_closure_cert_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (g : database.KeyIdGuard)
    (c : alloc.vec.Vec Std.U8) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hsup : ∀ sb smd, bi.superseded_blob = some (sb, smd) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB (some sb)
        (some smd) = ok (.Ok ()))
    (hkey : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
      (some bi.blob) (some bi.metadata) = ok (.Ok ()))
    (hc : ci.cert = some c)
    (hcert : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT
      (some (alloc.vec.Vec.deref c)) none = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyWalkedStrCtxSpec walks root Unit)
    (hwe : walks e) :
    newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃ (result :
        core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = root e ⦄ := by
  sorry


/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{impl core::ops::function::Fn<(&'_10 rusqlite::transaction::Transaction<'_11>,), core::result::Result<(bool, keystore2::database::KeyIdGuard), anyhow::Error>> for keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{closure}<'_0, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9>}::call`**

boundary(KeystoreDB::create_key_entry_internal, set_blob_internal): the statement pins the
arguments and the outcome of each helper call up to the failing one.
conditional: if the key entry is created with the guard `g`, the blobs and the certificate (if any)
are stored, and storing the chain `c` as `CERT_CHAIN` returns an error `e`, the transaction closure
of `store_new_key` returns an error with the root cause of `e`, and no later step runs. Hypotheses:
the outcomes of the calls up to that one; the `context` assumptions for `anyhow::Error`.
The closure returns its error after the key entry was created, so the guard `g` is dropped on
this path; its drop locks the mutex of the key id lock and panics when that lock is poisoned
(database.rs:629-636), which the translation does not represent (idealisation I1): the premise
`dropsGuard g` says that the drop returns, and the run in which it panics is not stated.
Walked errors: the error `e` of the failing call has a cause chain that can be walked
(`walks e`, the domain of `AnyWalkedStrCtxSpec`); the `context` calls before it keep an
`Ok` (`AnyStrCtxPreservesOkSpec`).
message text not specified (idealisation I6)
Intent: the code database.rs:1988-1997 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new key stays (doc comment database.rs:1924-1928). -/
theorem store_new_key_closure_chain_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (g : database.KeyIdGuard)
    (c : alloc.vec.Vec Std.U8) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hsup : ∀ sb smd, bi.superseded_blob = some (sb, smd) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB (some sb)
        (some smd) = ok (.Ok ()))
    (hkey : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
      (some bi.blob) (some bi.metadata) = ok (.Ok ()))
    (hcert : ∀ c, ci.cert = some c →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT
        (some (alloc.vec.Vec.deref c)) none = ok (.Ok ()))
    (hc : ci.cert_chain = some c)
    (hchain : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
      (some (alloc.vec.Vec.deref c)) none = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyWalkedStrCtxSpec walks root Unit)
    (hwe : walks e) :
    newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃ (result :
        core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = root e ⦄ := by
  sorry


/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{impl core::ops::function::Fn<(&'_10 rusqlite::transaction::Transaction<'_11>,), core::result::Result<(bool, keystore2::database::KeyIdGuard), anyhow::Error>> for keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{closure}<'_0, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9>}::call`**

boundary(KeystoreDB::create_key_entry_internal, set_blob_internal,
insert_keyparameter_internal): the statement pins the arguments and the outcome of each helper call
up to the failing one.
conditional: if the key entry is created with the guard `g`, the blobs, the certificate and the
chain (if any) are stored, and storing the parameters returns an error `e`, the transaction closure
of `store_new_key` returns an error with the root cause of `e`, and no later step runs. Hypotheses:
the outcomes of the calls up to that one; the `context` assumptions for `anyhow::Error`.
The closure returns its error after the key entry was created, so the guard `g` is dropped on
this path; its drop locks the mutex of the key id lock and panics when that lock is poisoned
(database.rs:629-636), which the translation does not represent (idealisation I1): the premise
`dropsGuard g` says that the drop returns, and the run in which it panics is not stated.
Walked errors: the error `e` of the failing call has a cause chain that can be walked
(`walks e`, the domain of `AnyWalkedStrCtxSpec`); the `context` calls before it keep an
`Ok` (`AnyStrCtxPreservesOkSpec`).
message text not specified (idealisation I6)
Intent: the code database.rs:1998-1999 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new key stays (doc comment database.rs:1924-1928). -/
theorem store_new_key_closure_params_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (g : database.KeyIdGuard) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hsup : ∀ sb smd, bi.superseded_blob = some (sb, smd) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB (some sb)
        (some smd) = ok (.Ok ()))
    (hkey : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
      (some bi.blob) (some bi.metadata) = ok (.Ok ()))
    (hcert : ∀ c, ci.cert = some c →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT
        (some (alloc.vec.Vec.deref c)) none = ok (.Ok ()))
    (hchain : ∀ c, ci.cert_chain = some c →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
        (some (alloc.vec.Vec.deref c)) none = ok (.Ok ()))
    (hparams : database.KeystoreDB.insert_keyparameter_internal tx g params = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyWalkedStrCtxSpec walks root Unit)
    (hwe : walks e) :
    newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃ (result :
        core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = root e ⦄ := by
  sorry


/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{impl core::ops::function::Fn<(&'_10 rusqlite::transaction::Transaction<'_11>,), core::result::Result<(bool, keystore2::database::KeyIdGuard), anyhow::Error>> for keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{closure}<'_0, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9>}::call`**

boundary(KeystoreDB::create_key_entry_internal, set_blob_internal, insert_keyparameter_internal,
KeyMetaData::store_in_db): the statement pins the arguments and the outcome of each helper call up
to the failing one.
conditional: if the key entry is created with the guard `g`, the blobs and the parameters are
stored, and storing the metadata `md` returns an error `e`, the transaction closure of
`store_new_key` returns an error with the root cause of `e`, and no later step runs. Hypotheses: the
outcomes of the calls up to that one; the `context` assumptions for `anyhow::Error`.
The closure returns its error after the key entry was created, so the guard `g` is dropped on
this path; its drop locks the mutex of the key id lock and panics when that lock is poisoned
(database.rs:629-636), which the translation does not represent (idealisation I1): the premise
`dropsGuard g` says that the drop returns, and the run in which it panics is not stated.
Walked errors: the error `e` of the failing call has a cause chain that can be walked
(`walks e`, the domain of `AnyWalkedStrCtxSpec`); the `context` calls before it keep an
`Ok` (`AnyStrCtxPreservesOkSpec`).
message text not specified (idealisation I6)
Intent: the code database.rs:2000 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new key stays (doc comment database.rs:1924-1928). -/
theorem store_new_key_closure_metadata_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (g : database.KeyIdGuard) (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hsup : ∀ sb smd, bi.superseded_blob = some (sb, smd) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB (some sb)
        (some smd) = ok (.Ok ()))
    (hkey : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
      (some bi.blob) (some bi.metadata) = ok (.Ok ()))
    (hcert : ∀ c, ci.cert = some c →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT
        (some (alloc.vec.Vec.deref c)) none = ok (.Ok ()))
    (hchain : ∀ c, ci.cert_chain = some c →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
        (some (alloc.vec.Vec.deref c)) none = ok (.Ok ()))
    (hparams : database.KeystoreDB.insert_keyparameter_internal tx g params = ok (.Ok ()))
    (hmeta : database.KeyMetaData.store_in_db md g tx = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyWalkedStrCtxSpec walks root Unit)
    (hwe : walks e) :
    newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃ (result :
        core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = root e ⦄ := by
  sorry


/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{impl core::ops::function::Fn<(&'_10 rusqlite::transaction::Transaction<'_11>,), core::result::Result<(bool, keystore2::database::KeyIdGuard), anyhow::Error>> for keystore2::database::{keystore2::database::KeystoreDB}::store_new_key::{closure}<'_0, '_1, '_2, '_3, '_4, '_5, '_6, '_7, '_8, '_9>}::call`**

boundary(KeystoreDB::create_key_entry_internal, set_blob_internal, insert_keyparameter_internal,
KeyMetaData::store_in_db, rebind_alias): the statement pins the arguments and the outcome of each
helper call up to the failing one.
conditional: if the key entry is created with the guard `g`, every write is done, and binding the
alias (the bytes `sa` of `a`) to the new key returns an error `e`, the transaction closure of
`store_new_key` returns an error with the root cause of `e`, and no later step runs. Hypotheses: the
outcomes of the calls up to that one; the `context` assumptions for `anyhow::Error`.
The closure returns its error after the key entry was created, so the guard `g` is dropped on
this path; its drop locks the mutex of the key id lock and panics when that lock is poisoned
(database.rs:629-636), which the translation does not represent (idealisation I1): the premise
`dropsGuard g` says that the drop returns, and the run in which it panics is not stated.
Walked errors: the error `e` of the failing call has a cause chain that can be walked
(`walks e`, the domain of `AnyWalkedStrCtxSpec`); the `context` calls before it keep an
`Ok` (`AnyStrCtxPreservesOkSpec`).
message text not specified (idealisation I6)
Intent: the code database.rs:2001-2003 (`.context(..)?` returns at once), so that `with_transaction`
rolls the transaction back and nothing of the new key stays (doc comment database.rs:1924-1928). -/
theorem store_new_key_closure_rebind_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (d : android_system_keystore2.aidl.android.system.keystore2.Domain.Domain) (ns : Std.I64)
    (kt : database.KeyType) (u : database.Uuid) (bi : database.BlobInfo)
    (ci : database.CertificateInfo) (params : Slice key_parameter.KeyParameter)
    (md : database.KeyMetaData) (a : String) (g : database.KeyIdGuard) (sa : Str)
    (e : anyhow.Error)
    (hcreate : database.KeystoreDB.create_key_entry_internal tx d ns kt u = ok (.Ok g))
    (dropsGuard : database.KeyIdGuard → Prop) (hdropg : dropsGuard g)
    (hsup : ∀ sb smd, bi.superseded_blob = some (sb, smd) →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB (some sb)
        (some smd) = ok (.Ok ()))
    (hkey : database.KeystoreDB.set_blob_internal tx g database.SubComponentType.KEY_BLOB
      (some bi.blob) (some bi.metadata) = ok (.Ok ()))
    (hcert : ∀ c, ci.cert = some c →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT
        (some (alloc.vec.Vec.deref c)) none = ok (.Ok ()))
    (hchain : ∀ c, ci.cert_chain = some c →
      database.KeystoreDB.set_blob_internal tx g database.SubComponentType.CERT_CHAIN
        (some (alloc.vec.Vec.deref c)) none = ok (.Ok ()))
    (hparams : database.KeystoreDB.insert_keyparameter_internal tx g params = ok (.Ok ()))
    (hmeta : database.KeyMetaData.store_in_db md g tx = ok (.Ok ()))
    (hsd : ExternalsMore.StringDerefSpec) (hsa : sa.val = ExternalsMore.utf8Bytes a)
    (hrebind : database.KeystoreDB.rebind_alias tx g sa d ns kt = ok (.Err e))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyIdGuard)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec Unit)
    (h3 : ExternalsMore.AnyWalkedStrCtxSpec walks root Bool)
    (hwe : walks e) :
    newKeyFn.call (d, ns, kt, u, bi, ci, params, md, a) tx ⦃ (result :
        core.result.Result (Bool × database.KeyIdGuard) anyhow.Error) =>
      ∃ e', result = .Err e' ∧ root e' = root e ⦄ := by
  sorry

/-- dropped effect: key-id lock release (the drop of the `KeyIdGuard` that the closure took, when a
later step or the commit fails, database.rs:629-636) and the rollback of the transaction when it is
dropped; the model does not represent these drops (idealisations I1, I2).
conditional: an accepted descriptor (alias `a`, domain `APP` or `SELINUX`, no blob). When the first
attempt of `with_transaction` returns and is final with the result `r0` (`TxFirstAttempt`) and the
method returns `r1`, `r1` is `r0` with context messages added to an error (`ContextOutcome`). The
database returned keeps the `gc` and `perboot` of `self` (`DbFrame`); its connection is SQLite state
that the model does not represent. The transaction is run in the immediate mode `TX_store_new_key`
on the tuple of the domain, the namespace, the key type, the uuid, the blob and certificate
information, the parameters, the metadata and the alias. Hypotheses: `watch` returns, and so does
the drop of its watch point when the method returns (`WatchDropReturns drops w`); the contract for
`with_transaction`, and the connection of `self` is one of keystore2 (`KeystoreConn stock`); the
first attempt with that closure and the observations `begin`, `commit` (after the closure) and
`drops` (the drop of the watch point returns); the method returns `r1` (the contract for
`with_transaction` is stated on its returning path: a run in which the drop of a guard panics on a
poisoned key id mutex, database.rs:629-636, does not return); `format` and `from_str_nonconst` do
not panic. If this call to `with_transaction` returns an error, its cause chain is stable and
terminates, and the outer String context preserves its root. With the statements about the
closure, `r0`
is `Ok g` for the guard `g` of the new key exactly when every step ran and the transaction was
committed.
Intent: doc comment database.rs:1924-1928, the struct database.rs:823-827 (no method assigns `gc`
or `perboot`) and the test `test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508),
which loads the stored key back. -/
theorem store_new_key_transaction (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blob_info : database.BlobInfo) (cert_info : database.CertificateInfo)
    (metadata : database.KeyMetaData) (km_uuid : database.Uuid) (a : String)
    (w : Option watchdog_rs.WatchPoint)
    (r0 : core.result.Result database.KeyIdGuard anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (halias : key.alias = some a) (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hblob : key.blob = none)
    (hfirst : TxFirstAttempt walks code begin commit drops newKeyFn
      (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a)
      self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) r0)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root database.KeyIdGuard)
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction newKeyFn self
        (.Immediate (toStr "TX_store_new_key"))
        (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a) =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result database.KeyIdGuard anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.store_new_key self key key_type params blob_info cert_info metadata
      km_uuid = ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1 := by
  sorry

/-- dropped effect: key-id lock release (a `KeyIdGuard` that the closure took is dropped while the
panic unwinds, database.rs:629-636) and the rollback of the transaction when it is dropped; the
model does not represent these drops (idealisations I1, I2).
conditional: an accepted descriptor (alias `a`, domain `APP` or `SELINUX`, no blob). When the
transaction `TX_store_new_key` starts with `tx`, the watch point of `with_transaction` and its drop
return, and the transaction closure fails with `err` on `tx` (a panic, for example of `rand::random`
in `insert_with_retry`, database.rs:2995-3000, when the thread's random number generator cannot be
seeded from the OS, through `create_key_entry_internal`), the call fails with `err`: the panic is
passed on. Hypotheses: `watch` returns, and the drop of its watch point, which runs while the panic
unwinds, returns (`WatchDropReturns drops w`); the contract for `with_transaction`, and the
connection of `self` is one of keystore2 (`KeystoreConn stock`); the start of the transaction
(`begin`), its watch point (`TxWatchReturns`), the drop of the transaction while the panic unwinds
(`dropsTx tx`: it rolls back, and a run in which it blocks forever does not fail) and the failure of
the closure.
Intent: the code database.rs:1952-2006 (neither `with_transaction` nor `store_new_key` catches a
panic of the closure). -/
theorem store_new_key_transaction_fails (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key : KeyDesc)
    (key_type : database.KeyType) (params : Slice key_parameter.KeyParameter)
    (blob_info : database.BlobInfo) (cert_info : database.CertificateInfo)
    (metadata : database.KeyMetaData) (km_uuid : database.Uuid) (a : String)
    (w : Option watchdog_rs.WatchPoint) (tx : rusqlite.transaction.Transaction) (err : Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::store_new_key") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (halias : key.alias = some a) (hdom : key.domain = 0#i32 ∨ key.domain = 2#i32)
    (hblob : key.blob = none)
    (hbegin : begin self (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")) =
      .Ok tx)
    (htw : TxWatchReturns drops
      (database.TransactionBehavior.Immediate (toStr "TX_store_new_key")))
    (hdtx : dropsTx tx)
    (hfail : newKeyFn.call
      (key.domain, key.nspace, key_type, km_uuid, blob_info, cert_info, params, metadata, a) tx =
        fail err) :
    database.KeystoreDB.store_new_key self key key_type params blob_info cert_info metadata
      km_uuid = fail err := by
  sorry

end Keystore2Verify.DatabaseKeystoreDb
