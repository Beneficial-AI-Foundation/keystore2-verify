import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Specs.Defs.Permission

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

/-! The four reads of this method come in this order: the metadata, the blobs, the parameters and
the uuid. In the Rust source an error returns at once, and no later read is called. Each theorem
takes the outcomes of the reads before it as hypotheses, and the `context` assumption at each of the
four calls. The reads are inline hypotheses: three of them are not translated, and the fourth,
`get_key_km_uuid`, reads the database. -/

/-- boundary(KeyMetaData::load_from_db, load_key_parameters, BlobMetaData::load_from_db): the
statement pins the outcomes of the metadata read, the parameter read
(`KeystoreDB::load_key_parameters`) and, through `BlobComponentsOf`, the read of the blob metadata;
the rows they read are SQLite state that the model does not represent.
conditional: if the four reads return `Ok`, the result is `Ok` of the key entry with the id
`key_id`, the blob information, the certificate and the certificate chain of the blob read, the
uuid, the parameters and the metadata; the entry is a pure certificate exactly when the blob read
says that there is no key blob. By the contract for `load_blob_components`, the blob read is what
`BlobComponentsOf` says for the rows `rows tx key_id` of the key and the load bits `km` and `pub`:
the newest row of each subcomponent type, the key blob only when `km` is set, the certificate and
the chain only when `pub` is set, and the flag of a KeyMint blob row whether it was loaded or not (a
row whose blob is not loaded can hold `NULL`). Hypotheses: the contract for `load_blob_components`
with the observations `rows`, `scanOk`, `decodes`, `typeFails` and `intact`, the database file is
intact (`intact`: its indexes agree with its tables), and every blob row of the key decodes
(`decodes`: its id is an integer and its subcomponent type an integer in the range of `u32`; a row
of a table that keystore2 did not create can fail this, and a blob read can then return `Ok` from a
row that `rows` does not list); `tx` is a transaction on a connection of keystore2
(`OnKeystoreConn stock`: the connection of a `KeystoreDB` that `KeystoreDB::new` returned, with no
callback registered on it or in the process other than keystore2's error log) of the class
`sqlOwn` (on it SQLite evaluates the blob query with its own `MAX`, comparison and grouping, through
the file's current schema, and nothing registered replaces them); `load_km` and `load_public` of the
load bits; the reads return `m`, `(has, kbi, cert, chain)`, `ps` and `u`; the `context` assumption
at each call.
Intent: the code database.rs:2771-2797 (`pure_cert: !has_km_blob`), the query and loop of
`load_blob_components` (database.rs:2221-2267), and the tests
`test_insert_and_load_certificate_entry_domain_app` (database/tests.rs:565-598: a `PUBLIC` load of a
certificate entry is a pure certificate with no certificate and the chain) and
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508). -/
theorem load_key_components_ok (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (has : Bool)
    (kbi : Option ((alloc.vec.Vec Std.U8) × database.BlobMetaData))
    (cert chain : Option (alloc.vec.Vec Std.U8))
    (ps : alloc.vec.Vec key_parameter.KeyParameter) (u : database.Uuid)
    (stock : rusqlite.Connection → Prop) (sqlOwn : rusqlite.transaction.Transaction → Prop)
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow)
    (scanOk decodes : rusqlite.transaction.Transaction → Std.I64 → Prop)
    (typeFails : BlobTypeReads decodes)
    (km pub : Bool)
    (intact : rusqlite.transaction.Transaction → Prop)
    (hlbc : LoadBlobComponentsContract stock sqlOwn rows scanOk decodes typeFails intact root)
    (htx : OnKeystoreConn stock tx) (hown : sqlOwn tx) (hint : intact tx)
    (hdec : decodes tx key_id)
    (hkm : database.KeyEntryLoadBits.load_km load_bits = ok km)
    (hpub : database.KeyEntryLoadBits.load_public load_bits = ok pub)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx =
      ok (.Ok (has, kbi, cert, chain)))
    (hp : database.KeystoreDB.load_key_parameters key_id tx = ok (.Ok ps))
    (hu : database.KeystoreDB.get_key_km_uuid tx key_id = ok (.Ok u))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec BlobComponents)
    (h3 : ExternalsMore.AnyStrCtxPreservesOkSpec (alloc.vec.Vec key_parameter.KeyParameter))
    (h4 : ExternalsMore.AnyStrCtxPreservesOkSpec database.Uuid) :
    database.KeystoreDB.load_key_components tx load_bits key_id =
      ok (.Ok { id := key_id, key_blob_info := kbi, cert := cert, cert_chain := chain,
                km_uuid := u, parameters := ps, metadata := m, pure_cert := (¬ has) }) ∧
    BlobComponentsOf (rows tx key_id) tx km pub (has, kbi, cert, chain) := by
  sorry

/-- boundary(KeyMetaData::load_from_db, load_key_parameters, BlobMetaData::load_from_db): the
statement pins the outcomes of the metadata read, the parameter read, the uuid read and the read of
the blob metadata; the rows they read are SQLite state that the model does not represent.
conditional: if the metadata read returns `Ok m`, the blob read returns, SQLite gives the rows of
the blob query without an error (`scanOk`), every blob row of the key decodes (`decodes`), no type
cell fails (`typeFails`), every row has a known subcomponent type, the blobs that the load bits
select are present (`LoadedBlobsPresent`), the metadata of the newest key blob row loads when `km`
is set, and the parameter and uuid reads return `Ok ps` and `Ok u`, then the blob read succeeds and
the result is `Ok` of the key entry with the id `key_id`, the uuid, the parameters and the metadata,
whose blob information, certificate, chain and pure-certificate flag are those of the blob read, as
`BlobComponentsOf` says. For a certificate entry that `store_new_certificate` stored (one
`CERT_CHAIN` row) loaded with the bits `PUBLIC`, the entry is a pure certificate with the chain and
no certificate. Hypotheses: the contract for `load_blob_components` with the observations `rows`,
`scanOk`, `decodes`, `typeFails` and `intact`; `tx` is a transaction on a connection of keystore2
(`OnKeystoreConn stock`) of the class `sqlOwn` whose database file is intact; `load_km` and
`load_public` of the load bits; the reads return as said; the `context` assumption at each call.
Intent: the code database.rs:2234-2269 and 2771-2797, and the test
`test_insert_and_load_certificate_entry_domain_app` (database/tests.rs:582-598: a `PUBLIC` load of a
valid certificate chain succeeds, with `pure_cert` set, no certificate and the chain). -/
theorem load_key_components_scan_ok (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (r : core.result.Result BlobComponents anyhow.Error)
    (ps : alloc.vec.Vec key_parameter.KeyParameter) (u : database.Uuid)
    (stock : rusqlite.Connection → Prop) (sqlOwn : rusqlite.transaction.Transaction → Prop)
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow)
    (scanOk decodes : rusqlite.transaction.Transaction → Std.I64 → Prop)
    (typeFails : BlobTypeReads decodes)
    (km pub : Bool)
    (intact : rusqlite.transaction.Transaction → Prop)
    (hlbc : LoadBlobComponentsContract stock sqlOwn rows scanOk decodes typeFails intact root)
    (htx : OnKeystoreConn stock tx) (hown : sqlOwn tx) (hint : intact tx)
    (hkm : database.KeyEntryLoadBits.load_km load_bits = ok km)
    (hpub : database.KeyEntryLoadBits.load_public load_bits = ok pub)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = ok r)
    (hscan : scanOk tx key_id) (hdec : decodes tx key_id) (htf : ¬ typeFails tx key_id)
    (hknown : ∀ row ∈ rows tx key_id, KnownSubcomponent row.2.1)
    (hpresent : LoadedBlobsPresent (rows tx key_id) km pub)
    (hmd : km = true → ∀ id b, NewestOf (rows tx key_id) database.SubComponentType.KEY_BLOB
        (id, database.SubComponentType.KEY_BLOB, some b) →
      ∃ md, database.BlobMetaData.load_from_db id tx = ok (.Ok md))
    (hp : database.KeystoreDB.load_key_parameters key_id tx = ok (.Ok ps))
    (hu : database.KeystoreDB.get_key_km_uuid tx key_id = ok (.Ok u))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec BlobComponents)
    (h3 : ExternalsMore.AnyStrCtxPreservesOkSpec (alloc.vec.Vec key_parameter.KeyParameter))
    (h4 : ExternalsMore.AnyStrCtxPreservesOkSpec database.Uuid) :
    ∃ has kbi cert chain, r = .Ok (has, kbi, cert, chain) ∧
      database.KeystoreDB.load_key_components tx load_bits key_id =
        ok (.Ok { id := key_id, key_blob_info := kbi, cert := cert, cert_chain := chain,
                  km_uuid := u, parameters := ps, metadata := m, pure_cert := (¬ has) }) ∧
      BlobComponentsOf (rows tx key_id) tx km pub (has, kbi, cert, chain) := by
  sorry

/-- boundary(KeyMetaData::load_from_db): the statement pins the outcome of the metadata read; the
rows it reads (`persistent.keymetadata`) are SQLite state that the model does not represent.
conditional: if the metadata read returns an error `x`, the result is an `Err e` with the
same root cause as `x`. In the Rust source no other read is called. Hypotheses: the metadata
read returns `Err x`; the `context` assumption at the first call.
Walked errors: the error `x` of the failing call has a cause chain that can be walked
(`walks x`, the domain of `AnyWalkedStrCtxLaw`).
message text not specified (idealisation I6)
Intent: the code database.rs:2776 (`KeyMetaData::load_from_db(key_id, tx).context(..)?`: an error
of the metadata read is returned with a context). -/
theorem load_key_components_metadata_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (x : anyhow.Error)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Err x))
    (h1 : ExternalsMore.AnyWalkedStrCtxLaw walks root database.KeyMetaData)
    (hwx : walks x) :
    ∃ e, database.KeystoreDB.load_key_components tx load_bits key_id = ok (.Err e) ∧
      root e = root x := by
  sorry

/-- boundary(KeyMetaData::load_from_db): the statement pins the outcome of the metadata read; the
rows it reads are SQLite state that the model does not represent.
conditional: if the metadata read fails with `err`, the result fails with `err`: the panic is
passed on, and no other read is called. The metadata read builds a `HashMap` with a `RandomState`
(database.rs:173), which reads its seed from the OS on its first use in a thread and panics when
that read fails; the seeding is not idealised (I5). Hypotheses: the metadata read fails with `err`.
Intent: the code database.rs:2776 (`KeyMetaData::load_from_db` is the first call, and
`load_key_components` does not catch a panic). -/
theorem load_key_components_metadata_fails (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64) (err : Error)
    (hm : database.KeyMetaData.load_from_db key_id tx = fail err) :
    database.KeystoreDB.load_key_components tx load_bits key_id = fail err := by
  sorry

/-- boundary(KeystoreDB::load_blob_components): the row decoder reports the SQL cause on this
transaction. After metadata loads, the translated component reader adds context and returns
that cause and its root class.
Intent: database.rs:2233-2238, 2778-2779. -/
theorem blob_components_type_decode_error (root : anyhow.Error → ErrRoot)
    (stock : rusqlite.Connection → Prop) (sqlOwn : rusqlite.transaction.Transaction → Prop)
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow)
    (scanOk decodes : rusqlite.transaction.Transaction → Std.I64 → Prop)
    (typeReads : BlobTypeReads decodes) (intact : rusqlite.transaction.Transaction → Prop)
    (h : LoadBlobComponentsContract stock sqlOwn rows scanOk decodes typeReads intact root)
    (key : Std.I64) (lb : database.KeyEntryLoadBits) (tx : rusqlite.transaction.Transaction)
    (row : rusqlite.row.Row) (sql : rusqlite.error.Error)
    (r : core.result.Result BlobComponents anyhow.Error)
    (hc : OnKeystoreConn stock tx) (ho : sqlOwn tx) (hi : intact tx)
    (hr : typeReads.reached tx key lb = some (row, sql))
    (md : database.KeyMetaData) (hm : database.KeyMetaData.load_from_db key tx = ok (.Ok md))
    (walks : anyhow.Error → Prop) (hmeta : ExternalsMore.AnyWalkedStrCtxLaw walks root database.KeyMetaData)
    (hctx : BlobErrorContextSpec walks root typeReads.cause)
    (hwalk : ∀ x, r = .Err x → walks x)
    (hret : database.KeystoreDB.load_blob_components key lb tx = ok r) :
    ∃ e, database.KeystoreDB.load_key_components tx lb key = ok (.Err e) ∧
      typeReads.cause e = some sql ∧ root e = .other := by
  sorry

/-- boundary(KeystoreDB::load_blob_components): the statement pins the outcome of the blob read
(any error; its contract, `LoadBlobComponentsContract`, says which rows give one); the rows it reads
are SQLite state that the model does not represent.
conditional: if the metadata read returns `Ok m` and the blob read returns an error `x`, the
result is an `Err e` with the same root cause as `x`. In the Rust source the parameters and the uuid
are not read. Hypotheses: the two reads return as said; the `context` assumptions at the first two
calls.
Walked errors: the error `x` of the failing call has a cause chain that can be walked
(`walks x`, the domain of `AnyWalkedStrCtxLaw`); the `context` calls before it keep an
`Ok` (`AnyStrCtxPreservesOkSpec`).
message text not specified (idealisation I6)
Intent: the code database.rs:2778-2779 (`Self::load_blob_components(..).context(..)?`). -/
theorem load_key_components_blob_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (x : anyhow.Error)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = ok (.Err x))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root BlobComponents)
    (hwx : walks x) :
    ∃ e, database.KeystoreDB.load_key_components tx load_bits key_id = ok (.Err e) ∧
      root e = root x := by
  sorry

/-- boundary(KeystoreDB::load_blob_components): the statement pins the failure of the blob read;
the rows it reads are SQLite state that the model does not represent.
conditional: if the metadata read returns `Ok m` and the blob read fails with `err` (a panic: for
example the seeding of the `RandomState` of the map that `BlobMetaData::load_from_db` builds,
database.rs:249, called at 2262-2264, which reads the OS on its first use in a thread and panics
when that read fails; the seeding is not idealised, I5), the result fails with `err`: the panic is
passed on, and the parameters and the uuid are not read. Hypotheses: the two reads return as said;
the `context` assumption at the first call (it keeps an `Ok`).
Intent: the code database.rs:2778-2779 (`load_key_components` does not catch a panic of
`load_blob_components`). -/
theorem load_key_components_blob_fails
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (err : Error)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = fail err)
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData) :
    database.KeystoreDB.load_key_components tx load_bits key_id = fail err := by
  sorry

/-- boundary(KeyMetaData::load_from_db, KeystoreDB::load_blob_components): the transaction's read of
`persistent.keymetadata` succeeds and its blob read returns. The blob contract relates the
error to the observed subcomponent types in `persistent.blobentry`.
conditional: if the metadata read returns `Ok m`, the blob read returns, and a blob row of the
key has a subcomponent type other than `KEY_BLOB`, `CERT` and `CERT_CHAIN`, the result is an error
and no key entry is returned. When SQLite gives the rows of the blob query without an error
(`scanOk`), every blob row of the key decodes (`decodes`: its id is an integer and its subcomponent
type reads as a `u32`) and the blobs that the load bits select are present (`LoadedBlobsPresent`),
its root cause is the keystore2 error `SYSTEM_ERROR`; a row that does not decode makes the call fail
on its own read, and SQLite does not fix the order of the rows, so then only the error is stated.
Hypotheses: the contract for `load_blob_components` with the observations `rows`, `scanOk`,
`decodes`, `typeFails` and `intact`; `tx` is a transaction on a connection of keystore2
(`OnKeystoreConn stock`) of the class `sqlOwn` whose database file is intact (`intact`: on a file
whose index lacks the entry of a row, the query does not see that row); `load_km` and `load_public`
of the load bits; the metadata read returns `Ok m` and the blob read returns; the `context`
assumptions at the first two calls.
Walked errors: every error in `r` has a cause chain that can be walked (`hwalk`, the domain
of `AnyWalkedStrCtxLaw`); the `context` call on the metadata keeps an `Ok`.
message text not specified (idealisation I6)
Intent: the code database.rs:2253-2256 (`_ => Err(KsError::sys()).context("Unknown subcomponent
type.")?`): a blob row of a type that keystore2 does not define is a system error, not a key. -/
theorem load_key_components_unknown_subcomponent (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (r : core.result.Result BlobComponents anyhow.Error)
    (stock : rusqlite.Connection → Prop) (sqlOwn : rusqlite.transaction.Transaction → Prop)
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow)
    (scanOk decodes : rusqlite.transaction.Transaction → Std.I64 → Prop)
    (typeFails : BlobTypeReads decodes)
    (km pub : Bool)
    (intact : rusqlite.transaction.Transaction → Prop)
    (hlbc : LoadBlobComponentsContract stock sqlOwn rows scanOk decodes typeFails intact root)
    (htx : OnKeystoreConn stock tx) (hown : sqlOwn tx) (hint : intact tx)
    (hkm : database.KeyEntryLoadBits.load_km load_bits = ok km)
    (hpub : database.KeyEntryLoadBits.load_public load_bits = ok pub)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = ok r)
    (hunk : ∃ row ∈ rows tx key_id, ¬ KnownSubcomponent row.2.1)
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root BlobComponents)
    (hwalk : ∀ x, r = .Err x → walks x) :
    ∃ e, database.KeystoreDB.load_key_components tx load_bits key_id = ok (.Err e) ∧
      (scanOk tx key_id → decodes tx key_id → LoadedBlobsPresent (rows tx key_id) km pub →
        root e = ErrRoot.ks Keystore2Verify.Permission.sysError) := by
  sorry

/-- boundary(KeyMetaData::load_from_db, KeystoreDB::load_blob_components): the transaction's read of
`persistent.keymetadata` succeeds and its blob read returns. The error depends on the data
in the newest selected row of `persistent.blobentry`.
conditional: if the metadata read returns `Ok m`, the blob read returns, the blob rows of the
key have distinct ids and known subcomponent types, and the newest row of a type whose blob the load
bits select holds no blob (`NULL`, or a value of another SQL type), the result is an error and no
key entry is returned. When SQLite gives the rows of the blob query without an error (`scanOk`), its
root cause is the `rusqlite` error of reading that cell as a blob, of class `other`. Hypotheses as
in `load_key_components_unknown_subcomponent`, except the premises on the rows, and every blob row
of the key decodes (`decodes`): a row that does not decode can be the newest of its type and hold a
blob that `rows` does not list. The ids are distinct in keystore2's schema (`id` is the
`INTEGER PRIMARY KEY`, database.rs:1080-1086); with two newest rows of the same id, SQLite can take
the one that holds a blob, and the call does not fail.
Walked errors: every error in `r` has a cause chain that can be walked (`hwalk`, the domain
of `AnyWalkedStrCtxLaw`); the `context` call on the metadata keeps an `Ok`.
message text not specified (idealisation I6)
Intent: the code database.rs:2239-2251 (`row.get(2).context(..)?` for the selected blobs): a key
entry is returned only with the blobs that the load bits ask for (doc comment
database.rs:2339-2343). -/
theorem load_key_components_blob_missing (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (r : core.result.Result BlobComponents anyhow.Error)
    (stock : rusqlite.Connection → Prop) (sqlOwn : rusqlite.transaction.Transaction → Prop)
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow)
    (scanOk decodes : rusqlite.transaction.Transaction → Std.I64 → Prop)
    (typeFails : BlobTypeReads decodes)
    (km pub : Bool)
    (intact : rusqlite.transaction.Transaction → Prop)
    (hlbc : LoadBlobComponentsContract stock sqlOwn rows scanOk decodes typeFails intact root)
    (htx : OnKeystoreConn stock tx) (hown : sqlOwn tx) (hint : intact tx)
    (hdec : decodes tx key_id)
    (hkm : database.KeyEntryLoadBits.load_km load_bits = ok km)
    (hpub : database.KeyEntryLoadBits.load_public load_bits = ok pub)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = ok r)
    (hids : ((rows tx key_id).map Prod.fst).Nodup)
    (hknown : ∀ row ∈ rows tx key_id, KnownSubcomponent row.2.1)
    (hmiss : ¬ LoadedBlobsPresent (rows tx key_id) km pub)
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root BlobComponents)
    (hwalk : ∀ x, r = .Err x → walks x) :
    ∃ e, database.KeystoreDB.load_key_components tx load_bits key_id = ok (.Err e) ∧
      (scanOk tx key_id → root e = ErrRoot.other) := by
  sorry

/-- boundary(BlobMetaData::load_from_db): the statement pins the outcome of the read of the blob
metadata of `id`; the rows it reads (`persistent.blobmetadata`) are SQLite state that the model does
not represent.
conditional: if the metadata read returns `Ok m`, the blob read returns, every blob row of the
key decodes and has a known subcomponent type, the blobs that the load bits select are present,
`load_km` is set, and reading the blob metadata of the newest key blob row `id` returns an error
`x`, the result is an error and no key entry is returned. When SQLite gives the rows of the blob
query without an error (`scanOk`), its root cause is that of `x`. Hypotheses as in
`load_key_components_unknown_subcomponent`, except the premises on the rows and the outcome of
`BlobMetaData::load_from_db` on `id`, and every blob row of the key decodes (`decodes`): a row that
does not decode can be the newest key blob row (`MAX(id)` of its group) and is not in `rows`.
Walked errors: every error in `r` has a cause chain that can be walked (`hwalk`, the domain
of `AnyWalkedStrCtxLaw`); the `context` call on the metadata keeps an `Ok`.
message text not specified (idealisation I6)
Intent: the code database.rs:2262-2268 (`BlobMetaData::load_from_db(blob_id, tx).context(..)?`):
the key blob is returned only with its metadata. -/
theorem load_key_components_blob_metadata_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (r : core.result.Result BlobComponents anyhow.Error)
    (stock : rusqlite.Connection → Prop) (sqlOwn : rusqlite.transaction.Transaction → Prop)
    (rows : rusqlite.transaction.Transaction → Std.I64 → List BlobEntryRow)
    (scanOk decodes : rusqlite.transaction.Transaction → Std.I64 → Prop)
    (typeFails : BlobTypeReads decodes) (pub : Bool)
    (id : Std.I64) (b : alloc.vec.Vec Std.U8) (x : anyhow.Error)
    (intact : rusqlite.transaction.Transaction → Prop)
    (hlbc : LoadBlobComponentsContract stock sqlOwn rows scanOk decodes typeFails intact root)
    (htx : OnKeystoreConn stock tx) (hown : sqlOwn tx) (hint : intact tx)
    (hdec : decodes tx key_id)
    (hkm : database.KeyEntryLoadBits.load_km load_bits = ok true)
    (hpub : database.KeyEntryLoadBits.load_public load_bits = ok pub)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = ok r)
    (hknown : ∀ row ∈ rows tx key_id, KnownSubcomponent row.2.1)
    (hpresent : LoadedBlobsPresent (rows tx key_id) true pub)
    (hnewest : NewestOf (rows tx key_id) database.SubComponentType.KEY_BLOB
      (id, database.SubComponentType.KEY_BLOB, some b))
    (hmd : database.BlobMetaData.load_from_db id tx = ok (.Err x))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyWalkedStrCtxLaw walks root BlobComponents)
    (hwalk : ∀ x, r = .Err x → walks x) :
    ∃ e, database.KeystoreDB.load_key_components tx load_bits key_id = ok (.Err e) ∧
      (scanOk tx key_id → root e = root x) := by
  sorry

/-- boundary(KeystoreDB::load_key_parameters): the statement pins the outcome of the parameter
read; the rows it reads (`persistent.keyparameter`) are SQLite state that the model does not
represent, and which error a row gives (`VALUE_CORRUPTED` for a value that does not read,
key_parameter.rs:490-506) is not stated: its root cause is passed on.
conditional: if the metadata and blob reads return `Ok` and the parameter read returns an error
`x`, the result is an `Err e` with the same root cause as `x`. In the Rust source the uuid is
not read. Hypotheses: the three reads return as said; the `context` assumptions at the first three
calls.
Walked errors: the error `x` of the failing call has a cause chain that can be walked
(`walks x`, the domain of `AnyWalkedStrCtxLaw`); the `context` calls before it keep an
`Ok` (`AnyStrCtxPreservesOkSpec`).
message text not specified (idealisation I6)
Intent: the code database.rs:2781-2782 (`Self::load_key_parameters(key_id, tx).context(..)?`). -/
theorem load_key_components_parameters_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (blobs : BlobComponents) (x : anyhow.Error)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = ok (.Ok blobs))
    (hp : database.KeystoreDB.load_key_parameters key_id tx = ok (.Err x))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec BlobComponents)
    (h3 : ExternalsMore.AnyWalkedStrCtxLaw walks root (alloc.vec.Vec key_parameter.KeyParameter))
    (hwx : walks x) :
    ∃ e, database.KeystoreDB.load_key_components tx load_bits key_id = ok (.Err e) ∧
      root e = root x := by
  sorry

/-- boundary(KeystoreDB::load_key_parameters): the statement pins the failure of the parameter
read; the rows it reads are SQLite state that the model does not represent.
conditional: if the metadata and blob reads return `Ok` and the parameter read fails with `err` (a
panic in the read), the result fails with `err`: the panic is passed on, and the uuid is not read.
Hypotheses: the three reads return as said; the `context` assumptions at the first two calls (they
keep an `Ok`).
Intent: the code database.rs:2781-2782 (`load_key_components` does not catch a panic of
`load_key_parameters`). -/
theorem load_key_components_parameters_fails
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (blobs : BlobComponents) (err : Error)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = ok (.Ok blobs))
    (hp : database.KeystoreDB.load_key_parameters key_id tx = fail err)
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec BlobComponents) :
    database.KeystoreDB.load_key_components tx load_bits key_id = fail err := by
  sorry

/-- conditional: if the first three reads return `Ok` and the uuid read returns an error `x`, the
result is an `Err e` with the same root cause as `x`. Hypotheses: the four reads return as said;
the `context` assumption at each call.
Walked errors: the error `x` of the failing call has a cause chain that can be walked
(`walks x`, the domain of `AnyWalkedStrCtxLaw`); the `context` calls before it keep an
`Ok` (`AnyStrCtxPreservesOkSpec`).
message text not specified (idealisation I6)
Intent: the code database.rs:2784-2785 (`Self::get_key_km_uuid(tx, key_id).context(..)?`: an error
of the uuid read is returned with a context). -/
theorem load_key_components_uuid_error (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop)
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (blobs : BlobComponents)
    (ps : alloc.vec.Vec key_parameter.KeyParameter) (x : anyhow.Error)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = ok (.Ok blobs))
    (hp : database.KeystoreDB.load_key_parameters key_id tx = ok (.Ok ps))
    (hu : database.KeystoreDB.get_key_km_uuid tx key_id = ok (.Err x))
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec BlobComponents)
    (h3 : ExternalsMore.AnyStrCtxPreservesOkSpec (alloc.vec.Vec key_parameter.KeyParameter))
    (h4 : ExternalsMore.AnyWalkedStrCtxLaw walks root database.Uuid)
    (hwx : walks x) :
    ∃ e, database.KeystoreDB.load_key_components tx load_bits key_id = ok (.Err e) ∧
      root e = root x := by
  sorry

/-- conditional: if the first three reads return `Ok` and the uuid read fails with `err` (a panic
in the read), the result fails with `err`: the panic is passed on. Hypotheses: the four reads
return as said; the `context` assumptions at the first three calls (they keep an `Ok`).
Intent: the code database.rs:2784-2785 (`load_key_components` does not catch a panic of
`get_key_km_uuid`). -/
theorem load_key_components_uuid_fails
    (tx : rusqlite.transaction.Transaction)
    (load_bits : database.KeyEntryLoadBits) (key_id : Std.I64)
    (m : database.KeyMetaData) (blobs : BlobComponents)
    (ps : alloc.vec.Vec key_parameter.KeyParameter) (err : Error)
    (hm : database.KeyMetaData.load_from_db key_id tx = ok (.Ok m))
    (hb : database.KeystoreDB.load_blob_components key_id load_bits tx = ok (.Ok blobs))
    (hp : database.KeystoreDB.load_key_parameters key_id tx = ok (.Ok ps))
    (hu : database.KeystoreDB.get_key_km_uuid tx key_id = fail err)
    (h1 : ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : ExternalsMore.AnyStrCtxPreservesOkSpec BlobComponents)
    (h3 : ExternalsMore.AnyStrCtxPreservesOkSpec (alloc.vec.Vec key_parameter.KeyParameter)) :
    database.KeystoreDB.load_key_components tx load_bits key_id = fail err := by
  sorry
