import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Specs.Defs.Permission
import Keystore2Verify.Proofs.Lemmas.SpecStyle

/-!
# Spec theorem for `keystore2::database::KeystoreDB::load_key_components`

`load_key_components` builds a `KeyEntry` from four reads of the database: the key metadata, the
blobs, the key parameters and the uuid, in this order. An error in one read returns at once.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb Keystore2Verify.SpecStyle

/-- **Spec theorem for `keystore2::database::{keystore2::database::KeystoreDB}::load_key_components`**

boundary(KeyMetaData::load_from_db, load_key_parameters, BlobMetaData::load_from_db,
load_blob_components): the statement relates the result to the outcomes of the metadata read, the
blob read (`KeystoreDB::load_blob_components`, whose own read of the blob metadata is
`BlobMetaData::load_from_db`) and the parameter read (`KeystoreDB::load_key_parameters`); the rows
they read are SQLite state that the model does not represent. What the blob read returns for the
rows of the key is the contract `LoadBlobComponentsContract`, which a caller combines with this
statement (as `load_key_components_unknown_subcomponent` and `load_key_components_blob_missing`
do for two errors of the blob read).
conditional: the four reads run in order: the metadata, the blobs, the parameters and the uuid
(`get_key_km_uuid`). If all four return `Ok`, the result is `Ok` of the key entry with the id
`key_id`, the blob information, the certificate and the certificate chain of the blob read, the
uuid, the parameters and the metadata; the entry is a pure certificate exactly when the blob read
says that there is no key blob. If a read returns an error `x`, no later read is called and the
result is an error `e` that is `x` with a context added (`WithStrContext`, at the type of the read)
and has the root cause of `x`.
Hypotheses: each read that the path reaches returns (it does not panic, see
`load_key_components_metadata_fails` for the metadata read), and the `context` call after it keeps
its result (`StrCtxKeeps root`: an `Ok` stays the same, an `Err x` gets the root cause of `x`). A
read is only assumed on the path that reaches it: the blob read when the metadata read returns
`Ok`, the parameter read when the first two return `Ok`, and the uuid read when the first three
return `Ok`.
Walked errors: `StrCtxKeeps root` on an error follows from `AnyWalkedStrCtxSpec` or
`BlobErrorContextSpec` when the error has a cause chain that can be walked, and on an `Ok` from
`AnyStrCtxPreservesOkSpec`.
message text not specified (idealisation I6)
Intent: the code database.rs:2771-2797 (`?` after each `.context(..)`, and
`pure_cert: !has_km_blob`), the query and loop of `load_blob_components` (database.rs:2221-2269),
and the tests `test_insert_and_load_certificate_entry_domain_app` (database/tests.rs:565-598: a
`PUBLIC` load of a certificate entry is a pure certificate with the chain and no certificate) and
`test_insert_and_load_full_keyentry_domain_app` (database/tests.rs:508). -/
@[step]
theorem load_key_components_spec (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (load_bits : database.KeyEntryLoadBits)
    (key_id : Std.I64)
    (hm : database.KeyMetaData.load_from_db key_id tx ⦃ StrCtxKeeps root ⦄)
    (hb : ∀ m, database.KeyMetaData.load_from_db key_id tx = ok (.Ok m) →
      database.KeystoreDB.load_blob_components key_id load_bits tx ⦃ StrCtxKeeps root ⦄)
    (hp : ∀ b, KeyBlobsLoaded tx load_bits key_id b →
      database.KeystoreDB.load_key_parameters key_id tx ⦃ StrCtxKeeps root ⦄)
    (hu : ∀ ps, KeyParametersLoaded tx load_bits key_id ps →
      database.KeystoreDB.get_key_km_uuid tx key_id ⦃ StrCtxKeeps root ⦄) :
    load_key_components tx load_bits key_id ⦃ (result :
        core.result.Result database.KeyEntry anyhow.Error) =>
      match result with
      | .Ok ent => KeyComponentsLoaded tx load_bits key_id ent
      | .Err e =>
          (∃ x, database.KeyMetaData.load_from_db key_id tx = ok (.Err x) ∧
            WithStrContext database.KeyMetaData x e ∧ root e = root x) ∨
          (∃ m x, database.KeyMetaData.load_from_db key_id tx = ok (.Ok m) ∧
            database.KeystoreDB.load_blob_components key_id load_bits tx = ok (.Err x) ∧
            WithStrContext BlobComponents x e ∧ root e = root x) ∨
          (∃ b x, KeyBlobsLoaded tx load_bits key_id b ∧
            database.KeystoreDB.load_key_parameters key_id tx = ok (.Err x) ∧
            WithStrContext (alloc.vec.Vec key_parameter.KeyParameter) x e ∧ root e = root x) ∨
          (∃ ps x, KeyParametersLoaded tx load_bits key_id ps ∧
            database.KeystoreDB.get_key_km_uuid tx key_id = ok (.Err x) ∧
            WithStrContext database.Uuid x e ∧ root e = root x) ⦄ := by
  obtain ⟨r, hr, hc⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp hm
  let c := toStr "In load_key_components."
  let cp := toStr "In load_key_components: Trying to load key parameters."
  let cu := toStr "In load_key_components: Trying to get KM uuid."
  cases r with
  | Err x =>
    obtain ⟨e, he, hroot⟩ := hc c
    refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Err e) ?_ (Or.inl ⟨x, hr, ⟨c, he⟩, hroot⟩)
    simp [load_key_components, hr, he, c, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
  | Ok m =>
    have hmc := hc c
    obtain ⟨r, hbr, hbc⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp (hb m hr)
    cases r with
    | Err x =>
      obtain ⟨e, he, hroot⟩ := hbc c
      refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Err e) ?_
        (Or.inr (Or.inl ⟨m, x, hr, hbr, ⟨c, he⟩, hroot⟩))
      simp [load_key_components, hr, hmc, hbr, he, c, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
    | Ok b =>
      have hbl : KeyBlobsLoaded tx load_bits key_id b := ⟨m, hr, hbr⟩
      have hbo := hbc c
      obtain ⟨r, hpr, hpc⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp (hp b hbl)
      obtain ⟨has, kbi, cert, chain⟩ := b
      cases r with
      | Err x =>
        obtain ⟨e, he, hroot⟩ := hpc cp
        refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Err e) ?_
          (Or.inr (Or.inr (Or.inl ⟨_, x, hbl, hpr, ⟨cp, he⟩, hroot⟩)))
        simp [load_key_components, hr, hmc, hbr, hbo, hpr, he, c, cp, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
      | Ok ps =>
        have hpl : KeyParametersLoaded tx load_bits key_id ps := ⟨_, hbl, hpr⟩
        have hpo := hpc cp
        obtain ⟨r, hur, huc⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp (hu ps hpl)
        cases r with
        | Err x =>
          obtain ⟨e, he, hroot⟩ := huc cu
          refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Err e) ?_
            (Or.inr (Or.inr (Or.inr ⟨ps, x, hpl, hur, ⟨cu, he⟩, hroot⟩)))
          simp [load_key_components, hr, hmc, hbr, hbo, hpr, hpo, hur, he, c, cp, cu, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
        | Ok u =>
          have huo := huc cu
          let entry : database.KeyEntry :=
            { id := key_id, key_blob_info := kbi, cert := cert, cert_chain := chain
              km_uuid := u, parameters := ps, metadata := m, pure_cert := !has }
          refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Ok entry) ?_
            ⟨m, has, kbi, cert, chain, ps, u, hr, hbr, hpr, hur, rfl⟩
          simp [load_key_components, hr, hmc, hbr, hbo, hpr, hpo, hur, huo, c, cp, cu, entry, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- boundary(KeyMetaData::load_from_db, KeystoreDB::load_blob_components): the transaction's read of
`persistent.keymetadata` succeeds and its blob read returns. The blob contract relates the
error to the observed subcomponent types in `persistent.blobentry`.
conditional: if the metadata read returns `Ok m`, the blob read returns, and a blob row of the
key has a subcomponent type other than `KEY_BLOB`, `CERT` and `CERT_CHAIN`, `load_key_components`
returns an error and no key entry. When SQLite gives the rows of the blob query without an error
(`scanOk`), every blob row of the key decodes (`decodes`: its id is an integer and its subcomponent
type reads as a `u32`) and the blobs that the load bits select are present (`LoadedBlobsPresent`),
its root cause is the keystore2 error `SYSTEM_ERROR`; a row that does not decode makes the call fail
on its own read, and SQLite does not fix the order of the rows, so then only the error is stated.
Hypotheses: the contract for `load_blob_components` (`LoadBlobComponentsContract`) with the
observations `rows`, `scanOk`, `decodes`, `typeFails` and `intact`; `tx` is a transaction on a
connection of keystore2 (`OnKeystoreConn stock`) of the class `sqlOwn` whose database file is intact
(`intact`: on a file whose index lacks the entry of a row, the query does not see that row);
`load_km` and `load_public` of the load bits; the metadata read returns `Ok m` and the blob read
returns `r`; the `context` assumptions at the first two calls.
Walked errors: every error in `r` has a cause chain that can be walked (`hwalk`, the domain
of `AnyWalkedStrCtxSpec`); the `context` call on the metadata keeps an `Ok`.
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
    (h1 : Keystore2Verify.ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : Keystore2Verify.ExternalsMore.AnyWalkedStrCtxSpec walks root BlobComponents)
    (hwalk : ∀ x, r = .Err x → walks x) :
    load_key_components tx load_bits key_id ⦃ (result :
        core.result.Result database.KeyEntry anyhow.Error) =>
      ∃ e, result = .Err e ∧
        (scanOk tx key_id → decodes tx key_id → LoadedBlobsPresent (rows tx key_id) km pub →
          root e = ErrRoot.ks Keystore2Verify.Permission.sysError) ⦄ := by
  have hc := hlbc.1 key_id load_bits tx km pub r htx hown hint hkm hpub hb
  obtain ⟨x, hx, hr⟩ := hc.2.2.2.1 hunk
  let c := toStr "In load_key_components."
  have hm' := h1 m c
  obtain ⟨e, he, hre⟩ := h2.2 x c (hwalk x hx)
  have hb' := hb.trans (congrArg ok hx)
  refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Err e) ?_ ⟨e, rfl, fun hs hd hp => hre.trans (hr hs hd hp)⟩
  simp [load_key_components, hm, hm', hb', he, c, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

/-- boundary(KeyMetaData::load_from_db, KeystoreDB::load_blob_components): the transaction's read of
`persistent.keymetadata` succeeds and its blob read returns. The error depends on the data
in the newest selected row of `persistent.blobentry`.
conditional: if the metadata read returns `Ok m`, the blob read returns, the blob rows of the
key have distinct ids and known subcomponent types, and the newest row of a type whose blob the load
bits select holds no blob (`NULL`, or a value of another SQL type), `load_key_components` returns an
error and no key entry. When SQLite gives the rows of the blob query without an error (`scanOk`), its
root cause is the `rusqlite` error of reading that cell as a blob, of class `other`. Hypotheses as
in `load_key_components_unknown_subcomponent`, except the premises on the rows, and every blob row
of the key decodes (`decodes`): a row that does not decode can be the newest of its type and hold a
blob that `rows` does not list. The ids are distinct in keystore2's schema (`id` is the
`INTEGER PRIMARY KEY`, database.rs:1080-1086); with two newest rows of the same id, SQLite can take
the one that holds a blob, and the call does not fail.
Walked errors: every error in `r` has a cause chain that can be walked (`hwalk`, the domain
of `AnyWalkedStrCtxSpec`); the `context` call on the metadata keeps an `Ok`.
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
    (h1 : Keystore2Verify.ExternalsMore.AnyStrCtxPreservesOkSpec database.KeyMetaData)
    (h2 : Keystore2Verify.ExternalsMore.AnyWalkedStrCtxSpec walks root BlobComponents)
    (hwalk : ∀ x, r = .Err x → walks x) :
    load_key_components tx load_bits key_id ⦃ (result :
        core.result.Result database.KeyEntry anyhow.Error) =>
      ∃ e, result = .Err e ∧ (scanOk tx key_id → root e = ErrRoot.other) ⦄ := by
  have hc := hlbc.1 key_id load_bits tx km pub r htx hown hint hkm hpub hb
  obtain ⟨x, hx, hr⟩ := hc.2.2.2.2.1 hdec hids hknown hmiss
  let c := toStr "In load_key_components."
  have hm' := h1 m c
  obtain ⟨e, he, hre⟩ := h2.2 x c (hwalk x hx)
  have hb' := hb.trans (congrArg ok hx)
  refine Keystore2Verify.SpecStyle.spec_of_ok (v := .Err e) ?_ ⟨e, rfl, fun hs => hre.trans (hr hs)⟩
  simp [load_key_components, hm, hm', hb', he, c, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]

end keystore2.database.KeystoreDB

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals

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
  simp [database.KeystoreDB.load_key_components, hm]

end Keystore2Verify.DatabaseKeystoreDb
