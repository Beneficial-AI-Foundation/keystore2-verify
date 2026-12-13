import Keystore2Verify.Proofs.Database.TransactionBehavior
import Keystore2Verify.Proofs.Database.KeyMetaEntry
import Keystore2Verify.Proofs.Database.KeyMetaData
import Keystore2Verify.Proofs.Database.BlobMetaEntry
import Keystore2Verify.Proofs.Database.BlobMetaData
import Keystore2Verify.Proofs.Database.KeyType
import Keystore2Verify.Proofs.Database.Uuid
import Keystore2Verify.Proofs.Database.EncryptedBy
import Keystore2Verify.Proofs.Database.DateTime
import Keystore2Verify.Proofs.Database.DateTimeError
import Keystore2Verify.Proofs.Database.KeyLifeCycle
import Keystore2Verify.Proofs.Database.BlobState
import Keystore2Verify.Proofs.Database.KeyEntryLoadBits
import Keystore2Verify.Proofs.Database.KeyIdGuard
import Keystore2Verify.Proofs.Database.CertificateInfo
import Keystore2Verify.Proofs.Database.KeyEntry
import Keystore2Verify.Proofs.Database.SubComponentType
import Keystore2Verify.Proofs.Database.DoGc
import Keystore2Verify.Proofs.Database.BootTime
import Keystore2Verify.Proofs.Database.AuthTokenEntry

namespace keystore2.database.TransactionBehavior.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : database.TransactionBehavior) :
    clone self ⦃ (result : database.TransactionBehavior) =>
      result = self ⦄

end keystore2.database.TransactionBehavior.Insts.CoreCloneClone

namespace keystore2.rusqlite.transaction.TransactionBehavior.Insts.CoreConvertFromTransactionBehavior
open Aeneas Aeneas.Std Result

recall from_spec (val : database.TransactionBehavior) :
    «from» val ⦃ (result : rusqlite.transaction.TransactionBehavior) =>
      (val = .Deferred → result = .Deferred) ∧
      (∀ s, val = .Immediate s → result = .Immediate) ⦄

end keystore2.rusqlite.transaction.TransactionBehavior.Insts.CoreConvertFromTransactionBehavior

namespace keystore2.database.KeyMetaEntry
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Database Keystore2Verify.Externals

recall db_tag_spec (self : database.KeyMetaEntry) :
    db_tag self ⦃ (result : Std.I64) =>
      result.val = keyMetaEntryRank self ⦄

recall new_from_sql_spec (db_tag : Std.I64) (data : database.utils.SqlField)
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (walksSql : rusqlite.error.Error → Prop)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames)
    (hgetD : db_tag = 0#i64 ∨ db_tag = 1#i64 →
      ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
        database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql.column_result
        (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
          database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql))
    (hgetV : db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 4#i64 →
      ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
        alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql.column_result
        (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
          alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql))
    (hcolD : db_tag = 0#i64 ∨ db_tag = 1#i64 → sqlColumn cell vref data ≠ none →
      DateTimeFromSqlContract vref fsk)
    (hcolV : db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 4#i64 → sqlColumn cell vref data ≠ none →
      ExternalsMore.VecU8FromSqlSpec vref fsk)
    (hok0 : db_tag = 0#i64 → ∀ v,
      database.utils.SqlField.get database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.creationDate.inst (.Ok v) () =
        ok (.Ok v))
    (hok1 : db_tag = 1#i64 → ∀ v,
      database.utils.SqlField.get database.DateTime.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.attestationExpirationDate.inst
        (.Ok v) () = ok (.Ok v))
    (hok2 : db_tag = 2#i64 → ∀ v,
      database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.attestationMacedPublicKey.inst
        (.Ok v) () = ok (.Ok v))
    (hok3 : db_tag = 3#i64 → ∀ v,
      database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.attestationRawPubKey.inst
        (.Ok v) () = ok (.Ok v))
    (hok4 : db_tag = 4#i64 → ∀ v,
      database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.sec1PublicKey.inst
        (.Ok v) () = ok (.Ok v))
    (hctx0 : db_tag = 0#i64 → (∀ i, sqlColumn cell vref data ≠ some (.integer i)) →
      RusqliteWithContextAssumption (T := database.DateTime) walksSql rootSql root .creationDate)
    (hctx1 : db_tag = 1#i64 → (∀ i, sqlColumn cell vref data ≠ some (.integer i)) →
      RusqliteWithContextAssumption (T := database.DateTime) walksSql rootSql root
        .attestationExpirationDate)
    (hctx2 : db_tag = 2#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
      RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root
        .attestationMacedPublicKey)
    (hctx3 : db_tag = 3#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
      RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root
        .attestationRawPubKey)
    (hctx4 : db_tag = 4#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
      RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root
        .sec1PublicKey)
    (hargs : ((db_tag = 0#i64 ∨ db_tag = 1#i64) ∧
        ∀ i, sqlColumn cell vref data ≠ some (.integer i)) ∨
      ((db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 4#i64) ∧
        ∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
      CoreFmtArgumentsFromStrNonconstSpec)
    (hfmt : ((db_tag = 0#i64 ∨ db_tag = 1#i64) ∧
        ∀ i, sqlColumn cell vref data ≠ some (.integer i)) ∨
      ((db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 4#i64) ∧
        ∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) ∨
      db_tag.val < 0 ∨ 4 < db_tag.val → AllocFmtFormatSpec)
    (hnew : db_tag.val < 0 ∨ 4 < db_tag.val → AnyhowAdhocNewSpec root)
    (hmu : db_tag.val < 0 ∨ 4 < db_tag.val → AnyhowMustUseSpec)
    (hname : ∀ c, sqlColumn cell vref data = some c →
      ¬ ExternalsMore.Utf8Ok (colName data.2 data.1) →
      (db_tag = 0#i64 ∨ db_tag = 1#i64 → ∃ i, c = .integer i) ∧
      (db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 4#i64 → ∃ bs, c = .blob bs)) :
    new_from_sql db_tag data
      ⦃ (result : core.result.Result database.KeyMetaEntry anyhow.Error) =>
      match result with
      | .Ok entry =>
          0 ≤ db_tag.val ∧ db_tag.val ≤ 4 ∧
          (db_tag = 0#i64 → ∃ i, sqlColumn cell vref data = some (.integer i) ∧
            entry = .CreationDate i) ∧
          (db_tag = 1#i64 → ∃ i, sqlColumn cell vref data = some (.integer i) ∧
            entry = .AttestationExpirationDate i) ∧
          (db_tag = 2#i64 → ∃ bs v, sqlColumn cell vref data = some (.blob bs) ∧
            entry = .AttestationMacedPublicKey v ∧ v.val = bs) ∧
          (db_tag = 3#i64 → ∃ bs v, sqlColumn cell vref data = some (.blob bs) ∧
            entry = .AttestationRawPubKey v ∧ v.val = bs) ∧
          (db_tag = 4#i64 → ∃ bs v, sqlColumn cell vref data = some (.blob bs) ∧
            entry = .Sec1PublicKey v ∧ v.val = bs)
      | .Err e =>
          root e = ErrRoot.other ∧
          (db_tag = 0#i64 ∨ db_tag = 1#i64 →
            ∀ i, sqlColumn cell vref data ≠ some (.integer i)) ∧
          (db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 4#i64 →
            ∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) ⦄

end keystore2.database.KeyMetaEntry

namespace keystore2.database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.KeyMetaEntry) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

end keystore2.database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry

namespace keystore2.database.KeyMetaEntry.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall cmp_spec (self other : database.KeyMetaEntry)
    (h : keyMetaEntryRank self = keyMetaEntryRank other → 2 ≤ keyMetaEntryRank self →
      VecU8CmpSpec) :
    cmp self other ⦃ (result : Ordering) =>
      result = keyMetaEntryCmp self other ⦄

end keystore2.database.KeyMetaEntry.Insts.CoreCmpOrd

namespace keystore2.database.KeyMetaEntry.Insts.CoreCmpPartialOrdKeyMetaEntry
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall partial_cmp_spec (self other : database.KeyMetaEntry)
    (h : keyMetaEntryRank self = keyMetaEntryRank other → 2 ≤ keyMetaEntryRank self →
      VecU8CmpSpec) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (keyMetaEntryCmp self other) ⦄

end keystore2.database.KeyMetaEntry.Insts.CoreCmpPartialOrdKeyMetaEntry

namespace keystore2.database.KeyMetaData.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Database

recall default_spec (view : MetaView database.KeyMetaEntry)
    (hdef : HashMapDefaultSpec database.KeyMetaEntry view)
    (hseed : ExternalsMore.HasherSeeded) :
    default ⦃ (result : database.KeyMetaData) =>
      ∀ k, view result.data k = none ⦄

end keystore2.database.KeyMetaData.Insts.CoreDefaultDefault

namespace keystore2.database.KeyMetaData.Insts.CoreCmpPartialEqKeyMetaData
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall eq_spec (self other : database.KeyMetaData) (view : MetaView database.KeyMetaEntry)
    (heq : HashMapEqSpec view database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ ∀ k, (view self.data k = none ∧ view other.data k = none) ∨
        ∃ x y, view self.data k = some x ∧ view other.data k = some y ∧ x = y ⦄

end keystore2.database.KeyMetaData.Insts.CoreCmpPartialEqKeyMetaData

namespace keystore2.database.KeyMetaData
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall add_spec (self : database.KeyMetaData) (entry : database.KeyMetaEntry)
    (view : MetaView database.KeyMetaEntry) (hins : HashMapInsertSpec view) :
    add self entry ⦃ (result : database.KeyMetaData) =>
      ∃ t, database.KeyMetaEntry.db_tag entry = ok t ∧ view result.data t = some entry ∧
        ∀ j, j ≠ t → view result.data j = view self.data j ⦄

recall creation_date_spec (self : database.KeyMetaData)
    (view : MetaView database.KeyMetaEntry) (hget : HashMapGetSpec view) :
    creation_date self ⦃ (result : Option database.DateTime) =>
      ∀ v, result = some v ↔ view self.data 0#i64 = some (.CreationDate v) ⦄

recall attestation_expiration_date_spec (self : database.KeyMetaData)
    (view : MetaView database.KeyMetaEntry) (hget : HashMapGetSpec view) :
    attestation_expiration_date self ⦃ (result : Option database.DateTime) =>
      ∀ v, result = some v ↔
        view self.data 1#i64 = some (.AttestationExpirationDate v) ⦄

recall attestation_maced_public_key_spec (self : database.KeyMetaData)
    (view : MetaView database.KeyMetaEntry) (hget : HashMapGetSpec view) :
    attestation_maced_public_key self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔
        view self.data 2#i64 = some (.AttestationMacedPublicKey v) ⦄

recall attestation_raw_pub_key_spec (self : database.KeyMetaData)
    (view : MetaView database.KeyMetaEntry) (hget : HashMapGetSpec view) :
    attestation_raw_pub_key self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 3#i64 = some (.AttestationRawPubKey v) ⦄

recall sec1_public_key_spec (self : database.KeyMetaData)
    (view : MetaView database.KeyMetaEntry) (hget : HashMapGetSpec view) :
    sec1_public_key self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 4#i64 = some (.Sec1PublicKey v) ⦄

end keystore2.database.KeyMetaData

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.KeyMetaData.Insts
open CoreDefaultDefault renaming default → keyMetaDataDefault

recall key_meta_data_default_seed_panics
    (hmap : MetaMapSeedPanicSpec database.KeyMetaEntry)
    (hseed : std.hash.random.RandomState.Insts.CoreDefaultDefault.default = fail .panic) :
    keyMetaDataDefault = fail .panic

end Keystore2Verify.Database

namespace keystore2.database.BlobMetaEntry
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Database Keystore2Verify.Externals

recall db_tag_spec (self : database.BlobMetaEntry) :
    db_tag self ⦃ (result : Std.I64) =>
      result.val = blobMetaEntryRank self ⦄

recall new_from_sql_spec (db_tag : Std.I64) (data : database.utils.SqlField)
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (walksSql : rusqlite.error.Error → Prop)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames)
    (hget0 : db_tag = 0#i64 →
      ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
        database.EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql.column_result
        (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
          database.EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql))
    (hgetV : db_tag = 1#i64 ∨ db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 5#i64 →
      ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
        alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql.column_result
        (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
          alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql))
    (hget4 : db_tag = 4#i64 →
      ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
        database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql.column_result
        (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
          database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql))
    (hget6 : db_tag = 6#i64 →
      ExternalsMore.RowGetAssumption cell colName fsk walksSql rootSql
        I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result
        (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
          I32.Insts.RusqliteTypesFrom_sqlFromSql))
    (hcol0 : db_tag = 0#i64 → sqlColumn cell vref data ≠ none →
      EncryptedByFromSqlContract vref fsk)
    (hcolV : db_tag = 1#i64 ∨ db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 5#i64 →
      sqlColumn cell vref data ≠ none → ExternalsMore.VecU8FromSqlSpec vref fsk)
    (hcol4 : db_tag = 4#i64 → sqlColumn cell vref data ≠ none → UuidFromSqlContract vref fsk)
    (hcol6 : db_tag = 6#i64 → sqlColumn cell vref data ≠ none →
      ExternalsMore.I32FromSqlSpec vref fsk)
    (hok0 : db_tag = 0#i64 → ∀ v,
      database.utils.SqlField.get database.EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.encryptedBy.inst
        (.Ok v) () = ok (.Ok v))
    (hok1 : db_tag = 1#i64 → ∀ v,
      database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.salt.inst
        (.Ok v) () = ok (.Ok v))
    (hok2 : db_tag = 2#i64 → ∀ v,
      database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.iv.inst
        (.Ok v) () = ok (.Ok v))
    (hok3 : db_tag = 3#i64 → ∀ v,
      database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.aeadTag.inst
        (.Ok v) () = ok (.Ok v))
    (hok4 : db_tag = 4#i64 → ∀ v,
      database.utils.SqlField.get database.Uuid.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.kmUuid.inst
        (.Ok v) () = ok (.Ok v))
    (hok5 : db_tag = 5#i64 → ∀ v,
      database.utils.SqlField.get alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.publicKey.inst
        (.Ok v) () = ok (.Ok v))
    (hok6 : db_tag = 6#i64 → ∀ v,
      database.utils.SqlField.get I32.Insts.RusqliteTypesFrom_sqlFromSql data =
        ok (.Ok v) →
      core.result.Result.Insts.AnyhowContext.with_context
        (anyhow.context.ext.StdError.Blanket rusqlite.error.Error.Insts.CoreErrorError)
        alloc.string.String.Insts.CoreFmtDisplay MetadataMessage.maxBootLevel.inst
        (.Ok v) () = ok (.Ok v))
    (hctx0 : db_tag = 0#i64 → sqlColumn cell vref data ≠ some .null →
      (∀ i, sqlColumn cell vref data ≠ some (.integer i)) →
      RusqliteWithContextAssumption (T := database.EncryptedBy) walksSql rootSql root .encryptedBy)
    (hctx1 : db_tag = 1#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
      RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root .salt)
    (hctx2 : db_tag = 2#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
      RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root .iv)
    (hctx3 : db_tag = 3#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
      RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root .aeadTag)
    (hctx4 : db_tag = 4#i64 →
      (∀ bs, sqlColumn cell vref data = some (.blob bs) → bs.length ≠ 16) →
      RusqliteWithContextAssumption (T := database.Uuid) walksSql rootSql root .kmUuid)
    (hctx5 : db_tag = 5#i64 → (∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) →
      RusqliteWithContextAssumption (T := alloc.vec.Vec Std.U8) walksSql rootSql root .publicKey)
    (hctx6 : db_tag = 6#i64 →
      (∀ i : Std.I64, sqlColumn cell vref data = some (.integer i) →
        i.val < Std.I32.min ∨ Std.I32.max < i.val) →
      RusqliteWithContextAssumption (T := Std.I32) walksSql rootSql root .maxBootLevel)
    (hargs : (db_tag = 0#i64 ∧ sqlColumn cell vref data ≠ some .null ∧
        ∀ i, sqlColumn cell vref data ≠ some (.integer i)) ∨
      ((db_tag = 1#i64 ∨ db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 5#i64) ∧
        ∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) ∨
      (db_tag = 4#i64 ∧ ∀ bs, sqlColumn cell vref data = some (.blob bs) → bs.length ≠ 16) ∨
      (db_tag = 6#i64 ∧ ∀ i : Std.I64, sqlColumn cell vref data = some (.integer i) →
          i.val < Std.I32.min ∨ Std.I32.max < i.val) →
      CoreFmtArgumentsFromStrNonconstSpec)
    (hfmt : (db_tag = 0#i64 ∧ sqlColumn cell vref data ≠ some .null ∧
        ∀ i, sqlColumn cell vref data ≠ some (.integer i)) ∨
      ((db_tag = 1#i64 ∨ db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 5#i64) ∧
        ∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) ∨
      (db_tag = 4#i64 ∧ ∀ bs, sqlColumn cell vref data = some (.blob bs) → bs.length ≠ 16) ∨
      (db_tag = 6#i64 ∧ ∀ i : Std.I64, sqlColumn cell vref data = some (.integer i) →
          i.val < Std.I32.min ∨ Std.I32.max < i.val) ∨
      db_tag.val < 0 ∨ 6 < db_tag.val → AllocFmtFormatSpec)
    (hnew : db_tag.val < 0 ∨ 6 < db_tag.val → AnyhowAdhocNewSpec root)
    (hmu : db_tag.val < 0 ∨ 6 < db_tag.val → AnyhowMustUseSpec)
    (hname : ∀ c, sqlColumn cell vref data = some c →
      ¬ ExternalsMore.Utf8Ok (colName data.2 data.1) →
      (db_tag = 0#i64 → c = .null ∨ ∃ i, c = .integer i) ∧
      (db_tag = 1#i64 ∨ db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 4#i64 ∨
        db_tag = 5#i64 → ∃ bs, c = .blob bs) ∧
      (db_tag = 6#i64 → ∃ i, c = .integer i)) :
    new_from_sql db_tag data
      ⦃ (result : core.result.Result database.BlobMetaEntry anyhow.Error) =>
      match result with
      | .Ok entry =>
          0 ≤ db_tag.val ∧ db_tag.val ≤ 6 ∧
          (db_tag = 0#i64 →
            (sqlColumn cell vref data = some .null ∧ entry = .EncryptedBy .Password) ∨
            ∃ i, sqlColumn cell vref data = some (.integer i) ∧
              entry = .EncryptedBy (.KeyId i)) ∧
          (db_tag = 1#i64 → ∃ bs v, sqlColumn cell vref data = some (.blob bs) ∧
            entry = .Salt v ∧ v.val = bs) ∧
          (db_tag = 2#i64 → ∃ bs v, sqlColumn cell vref data = some (.blob bs) ∧
            entry = .Iv v ∧ v.val = bs) ∧
          (db_tag = 3#i64 → ∃ bs v, sqlColumn cell vref data = some (.blob bs) ∧
            entry = .AeadTag v ∧ v.val = bs) ∧
          (db_tag = 4#i64 → ∃ bs u, sqlColumn cell vref data = some (.blob bs) ∧
            bs.length = 16 ∧ entry = .KmUuid u ∧ u.val = bs) ∧
          (db_tag = 5#i64 → ∃ bs v, sqlColumn cell vref data = some (.blob bs) ∧
            entry = .PublicKey v ∧ v.val = bs) ∧
          (db_tag = 6#i64 → ∃ (i : Std.I64) (x : Std.I32),
            sqlColumn cell vref data = some (.integer i) ∧ Std.I32.min ≤ i.val ∧
            i.val ≤ Std.I32.max ∧ entry = .MaxBootLevel x ∧ x.val = i.val)
      | .Err e =>
          root e = ErrRoot.other ∧
          (db_tag = 0#i64 → sqlColumn cell vref data ≠ some .null ∧
            ∀ i, sqlColumn cell vref data ≠ some (.integer i)) ∧
          (db_tag = 1#i64 ∨ db_tag = 2#i64 ∨ db_tag = 3#i64 ∨ db_tag = 5#i64 →
            ∀ bs, sqlColumn cell vref data ≠ some (.blob bs)) ∧
          (db_tag = 4#i64 → ∀ bs, sqlColumn cell vref data = some (.blob bs) →
            bs.length ≠ 16) ∧
          (db_tag = 6#i64 → ∀ i : Std.I64, sqlColumn cell vref data = some (.integer i) →
            i.val < Std.I32.min ∨ Std.I32.max < i.val) ⦄

end keystore2.database.BlobMetaEntry

namespace keystore2.database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.BlobMetaEntry) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

end keystore2.database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry

namespace keystore2.database.BlobMetaEntry.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall cmp_spec (self other : database.BlobMetaEntry)
    (h : blobMetaEntryRank self = blobMetaEntryRank other →
      blobMetaEntryRank self ∈ [1, 2, 3, 5] → VecU8CmpSpec)
    (harr : blobMetaEntryRank self = blobMetaEntryRank other → blobMetaEntryRank self = 4 →
      ArrayU8Cmp16Spec) :
    cmp self other ⦃ (result : Ordering) =>
      result = blobMetaEntryCmp self other ⦄

end keystore2.database.BlobMetaEntry.Insts.CoreCmpOrd

namespace keystore2.database.BlobMetaEntry.Insts.CoreCmpPartialOrdBlobMetaEntry
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall partial_cmp_spec (self other : database.BlobMetaEntry)
    (h : blobMetaEntryRank self = blobMetaEntryRank other →
      blobMetaEntryRank self ∈ [1, 2, 3, 5] → VecU8CmpSpec)
    (harr : blobMetaEntryRank self = blobMetaEntryRank other → blobMetaEntryRank self = 4 →
      ArrayU8Cmp16Spec) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (blobMetaEntryCmp self other) ⦄

end keystore2.database.BlobMetaEntry.Insts.CoreCmpPartialOrdBlobMetaEntry

namespace keystore2.database.BlobMetaData.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Database

recall default_spec (view : MetaView database.BlobMetaEntry)
    (hdef : HashMapDefaultSpec database.BlobMetaEntry view)
    (hseed : ExternalsMore.HasherSeeded) :
    default ⦃ (result : database.BlobMetaData) =>
      ∀ k, view result.data k = none ⦄

end keystore2.database.BlobMetaData.Insts.CoreDefaultDefault

namespace keystore2.database.BlobMetaData.Insts.CoreCmpPartialEqBlobMetaData
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall eq_spec (self other : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (heq : HashMapEqSpec view database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ ∀ k, (view self.data k = none ∧ view other.data k = none) ∨
        ∃ x y, view self.data k = some x ∧ view other.data k = some y ∧ x = y ⦄

end keystore2.database.BlobMetaData.Insts.CoreCmpPartialEqBlobMetaData

namespace keystore2.database.BlobMetaData
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall add_spec (self : database.BlobMetaData) (entry : database.BlobMetaEntry)
    (view : MetaView database.BlobMetaEntry) (hins : HashMapInsertSpec view) :
    add self entry ⦃ (result : database.BlobMetaData) =>
      ∃ t, database.BlobMetaEntry.db_tag entry = ok t ∧ view result.data t = some entry ∧
        ∀ j, j ≠ t → view result.data j = view self.data j ⦄

recall encrypted_by_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    encrypted_by self ⦃ (result : Option database.EncryptedBy) =>
      ∀ v, result = some v ↔ view self.data 0#i64 = some (.EncryptedBy v) ⦄

recall salt_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    salt self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 1#i64 = some (.Salt v) ⦄

recall iv_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    iv self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 2#i64 = some (.Iv v) ⦄

recall aead_tag_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    aead_tag self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 3#i64 = some (.AeadTag v) ⦄

recall km_uuid_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    km_uuid self ⦃ (result : Option database.Uuid) =>
      ∀ v, result = some v ↔ view self.data 4#i64 = some (.KmUuid v) ⦄

recall public_key_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    public_key self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 5#i64 = some (.PublicKey v) ⦄

recall max_boot_level_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    max_boot_level self ⦃ (result : Option Std.I32) =>
      ∀ v, result = some v ↔ view self.data 6#i64 = some (.MaxBootLevel v) ⦄

end keystore2.database.BlobMetaData

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.BlobMetaData.Insts
open CoreDefaultDefault renaming default → blobMetaDataDefault

recall blob_meta_data_default_seed_panics
    (hmap : MetaMapSeedPanicSpec database.BlobMetaEntry)
    (hseed : std.hash.random.RandomState.Insts.CoreDefaultDefault.default = fail .panic) :
    blobMetaDataDefault = fail .panic

end Keystore2Verify.Database

namespace keystore2.database.KeyType.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : database.KeyType) :
    clone self ⦃ (result : database.KeyType) =>
      result = self ⦄

end keystore2.database.KeyType.Insts.CoreCloneClone

namespace keystore2.database.KeyType.Insts.CoreCmpPartialEqKeyType
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.KeyType) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

end keystore2.database.KeyType.Insts.CoreCmpPartialEqKeyType

namespace keystore2.database.KeyType.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall cmp_spec (self other : database.KeyType) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare (keyTypeRank self) (keyTypeRank other) ⦄

end keystore2.database.KeyType.Insts.CoreCmpOrd

namespace keystore2.database.KeyType.Insts.CoreCmpPartialOrdKeyType
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall partial_cmp_spec (self other : database.KeyType) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare (keyTypeRank self) (keyTypeRank other)) ⦄

end keystore2.database.KeyType.Insts.CoreCmpPartialOrdKeyType

namespace keystore2.database.Uuid.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : database.Uuid) :
    clone self ⦃ (result : database.Uuid) =>
      result = self ⦄

end keystore2.database.Uuid.Insts.CoreCloneClone

namespace keystore2.database.Uuid.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result

recall default_spec :
    default ⦃ (result : database.Uuid) =>
      result.val = List.replicate 16 (0#u8) ⦄

end keystore2.database.Uuid.Insts.CoreDefaultDefault

namespace keystore2.database.Uuid.Insts.CoreCmpPartialEqUuid
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.Uuid) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

end keystore2.database.Uuid.Insts.CoreCmpPartialEqUuid

namespace keystore2.database.Uuid.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall cmp_spec (self other : database.Uuid) (h : ArrayU8Cmp16Spec) :
    cmp self other ⦃ (result : Ordering) =>
      result = lexCmp self.val other.val ⦄

end keystore2.database.Uuid.Insts.CoreCmpOrd

namespace keystore2.database.Uuid.Insts.CoreCmpPartialOrdUuid
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall partial_cmp_spec (self other : database.Uuid) (h : ArrayU8Cmp16Spec) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (lexCmp self.val other.val) ⦄

end keystore2.database.Uuid.Insts.CoreCmpPartialOrdUuid

namespace keystore2.database.Uuid.Insts.CoreOpsDerefDerefArrayU816
open Aeneas Aeneas.Std Result

recall deref_spec (self : database.Uuid) :
    deref self ⦃ (result : Std.Array Std.U8 16#usize) =>
      result = self ⦄

end keystore2.database.Uuid.Insts.CoreOpsDerefDerefArrayU816

namespace keystore2.database.Uuid.Insts.CoreConvertFromSecurityLevel
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

recall from_spec (sec_level : SecurityLevel.SecurityLevel) :
    «from» sec_level ⦃ (result : database.Uuid) =>
      result.val.length = 16 ∧
      (beNat result.val : Int) = sec_level.val % 2 ^ 128 ⦄

end keystore2.database.Uuid.Insts.CoreConvertFromSecurityLevel

namespace keystore2.database.EncryptedBy.Insts.CoreCmpPartialEqEncryptedBy
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.EncryptedBy) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

end keystore2.database.EncryptedBy.Insts.CoreCmpPartialEqEncryptedBy

namespace keystore2.database.EncryptedBy.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall cmp_spec (self other : database.EncryptedBy) :
    cmp self other ⦃ (result : Ordering) =>
      result = encryptedByCmp self other ⦄

end keystore2.database.EncryptedBy.Insts.CoreCmpOrd

namespace keystore2.database.EncryptedBy.Insts.CoreCmpPartialOrdEncryptedBy
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall partial_cmp_spec (self other : database.EncryptedBy) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (encryptedByCmp self other) ⦄

end keystore2.database.EncryptedBy.Insts.CoreCmpPartialOrdEncryptedBy

namespace keystore2.database.DateTime.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : database.DateTime) :
    clone self ⦃ (result : database.DateTime) =>
      result = self ⦄

end keystore2.database.DateTime.Insts.CoreCloneClone

namespace keystore2.database.DateTime.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result

recall default_spec :
    default ⦃ (result : database.DateTime) =>
      result = 0#i64 ⦄

end keystore2.database.DateTime.Insts.CoreDefaultDefault

namespace keystore2.database.DateTime.Insts.CoreCmpPartialEqDateTime
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.DateTime) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

end keystore2.database.DateTime.Insts.CoreCmpPartialEqDateTime

namespace keystore2.database.DateTime.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

recall cmp_spec (self other : database.DateTime) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄

end keystore2.database.DateTime.Insts.CoreCmpOrd

namespace keystore2.database.DateTime.Insts.CoreCmpPartialOrdDateTime
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : database.DateTime) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄

end keystore2.database.DateTime.Insts.CoreCmpPartialOrdDateTime

namespace keystore2.database.DateTime
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open std.time

recall from_millis_epoch_spec (millis : Std.I64) :
    from_millis_epoch millis ⦃ (result : database.DateTime) =>
      result = millis ⦄

recall to_millis_epoch_spec (self : database.DateTime) :
    to_millis_epoch self ⦃ (result : Std.I64) =>
      result = self ⦄

recall now_spec (nanos : SystemTime → Int) (dnanos : core.time.Duration → Nat)
    (t : SystemTime) (hnow : SystemTime.now = ok t)
    (hep : UnixEpochSpec nanos) (hds : DurationSinceSpec nanos dnanos)
    (hms : 0 ≤ nanos t → DurationAsMillisSpec dnanos)
    (hc : 0 ≤ nanos t → I64TryFromU128Spec)
    (hmsfit : 0 ≤ nanos t → Std.I64.max < nanos t / 1000000 →
      nanos t / 1000000 ≤ Std.U128.max) :
    now ⦃ (result : core.result.Result database.DateTime database.DateTimeError) =>
      match result with
      | .Ok v => 0 ≤ nanos t ∧ nanos t / 1000000 ≤ Std.I64.max ∧ v.val = nanos t / 1000000
      | .Err e =>
          (nanos t < 0 ∧ ∃ ep e', SystemTime.UNIX_EPOCH = ok ep ∧
            SystemTime.duration_since t ep = ok (.Err e') ∧ e = .SystemTimeError e') ∨
          (0 ≤ nanos t ∧ Std.I64.max < nanos t / 1000000 ∧
            ∃ e', e = .TypeConversion e') ⦄

end keystore2.database.DateTime

namespace keystore2.database.DateTime.Insts.CoreConvertTryFromSystemTimeDateTimeError
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open std.time

recall try_from_spec (t : SystemTime) (nanos : SystemTime → Int)
    (dnanos : core.time.Duration → Nat) (hep : UnixEpochSpec nanos)
    (hds : DurationSinceSpec nanos dnanos)
    (hms : 0 ≤ nanos t → DurationAsMillisSpec dnanos)
    (hc : 0 ≤ nanos t → I64TryFromU128Spec)
    (hmsfit : 0 ≤ nanos t → Std.I64.max < nanos t / 1000000 →
      nanos t / 1000000 ≤ Std.U128.max) :
    try_from t ⦃ (result : core.result.Result database.DateTime database.DateTimeError) =>
      match result with
      | .Ok v => 0 ≤ nanos t ∧ nanos t / 1000000 ≤ Std.I64.max ∧ v.val = nanos t / 1000000
      | .Err e =>
          (nanos t < 0 ∧ ∃ ep e', SystemTime.UNIX_EPOCH = ok ep ∧
            SystemTime.duration_since t ep = ok (.Err e') ∧ e = .SystemTimeError e') ∨
          (0 ≤ nanos t ∧ Std.I64.max < nanos t / 1000000 ∧
            ∃ e', e = .TypeConversion e') ⦄

end keystore2.database.DateTime.Insts.CoreConvertTryFromSystemTimeDateTimeError

namespace keystore2.database.DateTime.Insts.CoreConvertTryIntoSystemTimeDateTimeError
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open std.time
open database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleDurationOptionSystemTime → fnOnceSub
open database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure_1.Insts
  renaming CoreOpsFunctionFnOnceTupleDurationOptionSystemTime → fnOnceAdd

recall try_into_spec (self : database.DateTime) (nanos : SystemTime → Int)
    (dnanos : core.time.Duration → Nat)
    (t : SystemTime) (hnow : SystemTime.now = ok t)
    (hep : UnixEpochSpec nanos) (hds : DurationSinceSpec nanos dnanos)
    (hu : 0 ≤ nanos t → U64TryFromI64Spec)
    (hfm : 0 ≤ nanos t → 0 ≤ self.val → DurationFromMillisSpec dnanos)
    (hpc : 0 ≤ nanos t → 0 ≤ self.val → DurationPartialCmpSpec dnanos)
    (hcs : 0 ≤ nanos t → 0 ≤ self.val → DurationCheckedSubSpec dnanos)
    (hand : 0 ≤ nanos t → 0 ≤ self.val → self.val * 1000000 < nanos t →
      OptionAndThenSpec fnOnceSub)
    (hsub : 0 ≤ nanos t → 0 ≤ self.val → self.val * 1000000 < nanos t →
      SystemTimeCheckedSubSpec nanos dnanos)
    (hand1 : 0 ≤ nanos t → 0 ≤ self.val → nanos t ≤ self.val * 1000000 →
      OptionAndThenSpec fnOnceAdd)
    (hadd : 0 ≤ nanos t → 0 ≤ self.val → nanos t ≤ self.val * 1000000 →
      SystemTimeCheckedAddSpec nanos dnanos) :
    try_into self ⦃ (result : core.result.Result SystemTime database.DateTimeError) =>
      match result with
      | .Ok t' => 0 ≤ nanos t ∧ 0 ≤ self.val ∧ nanos t' = self.val * 1000000
      | .Err e =>
          (nanos t < 0 ∧ ∃ ep e', SystemTime.UNIX_EPOCH = ok ep ∧
            SystemTime.duration_since t ep = ok (.Err e') ∧ e = .SystemTimeError e') ∨
          (0 ≤ nanos t ∧ self.val < 0 ∧ ∃ e', e = .TypeConversion e') ⦄

end keystore2.database.DateTime.Insts.CoreConvertTryIntoSystemTimeDateTimeError

namespace keystore2.database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure.Insts.CoreOpsFunctionFnOnceTupleDurationOptionSystemTime
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open std.time

recall call_once_spec (c : SystemTime) (tupled_args : core.time.Duration)
    (nanos : SystemTime → Int) (dnanos : core.time.Duration → Nat)
    (hsub : SystemTimeCheckedSubSpec nanos dnanos) :
    call_once c tupled_args ⦃ (result : Option SystemTime) =>
      (unixNanosMin ≤ nanos c - dnanos tupled_args ∧
          nanos c - dnanos tupled_args ≤ unixNanosMax →
        ∃ t', result = some t' ∧ nanos t' = nanos c - dnanos tupled_args) ∧
      (nanos c - dnanos tupled_args < unixNanosMin ∨
          unixNanosMax < nanos c - dnanos tupled_args →
        result = none) ⦄

end keystore2.database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure.Insts.CoreOpsFunctionFnOnceTupleDurationOptionSystemTime

namespace keystore2.database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure_1.Insts.CoreOpsFunctionFnOnceTupleDurationOptionSystemTime
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open std.time

recall call_once_spec (c : SystemTime) (tupled_args : core.time.Duration)
    (nanos : SystemTime → Int) (dnanos : core.time.Duration → Nat)
    (hadd : SystemTimeCheckedAddSpec nanos dnanos) :
    call_once c tupled_args ⦃ (result : Option SystemTime) =>
      (unixNanosMin ≤ nanos c + dnanos tupled_args ∧
          nanos c + dnanos tupled_args ≤ unixNanosMax →
        ∃ t', result = some t' ∧ nanos t' = nanos c + dnanos tupled_args) ∧
      (nanos c + dnanos tupled_args < unixNanosMin ∨
          unixNanosMax < nanos c + dnanos tupled_args →
        result = none) ⦄

end keystore2.database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure_1.Insts.CoreOpsFunctionFnOnceTupleDurationOptionSystemTime

namespace keystore2.database.DateTimeError.Insts.CoreConvertFromSystemTimeError
open Aeneas Aeneas.Std Result

recall from_spec (source : std.time.SystemTimeError) :
    «from» source ⦃ (result : database.DateTimeError) =>
      result = .SystemTimeError source ⦄

end keystore2.database.DateTimeError.Insts.CoreConvertFromSystemTimeError

namespace keystore2.database.DateTimeError.Insts.CoreConvertFromTryFromIntError
open Aeneas Aeneas.Std Result

recall from_spec (source : core.num.error.TryFromIntError) :
    «from» source ⦃ (result : database.DateTimeError) =>
      ∃ e, result = .TypeConversion e ⦄

end keystore2.database.DateTimeError.Insts.CoreConvertFromTryFromIntError

namespace keystore2.database.KeyLifeCycle.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : database.KeyLifeCycle) :
    clone self ⦃ (result : database.KeyLifeCycle) =>
      result = self ⦄

end keystore2.database.KeyLifeCycle.Insts.CoreCloneClone

namespace keystore2.database.KeyLifeCycle.Insts.CoreCmpPartialEqKeyLifeCycle
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.KeyLifeCycle) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

end keystore2.database.KeyLifeCycle.Insts.CoreCmpPartialEqKeyLifeCycle

namespace keystore2.database.KeyLifeCycle.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall cmp_spec (self other : database.KeyLifeCycle) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare (keyLifeCycleRank self) (keyLifeCycleRank other) ⦄

end keystore2.database.KeyLifeCycle.Insts.CoreCmpOrd

namespace keystore2.database.KeyLifeCycle.Insts.CoreCmpPartialOrdKeyLifeCycle
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall partial_cmp_spec (self other : database.KeyLifeCycle) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare (keyLifeCycleRank self) (keyLifeCycleRank other)) ⦄

end keystore2.database.KeyLifeCycle.Insts.CoreCmpPartialOrdKeyLifeCycle

namespace keystore2.database.BlobState.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : database.BlobState) :
    clone self ⦃ (result : database.BlobState) =>
      result = self ⦄

end keystore2.database.BlobState.Insts.CoreCloneClone

namespace keystore2.database.BlobState.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result

recall default_spec :
    default ⦃ (result : database.BlobState) =>
      result = database.BlobState.Current ⦄

end keystore2.database.BlobState.Insts.CoreDefaultDefault

namespace keystore2.database.BlobState.Insts.CoreCmpPartialEqBlobState
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.BlobState) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

end keystore2.database.BlobState.Insts.CoreCmpPartialEqBlobState

namespace keystore2.database.BlobState.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall cmp_spec (self other : database.BlobState) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare (blobStateRank self) (blobStateRank other) ⦄

end keystore2.database.BlobState.Insts.CoreCmpOrd

namespace keystore2.database.BlobState.Insts.CoreCmpPartialOrdBlobState
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall partial_cmp_spec (self other : database.BlobState) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare (blobStateRank self) (blobStateRank other)) ⦄

end keystore2.database.BlobState.Insts.CoreCmpPartialOrdBlobState

namespace keystore2.database.KeyEntryLoadBits.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : database.KeyEntryLoadBits) :
    clone self ⦃ (result : database.KeyEntryLoadBits) =>
      result = self ⦄

end keystore2.database.KeyEntryLoadBits.Insts.CoreCloneClone

namespace keystore2.database.KeyEntryLoadBits.Insts.CoreCmpPartialEqKeyEntryLoadBits
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.KeyEntryLoadBits) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

end keystore2.database.KeyEntryLoadBits.Insts.CoreCmpPartialEqKeyEntryLoadBits

namespace keystore2.database.KeyEntryLoadBits.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

recall cmp_spec (self other : database.KeyEntryLoadBits) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄

end keystore2.database.KeyEntryLoadBits.Insts.CoreCmpOrd

namespace keystore2.database.KeyEntryLoadBits.Insts.CoreCmpPartialOrdKeyEntryLoadBits
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : database.KeyEntryLoadBits) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄

end keystore2.database.KeyEntryLoadBits.Insts.CoreCmpPartialOrdKeyEntryLoadBits

namespace keystore2.database.KeyEntryLoadBits
open Aeneas Aeneas.Std Result

recall load_public_spec (self : database.KeyEntryLoadBits) :
    load_public self ⦃ (result : Bool) =>
      result = true ↔ (self &&& 2#u32) ≠ 0#u32 ⦄

recall load_km_spec (self : database.KeyEntryLoadBits) :
    load_km self ⦃ (result : Bool) =>
      result = true ↔ (self &&& 1#u32) ≠ 0#u32 ⦄

end keystore2.database.KeyEntryLoadBits

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.KeyEntryLoadBits renaming load_public → loadBitsPublic
open database.KeyEntryLoadBits renaming load_km → loadBitsKm

recall key_entry_load_bits_constants :
    loadBitsPublic database.KeyEntryLoadBits.NONE = ok false ∧
    loadBitsKm database.KeyEntryLoadBits.NONE = ok false ∧
    loadBitsPublic database.KeyEntryLoadBits.KM = ok false ∧
    loadBitsKm database.KeyEntryLoadBits.KM = ok true ∧
    loadBitsPublic database.KeyEntryLoadBits.PUBLIC = ok true ∧
    loadBitsKm database.KeyEntryLoadBits.PUBLIC = ok false ∧
    loadBitsPublic database.KeyEntryLoadBits.BOTH = ok true ∧
    loadBitsKm database.KeyEntryLoadBits.BOTH = ok true

end Keystore2Verify.Database

namespace keystore2.database.KeyIdGuard
open Aeneas Aeneas.Std Result

recall id_spec (self : database.KeyIdGuard) :
    id self ⦃ (result : Std.I64) =>
      result = self ⦄

end keystore2.database.KeyIdGuard

namespace keystore2.database.KeyIdLockDb
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall try_get_spec (self : database.KeyIdLockDb) (key_id : Std.I64)
    (held : KeySetGuard → KeySet) (elems : KeySet → List Std.I64)
    (hdm : KeySetDerefMutSpec held) (hins : KeySetInsertSpec elems)
    (g : KeySetGuard) (hlock : keySetLock self.locked_keys = ok (.Ok g))
    (hsize : key_id ∉ elems (held g) → (elems (held g)).length < Std.Usize.max) :
    try_get self key_id ⦃ (result : Option database.KeyIdGuard) =>
      (key_id ∉ elems (held g) → result = some key_id) ∧
      (key_id ∈ elems (held g) → result = none) ⦄

end keystore2.database.KeyIdLockDb

namespace keystore2.database.CertificateInfo.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall default_spec (h : OptionDefaultSpec (alloc.vec.Vec Std.U8)) :
    default ⦃ (result : database.CertificateInfo) =>
      result = { cert := none, cert_chain := none } ⦄

end keystore2.database.CertificateInfo.Insts.CoreDefaultDefault

namespace keystore2.database.CertificateInfo
open Aeneas Aeneas.Std Result

recall take_cert_spec (self : database.CertificateInfo) :
    take_cert self ⦃ (result : Option (alloc.vec.Vec Std.U8) × database.CertificateInfo) =>
      result = (self.cert, { self with cert := none }) ⦄

recall take_cert_chain_spec (self : database.CertificateInfo) :
    take_cert_chain self ⦃ (result : Option (alloc.vec.Vec Std.U8) × database.CertificateInfo) =>
      result = (self.cert_chain, { self with cert_chain := none }) ⦄

end keystore2.database.CertificateInfo

namespace keystore2.database.BlobInfo
open Aeneas Aeneas.Std Result

recall new_with_superseded_spec (blob : Slice Std.U8) (metadata : database.BlobMetaData)
    (superseded_blob : Option (Slice Std.U8 × database.BlobMetaData)) :
    new_with_superseded blob metadata superseded_blob ⦃ (result : database.BlobInfo) =>
      result = { blob := blob, metadata := metadata, superseded_blob := superseded_blob } ⦄

end keystore2.database.BlobInfo

namespace keystore2.database.KeyEntry.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Database

recall default_spec (view : MetaView database.KeyMetaEntry)
    (hblob : OptionDefaultSpec (alloc.vec.Vec Std.U8 × database.BlobMetaData))
    (hcert : OptionDefaultSpec (alloc.vec.Vec Std.U8))
    (hparams : VecDefaultSpec key_parameter.KeyParameter)
    (hmap : HashMapDefaultSpec database.KeyMetaEntry view)
    (hseed : ExternalsMore.HasherSeeded) :
    default ⦃ (result : database.KeyEntry) =>
      result.id.val = 0 ∧ result.key_blob_info = none ∧ result.cert = none ∧
      result.cert_chain = none ∧ result.km_uuid.val = List.replicate 16 (0#u8) ∧
      result.parameters.val = [] ∧ (∀ k, view result.metadata.data k = none) ∧
      result.pure_cert = false ⦄

end keystore2.database.KeyEntry.Insts.CoreDefaultDefault

namespace keystore2.database.KeyEntry.impl
open Aeneas Aeneas.Std Result

recall id_spec (self : database.KeyEntry) :
    id self ⦃ (result : Std.I64) =>
      result = self.id ⦄

recall key_blob_info_spec (self : database.KeyEntry) :
    key_blob_info self ⦃ (result : Option (alloc.vec.Vec Std.U8 × database.BlobMetaData)) =>
      result = self.key_blob_info ⦄

recall cert_spec (self : database.KeyEntry) :
    cert self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      result = self.cert ⦄

recall km_uuid_spec (self : database.KeyEntry) :
    km_uuid self ⦃ (result : database.Uuid) =>
      result = self.km_uuid ⦄

recall metadata_spec (self : database.KeyEntry) :
    metadata self ⦃ (result : database.KeyMetaData) =>
      result = self.metadata ⦄

recall pure_cert_spec (self : database.KeyEntry) :
    pure_cert self ⦃ (result : Bool) =>
      result = self.pure_cert ⦄

end keystore2.database.KeyEntry.impl

namespace keystore2.database.KeyEntry
open Aeneas Aeneas.Std Result

recall take_key_blob_info_spec (self : database.KeyEntry) :
    take_key_blob_info self
      ⦃ (result : Option (alloc.vec.Vec Std.U8 × database.BlobMetaData) × database.KeyEntry) =>
      result = (self.key_blob_info, { self with key_blob_info := none }) ⦄

recall take_cert_spec (self : database.KeyEntry) :
    take_cert self ⦃ (result : Option (alloc.vec.Vec Std.U8) × database.KeyEntry) =>
      result = (self.cert, { self with cert := none }) ⦄

recall take_cert_chain_spec (self : database.KeyEntry) :
    take_cert_chain self ⦃ (result : Option (alloc.vec.Vec Std.U8) × database.KeyEntry) =>
      result = (self.cert_chain, { self with cert_chain := none }) ⦄

recall into_key_parameters_spec (self : database.KeyEntry) :
    into_key_parameters self ⦃ (result : alloc.vec.Vec key_parameter.KeyParameter) =>
      result = self.parameters ⦄

recall is_attested_spec (self : database.KeyEntry) :
    is_attested self ⦃ (result : Bool) =>
      result = self.cert_chain.isSome ⦄

end keystore2.database.KeyEntry

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.KeyEntry.Insts
open CoreDefaultDefault renaming default → keyEntryDefault
open CoreCmpPartialEqKeyEntry renaming eq → keyEntryEq
open database.BlobMetaData.Insts renaming CoreCmpPartialEqBlobMetaData → blobMetaDataEq
open database.KeyMetaData.Insts renaming CoreCmpPartialEqKeyMetaData.eq → keyMetaDataEq

recall key_entry_default_seed_panics
    (hblob : OptionDefaultSpec (alloc.vec.Vec Std.U8 × database.BlobMetaData))
    (hcert : OptionDefaultSpec (alloc.vec.Vec Std.U8))
    (hparams : VecDefaultSpec key_parameter.KeyParameter)
    (hmap : MetaMapSeedPanicSpec database.KeyMetaEntry)
    (hseed : std.hash.random.RandomState.Insts.CoreDefaultDefault.default = fail .panic) :
    keyEntryDefault = fail .panic

recall key_entry_eq_id_pure (a b : database.KeyEntry) :
    (a.id ≠ b.id → keyEntryEq a b = ok false) ∧
    (a.id = b.id → a.pure_cert ≠ b.pure_cert → keyEntryEq a b = ok false)

recall key_entry_eq_blob (a b : database.KeyEntry) (hid : a.id = b.id)
    (hpure : a.pure_cert = b.pure_cert)
    (hbi : blobInfoEq a.key_blob_info b.key_blob_info = ok false) :
    keyEntryEq a b ⦃ (result : Bool) =>
      result = false ⦄

recall key_entry_eq_blob_absent (a b : database.KeyEntry) (hid : a.id = b.id)
    (hpure : a.pure_cert = b.pure_cert)
    (hopt : OptionEqSpec (Pair.Insts.CoreCmpPartialEqPair
      (core.cmp.PartialEqVec core.cmp.PartialEqU8) blobMetaDataEq)) :
    (a.key_blob_info.isSome ≠ b.key_blob_info.isSome → keyEntryEq a b = ok false) ∧
    (a.key_blob_info = none → b.key_blob_info = none →
      blobInfoEq a.key_blob_info b.key_blob_info = ok true)

recall key_entry_eq_certs (a b : database.KeyEntry) (hid : a.id = b.id)
    (hpure : a.pure_cert = b.pure_cert)
    (hkb : blobInfoEq a.key_blob_info b.key_blob_info = ok true)
    (hopt : OptionEqSpec (core.cmp.PartialEqVec core.cmp.PartialEqU8)) :
    (a.cert ≠ b.cert → keyEntryEq a b = ok false) ∧
    (a.cert = b.cert → a.cert_chain ≠ b.cert_chain → keyEntryEq a b = ok false) ∧
    (a.cert = b.cert → a.cert_chain = b.cert_chain → a.km_uuid ≠ b.km_uuid →
      keyEntryEq a b = ok false)

recall key_entry_eq_parameters (a b : database.KeyEntry) (hid : a.id = b.id)
    (hpure : a.pure_cert = b.pure_cert)
    (hkb : blobInfoEq a.key_blob_info b.key_blob_info = ok true)
    (hopt : OptionEqSpec (core.cmp.PartialEqVec core.cmp.PartialEqU8))
    (hcert : a.cert = b.cert) (hchain : a.cert_chain = b.cert_chain)
    (huuid : a.km_uuid = b.km_uuid)
    (hkp : keyParametersEq a.parameters b.parameters = ok false) :
    keyEntryEq a b ⦃ (result : Bool) =>
      result = false ⦄

recall key_entry_eq_metadata (a b : database.KeyEntry) (hid : a.id = b.id)
    (hpure : a.pure_cert = b.pure_cert)
    (hkb : blobInfoEq a.key_blob_info b.key_blob_info = ok true)
    (hopt : OptionEqSpec (core.cmp.PartialEqVec core.cmp.PartialEqU8))
    (hcert : a.cert = b.cert) (hchain : a.cert_chain = b.cert_chain)
    (huuid : a.km_uuid = b.km_uuid)
    (hp : keyParametersEq a.parameters b.parameters = ok true)
    (m : Bool) (hm : keyMetaDataEq a.metadata b.metadata = ok m) :
    keyEntryEq a b ⦃ (result : Bool) =>
      result = m ⦄

recall key_entry_eq (viewK : MetaView database.KeyMetaEntry)
    (viewB : MetaView database.BlobMetaEntry)
    (hk : HashMapEqSpec viewK database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry)
    (hb : HashMapEqSpec viewB database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry)
    (hpair : ExternalsMore.BlobInfoPairEqSpec)
    (hoptB : OptionEqSpec (Pair.Insts.CoreCmpPartialEqPair
      (core.cmp.PartialEqVec core.cmp.PartialEqU8) blobMetaDataEq))
    (hoptC : OptionEqSpec (core.cmp.PartialEqVec core.cmp.PartialEqU8))
    (hkp : ∀ x y : key_parameter.KeyParameter, ∃ r,
      key_parameter.KeyParameter.Insts.CoreCmpPartialEqKeyParameter.eq x y = ok r ∧
        (r = true ↔ x = y))
    (a b : database.KeyEntry) :
    keyEntryEq a b ⦃ (result : Bool) =>
      result = true ↔ a.id = b.id ∧ a.pure_cert = b.pure_cert ∧
        blobInfoEqv viewB a.key_blob_info b.key_blob_info ∧ a.cert = b.cert ∧
        a.cert_chain = b.cert_chain ∧ a.km_uuid = b.km_uuid ∧ a.parameters = b.parameters ∧
        metaEqv viewK a.metadata.data b.metadata.data ⦄

end Keystore2Verify.Database

namespace keystore2.database.SubComponentType.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : database.SubComponentType) :
    clone self ⦃ (result : database.SubComponentType) =>
      result = self ⦄

end keystore2.database.SubComponentType.Insts.CoreCloneClone

namespace keystore2.database.SubComponentType.Insts.CoreCmpPartialEqSubComponentType
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.SubComponentType) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

end keystore2.database.SubComponentType.Insts.CoreCmpPartialEqSubComponentType

namespace keystore2.database.SubComponentType.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

recall cmp_spec (self other : database.SubComponentType) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄

end keystore2.database.SubComponentType.Insts.CoreCmpOrd

namespace keystore2.database.SubComponentType.Insts.CoreCmpPartialOrdSubComponentType
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : database.SubComponentType) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄

end keystore2.database.SubComponentType.Insts.CoreCmpPartialOrdSubComponentType

namespace keystore2.core.result.ResultTError.Insts.Keystore2DatabaseDoGc
open Aeneas Aeneas.Std Result
open Keystore2Verify.Externals

recall do_gc_spec {T : Type} (self : core.result.Result T anyhow.Error) (need_gc : Bool)
    (root : anyhow.Error → ErrRoot) :
    do_gc self need_gc ⦃ (result : core.result.Result (Bool × T) anyhow.Error) =>
      match result with
      | .Ok p => self = .Ok p.2 ∧ p.1 = need_gc
      | .Err e => ∃ e', self = .Err e' ∧ root e = root e' ⦄

recall no_gc_spec {T : Type} (self : core.result.Result T anyhow.Error)
    (root : anyhow.Error → ErrRoot) :
    no_gc self ⦃ (result : core.result.Result (Bool × T) anyhow.Error) =>
      match result with
      | .Ok p => self = .Ok p.2 ∧ p.1 = false
      | .Err e => ∃ e', self = .Err e' ∧ root e = root e' ⦄

recall need_gc_spec {T : Type} (self : core.result.Result T anyhow.Error)
    (root : anyhow.Error → ErrRoot) :
    need_gc self ⦃ (result : core.result.Result (Bool × T) anyhow.Error) =>
      match result with
      | .Ok p => self = .Ok p.2 ∧ p.1 = true
      | .Err e => ∃ e', self = .Err e' ∧ root e = root e' ⦄

end keystore2.core.result.ResultTError.Insts.Keystore2DatabaseDoGc

namespace keystore2.database.BootTime.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : database.BootTime) :
    clone self ⦃ (result : database.BootTime) =>
      result = self ⦄

end keystore2.database.BootTime.Insts.CoreCloneClone

namespace keystore2.database.BootTime.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result

recall default_spec :
    default ⦃ (result : database.BootTime) =>
      result = 0#i64 ⦄

end keystore2.database.BootTime.Insts.CoreDefaultDefault

namespace keystore2.database.BootTime.Insts.CoreCmpPartialEqBootTime
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.BootTime) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

end keystore2.database.BootTime.Insts.CoreCmpPartialEqBootTime

namespace keystore2.database.BootTime.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

recall cmp_spec (self other : database.BootTime) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄

end keystore2.database.BootTime.Insts.CoreCmpOrd

namespace keystore2.database.BootTime.Insts.CoreCmpPartialOrdBootTime
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : database.BootTime) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄

end keystore2.database.BootTime.Insts.CoreCmpPartialOrdBootTime

namespace keystore2.database.BootTime
open Aeneas Aeneas.Std Result

recall now_spec (t : Std.I64) (h : utils.get_current_time_in_milliseconds = ok t) :
    now ⦃ (result : database.BootTime) =>
      result = t ⦄

recall milliseconds_spec (self : database.BootTime) :
    milliseconds self ⦃ (result : Std.I64) =>
      result = self ⦄

recall seconds_spec (self : database.BootTime) :
    seconds self ⦃ (result : Std.I64) =>
      result.val = Int.tdiv self.val 1000 ⦄

recall checked_sub_spec (self other : database.BootTime) :
    checked_sub self other ⦃ (result : Option database.BootTime) =>
      (Std.I64.min ≤ self.val - other.val ∧ self.val - other.val ≤ Std.I64.max →
        ∃ r, result = some r ∧ r.val = self.val - other.val) ∧
      (self.val - other.val < Std.I64.min ∨ Std.I64.max < self.val - other.val →
        result = none) ⦄

end keystore2.database.BootTime

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.BootTime renaming now → bootTimeNow

recall boot_time_now_clock (t : Std.I64) (clock : BootClockRead)
    (hsample : bootClockObservation = clock)
    (h : BootClockAssumption clock utils.get_current_time_in_milliseconds)
    (returned : bootTimeNow = ok t) :
    ∃ success : clock.status.val = 0, bootClockMillis clock success = ok t

end Keystore2Verify.Database

namespace keystore2.database.AuthTokenEntry.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database Keystore2Verify.Externals

recall clone_spec (self : database.AuthTokenEntry) (h : HardwareAuthTokenCloneSpec) :
    clone self ⦃ (result : database.AuthTokenEntry) =>
      result = self ⦄

end keystore2.database.AuthTokenEntry.Insts.CoreCloneClone

namespace keystore2.database.AuthTokenEntry.satisfies.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SecureUserIdBool
open Aeneas Aeneas.Std Result

recall call_once_spec (c : database.AuthTokenEntry.satisfies.closure)
    (sui : utils.SecureUserId) :
    call_once c sui ⦃ (result : Bool) =>
      result = decide ((sui = c.1.auth_token.userId ∨ sui = c.1.auth_token.authenticatorId) ∧
        (c.2 &&& c.1.auth_token.authenticatorType) ≠ 0#i32) ⦄

end keystore2.database.AuthTokenEntry.satisfies.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SecureUserIdBool

namespace keystore2.database.AuthTokenEntry
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database Keystore2Verify.Externals
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open satisfies.closure.Insts
  renaming CoreOpsFunctionFnMutTupleShared0SecureUserIdBool → satisfiesFnMut

recall satisfies_spec (self : database.AuthTokenEntry) (user_sids : Slice utils.SecureUserId)
    (auth_type : HardwareAuthenticatorType.HardwareAuthenticatorType)
    (h : IterAnySpec satisfiesFnMut) :
    satisfies self user_sids auth_type ⦃ (result : Bool) =>
      result = true ↔ ∃ sid ∈ user_sids.val,
        (sid = self.auth_token.userId ∨ sid = self.auth_token.authenticatorId) ∧
        (auth_type &&& self.auth_token.authenticatorType) ≠ 0#i32 ⦄

recall take_auth_token_spec (self : database.AuthTokenEntry) :
    take_auth_token self ⦃ (result : HardwareAuthToken.HardwareAuthToken) =>
      result = self.auth_token ⦄

recall challenge_spec (self : database.AuthTokenEntry) :
    challenge self ⦃ (result : utils.Challenge) =>
      result = self.auth_token.challenge ⦄

end keystore2.database.AuthTokenEntry

namespace keystore2.database.AuthTokenEntry.impl
open Aeneas Aeneas.Std Result
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

recall auth_token_spec (self : database.AuthTokenEntry) :
    auth_token self ⦃ (result : HardwareAuthToken.HardwareAuthToken) =>
      result = self.auth_token ⦄

recall time_received_spec (self : database.AuthTokenEntry) :
    time_received self ⦃ (result : database.BootTime) =>
      result = self.time_received ⦄

end keystore2.database.AuthTokenEntry.impl
