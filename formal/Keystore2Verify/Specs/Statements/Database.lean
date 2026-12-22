/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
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
import Keystore2Verify.Specs.OpenIntent.Database

/-!
# Exported statements for `Database`

The statements of `Proofs/Database/`, restated with `recall`.
-/

namespace keystore2.database.TransactionBehavior.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : database.TransactionBehavior) :
    clone self ⦃ (result : database.TransactionBehavior) =>
      result = self ⦄

/-- info: 'keystore2.database.TransactionBehavior.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.database.TransactionBehavior.Insts.CoreCloneClone

namespace keystore2.rusqlite.transaction.TransactionBehavior.Insts
namespace CoreConvertFromTransactionBehavior
open Aeneas Aeneas.Std Result

recall from_spec (val : database.TransactionBehavior) :
    «from» val ⦃ (result : rusqlite.transaction.TransactionBehavior) =>
      (val = .Deferred → result = .Deferred) ∧
      (∀ s, val = .Immediate s → result = .Immediate) ⦄

/-- info: 'keystore2.rusqlite.transaction.TransactionBehavior.Insts.CoreConvertFromTransactionBehavior.from_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms from_spec

end CoreConvertFromTransactionBehavior
end keystore2.rusqlite.transaction.TransactionBehavior.Insts

namespace keystore2.database.KeyMetaEntry
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Database Keystore2Verify.Externals

recall db_tag_spec (self : database.KeyMetaEntry) :
    db_tag self ⦃ (result : Std.I64) =>
      result.val = keyMetaEntryRank self ⦄

/-- info: 'keystore2.database.KeyMetaEntry.db_tag_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms db_tag_spec

recall new_from_sql_spec (db_tag : Std.I64) (data : database.utils.SqlField)
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (walksSql : rusqlite.error.Error → Prop)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames)
    (hread : KeyMetaRowReadContract cell vref fsk colName walksSql rootSql db_tag data)
    (hctx : KeyMetaContextContract cell vref walksSql rootSql root db_tag data)
    (hfmt : KeyMetaFormatContract cell vref root db_tag data)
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

/-- info: 'keystore2.database.KeyMetaEntry.new_from_sql_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 alloc.fmt.format,
 anyhow.__private.must_use,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 Usize.Insts.RusqliteRowRowIndex.idx,
 anyhow.kind.Adhoc.new,
 core.fmt.Arguments.from_str_nonconst,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value_ref.ValueRef,
 DateTime.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.with_context,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms new_from_sql_spec

end keystore2.database.KeyMetaEntry

namespace keystore2.database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.KeyMetaEntry) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

/-- info: 'keystore2.database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry

namespace keystore2.database.KeyMetaEntry.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall cmp_spec (self other : database.KeyMetaEntry)
    (h : keyMetaEntryRank self = keyMetaEntryRank other → 2 ≤ keyMetaEntryRank self →
      VecU8CmpSpec) :
    cmp self other ⦃ (result : Ordering) =>
      result = keyMetaEntryCmp self other ⦄

/-- info: 'keystore2.database.KeyMetaEntry.Insts.CoreCmpOrd.cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.vec.Vec.Insts.CoreCmpOrd.cmp] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_spec

end keystore2.database.KeyMetaEntry.Insts.CoreCmpOrd

namespace keystore2.database.KeyMetaEntry.Insts.CoreCmpPartialOrdKeyMetaEntry
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall partial_cmp_spec (self other : database.KeyMetaEntry)
    (h : keyMetaEntryRank self = keyMetaEntryRank other → 2 ≤ keyMetaEntryRank self →
      VecU8CmpSpec) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (keyMetaEntryCmp self other) ⦄

/-- info: 'keystore2.database.KeyMetaEntry.Insts.CoreCmpPartialOrdKeyMetaEntry.partial_cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 alloc.vec.Vec.Insts.CoreCmpOrd.cmp] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_cmp_spec

end keystore2.database.KeyMetaEntry.Insts.CoreCmpPartialOrdKeyMetaEntry

namespace keystore2.database.KeyMetaData.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Database

recall default_spec (view : MetaView database.KeyMetaEntry)
    (hdef : HashMapDefaultSpec database.KeyMetaEntry view)
    (hseed : ExternalsMore.HasherSeeded) :
    default ⦃ (result : database.KeyMetaData) =>
      ∀ k, view result.data k = none ⦄

/-- info: 'keystore2.database.KeyMetaData.Insts.CoreDefaultDefault.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.hash.random.RandomState.Insts.CoreDefaultDefault.default,
 std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms default_spec

end keystore2.database.KeyMetaData.Insts.CoreDefaultDefault

namespace keystore2.database.KeyMetaData.Insts.CoreCmpPartialEqKeyMetaData
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall eq_spec (self other : database.KeyMetaData) (view : MetaView database.KeyMetaEntry)
    (heq : HashMapEqSpec view database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ ∀ k, (view self.data k = none ∧ view other.data k = none) ∨
        ∃ x y, view self.data k = some x ∧ view other.data k = some y ∧ x = y ⦄

/-- info: 'keystore2.database.KeyMetaData.Insts.CoreCmpPartialEqKeyMetaData.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher,
 std.collections.hash.map.HashMap.Insts.CoreCmpPartialEqHashMap.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.database.KeyMetaData.Insts.CoreCmpPartialEqKeyMetaData

namespace keystore2.database.KeyMetaData
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall add_spec (self : database.KeyMetaData) (entry : database.KeyMetaEntry)
    (view : MetaView database.KeyMetaEntry) (hins : HashMapInsertSpec view) :
    add self entry ⦃ (result : database.KeyMetaData) =>
      ∃ t, database.KeyMetaEntry.db_tag entry = ok t ∧ view result.data t = some entry ∧
        ∀ j, j ≠ t → view result.data j = view self.data j ⦄

/-- info: 'keystore2.database.KeyMetaData.add_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms add_spec

recall creation_date_spec (self : database.KeyMetaData)
    (view : MetaView database.KeyMetaEntry) (hget : HashMapGetSpec view) :
    creation_date self ⦃ (result : Option database.DateTime) =>
      ∀ v, result = some v ↔ view self.data 0#i64 = some (.CreationDate v) ⦄

/-- info: 'keystore2.database.KeyMetaData.creation_date_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms creation_date_spec

recall attestation_expiration_date_spec (self : database.KeyMetaData)
    (view : MetaView database.KeyMetaEntry) (hget : HashMapGetSpec view) :
    attestation_expiration_date self ⦃ (result : Option database.DateTime) =>
      ∀ v, result = some v ↔
        view self.data 1#i64 = some (.AttestationExpirationDate v) ⦄

/-- info: 'keystore2.database.KeyMetaData.attestation_expiration_date_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms attestation_expiration_date_spec

recall attestation_maced_public_key_spec (self : database.KeyMetaData)
    (view : MetaView database.KeyMetaEntry) (hget : HashMapGetSpec view) :
    attestation_maced_public_key self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔
        view self.data 2#i64 = some (.AttestationMacedPublicKey v) ⦄

/-- info: 'keystore2.database.KeyMetaData.attestation_maced_public_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms attestation_maced_public_key_spec

recall attestation_raw_pub_key_spec (self : database.KeyMetaData)
    (view : MetaView database.KeyMetaEntry) (hget : HashMapGetSpec view) :
    attestation_raw_pub_key self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 3#i64 = some (.AttestationRawPubKey v) ⦄

/-- info: 'keystore2.database.KeyMetaData.attestation_raw_pub_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms attestation_raw_pub_key_spec

recall sec1_public_key_spec (self : database.KeyMetaData)
    (view : MetaView database.KeyMetaEntry) (hget : HashMapGetSpec view) :
    sec1_public_key self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 4#i64 = some (.Sec1PublicKey v) ⦄

/-- info: 'keystore2.database.KeyMetaData.sec1_public_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms sec1_public_key_spec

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

/-- info: 'Keystore2Verify.Database.key_meta_data_default_seed_panics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.hash.random.RandomState.Insts.CoreDefaultDefault.default,
 std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms key_meta_data_default_seed_panics

end Keystore2Verify.Database

namespace keystore2.database.BlobMetaEntry
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Database Keystore2Verify.Externals

recall db_tag_spec (self : database.BlobMetaEntry) :
    db_tag self ⦃ (result : Std.I64) =>
      result.val = blobMetaEntryRank self ⦄

/-- info: 'keystore2.database.BlobMetaEntry.db_tag_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms db_tag_spec

recall new_from_sql_spec (db_tag : Std.I64) (data : database.utils.SqlField)
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (walksSql : rusqlite.error.Error → Prop)
    (cell : ExternalsMore.RowCells)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (colName : ExternalsMore.ColNames)
    (hread : BlobMetaRowReadContract cell vref fsk colName walksSql rootSql db_tag data)
    (hctx : BlobMetaContextContract cell vref walksSql rootSql root db_tag data)
    (hfmt : BlobMetaFormatContract cell vref root db_tag data)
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

/-- info: 'keystore2.database.BlobMetaEntry.new_from_sql_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode,
 alloc.fmt.format,
 anyhow.__private.must_use,
 rusqlite.error.Error,
 rusqlite.row.Row,
 rusqlite.statement.Statement,
 I32.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 Usize.Insts.RusqliteRowRowIndex.idx,
 anyhow.kind.Adhoc.new,
 core.fmt.Arguments.from_str_nonconst,
 rusqlite.row.Row.get,
 rusqlite.types.from_sql.FromSqlError,
 rusqlite.types.value_ref.ValueRef,
 EncryptedBy.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 Uuid.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 alloc.string.String.Insts.CoreFmtDebug.fmt,
 alloc.string.String.Insts.CoreFmtDisplay.fmt,
 alloc.vec.VecU8.Insts.RusqliteTypesFrom_sqlFromSql.column_result,
 anyhow.context.ext.StdError.Blanket.ext_context,
 core.result.Result.Insts.AnyhowContext.with_context,
 rusqlite.error.Error.Insts.CoreFmtDebug.fmt,
 rusqlite.error.Error.Insts.CoreFmtDisplay.fmt] -/
#guard_msgs (whitespace := lax) in
#print axioms new_from_sql_spec

end keystore2.database.BlobMetaEntry

namespace keystore2.database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.BlobMetaEntry) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

/-- info: 'keystore2.database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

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

/-- info: 'keystore2.database.BlobMetaEntry.Insts.CoreCmpOrd.cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Array.Insts.CoreCmpOrd.cmp,
 alloc.vec.Vec.Insts.CoreCmpOrd.cmp] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_spec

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

/-- info: 'keystore2.database.BlobMetaEntry.Insts.CoreCmpPartialOrdBlobMetaEntry.partial_cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Array.Insts.CoreCmpOrd.cmp,
 alloc.vec.Vec.Insts.CoreCmpOrd.cmp] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_cmp_spec

end keystore2.database.BlobMetaEntry.Insts.CoreCmpPartialOrdBlobMetaEntry

namespace keystore2.database.BlobMetaData.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Database

recall default_spec (view : MetaView database.BlobMetaEntry)
    (hdef : HashMapDefaultSpec database.BlobMetaEntry view)
    (hseed : ExternalsMore.HasherSeeded) :
    default ⦃ (result : database.BlobMetaData) =>
      ∀ k, view result.data k = none ⦄

/-- info: 'keystore2.database.BlobMetaData.Insts.CoreDefaultDefault.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.hash.random.RandomState.Insts.CoreDefaultDefault.default,
 std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms default_spec

end keystore2.database.BlobMetaData.Insts.CoreDefaultDefault

namespace keystore2.database.BlobMetaData.Insts.CoreCmpPartialEqBlobMetaData
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall eq_spec (self other : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (heq : HashMapEqSpec view database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ ∀ k, (view self.data k = none ∧ view other.data k = none) ∨
        ∃ x y, view self.data k = some x ∧ view other.data k = some y ∧ x = y ⦄

/-- info: 'keystore2.database.BlobMetaData.Insts.CoreCmpPartialEqBlobMetaData.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher,
 std.collections.hash.map.HashMap.Insts.CoreCmpPartialEqHashMap.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.database.BlobMetaData.Insts.CoreCmpPartialEqBlobMetaData

namespace keystore2.database.BlobMetaData
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall add_spec (self : database.BlobMetaData) (entry : database.BlobMetaEntry)
    (view : MetaView database.BlobMetaEntry) (hins : HashMapInsertSpec view) :
    add self entry ⦃ (result : database.BlobMetaData) =>
      ∃ t, database.BlobMetaEntry.db_tag entry = ok t ∧ view result.data t = some entry ∧
        ∀ j, j ≠ t → view result.data j = view self.data j ⦄

/-- info: 'keystore2.database.BlobMetaData.add_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.insert,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms add_spec

recall encrypted_by_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    encrypted_by self ⦃ (result : Option database.EncryptedBy) =>
      ∀ v, result = some v ↔ view self.data 0#i64 = some (.EncryptedBy v) ⦄

/-- info: 'keystore2.database.BlobMetaData.encrypted_by_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms encrypted_by_spec

recall salt_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    salt self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 1#i64 = some (.Salt v) ⦄

/-- info: 'keystore2.database.BlobMetaData.salt_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms salt_spec

recall iv_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    iv self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 2#i64 = some (.Iv v) ⦄

/-- info: 'keystore2.database.BlobMetaData.iv_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms iv_spec

recall aead_tag_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    aead_tag self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 3#i64 = some (.AeadTag v) ⦄

/-- info: 'keystore2.database.BlobMetaData.aead_tag_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms aead_tag_spec

recall km_uuid_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    km_uuid self ⦃ (result : Option database.Uuid) =>
      ∀ v, result = some v ↔ view self.data 4#i64 = some (.KmUuid v) ⦄

/-- info: 'keystore2.database.BlobMetaData.km_uuid_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms km_uuid_spec

recall public_key_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    public_key self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      ∀ v, result = some v ↔ view self.data 5#i64 = some (.PublicKey v) ⦄

/-- info: 'keystore2.database.BlobMetaData.public_key_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms public_key_spec

recall max_boot_level_spec (self : database.BlobMetaData) (view : MetaView database.BlobMetaEntry)
    (hget : HashMapGetSpec view) :
    max_boot_level self ⦃ (result : Option Std.I32) =>
      ∀ v, result = some v ↔ view self.data 6#i64 = some (.MaxBootLevel v) ⦄

/-- info: 'keystore2.database.BlobMetaData.max_boot_level_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.collections.hash.map.HashMap.get,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher] -/
#guard_msgs (whitespace := lax) in
#print axioms max_boot_level_spec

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

/-- info: 'Keystore2Verify.Database.blob_meta_data_default_seed_panics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 std.hash.random.RandomState.Insts.CoreDefaultDefault.default,
 std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms blob_meta_data_default_seed_panics

end Keystore2Verify.Database

namespace keystore2.database.KeyType.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : database.KeyType) :
    clone self ⦃ (result : database.KeyType) =>
      result = self ⦄

/-- info: 'keystore2.database.KeyType.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.database.KeyType.Insts.CoreCloneClone

namespace keystore2.database.KeyType.Insts.CoreCmpPartialEqKeyType
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.KeyType) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

/-- info: 'keystore2.database.KeyType.Insts.CoreCmpPartialEqKeyType.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.database.KeyType.Insts.CoreCmpPartialEqKeyType

namespace keystore2.database.KeyType.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall cmp_spec (self other : database.KeyType) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare (keyTypeRank self) (keyTypeRank other) ⦄

/-- info: 'keystore2.database.KeyType.Insts.CoreCmpOrd.cmp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_spec

end keystore2.database.KeyType.Insts.CoreCmpOrd

namespace keystore2.database.KeyType.Insts.CoreCmpPartialOrdKeyType
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall partial_cmp_spec (self other : database.KeyType) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare (keyTypeRank self) (keyTypeRank other)) ⦄

/-- info: 'keystore2.database.KeyType.Insts.CoreCmpPartialOrdKeyType.partial_cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_cmp_spec

end keystore2.database.KeyType.Insts.CoreCmpPartialOrdKeyType

namespace keystore2.database.Uuid.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : database.Uuid) :
    clone self ⦃ (result : database.Uuid) =>
      result = self ⦄

/-- info: 'keystore2.database.Uuid.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.database.Uuid.Insts.CoreCloneClone

namespace keystore2.database.Uuid.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result

recall default_spec :
    default ⦃ (result : database.Uuid) =>
      result.val = List.replicate 16 (0#u8) ⦄

/-- info: 'keystore2.database.Uuid.Insts.CoreDefaultDefault.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms default_spec

end keystore2.database.Uuid.Insts.CoreDefaultDefault

namespace keystore2.database.Uuid.Insts.CoreCmpPartialEqUuid
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.Uuid) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

/-- info: 'keystore2.database.Uuid.Insts.CoreCmpPartialEqUuid.eq_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.database.Uuid.Insts.CoreCmpPartialEqUuid

namespace keystore2.database.Uuid.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall cmp_spec (self other : database.Uuid) (h : ArrayU8Cmp16Spec) :
    cmp self other ⦃ (result : Ordering) =>
      result = lexCmp self.val other.val ⦄

/-- info: 'keystore2.database.Uuid.Insts.CoreCmpOrd.cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Array.Insts.CoreCmpOrd.cmp] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_spec

end keystore2.database.Uuid.Insts.CoreCmpOrd

namespace keystore2.database.Uuid.Insts.CoreCmpPartialOrdUuid
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall partial_cmp_spec (self other : database.Uuid) (h : ArrayU8Cmp16Spec) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (lexCmp self.val other.val) ⦄

/-- info: 'keystore2.database.Uuid.Insts.CoreCmpPartialOrdUuid.partial_cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 Array.Insts.CoreCmpOrd.cmp] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_cmp_spec

end keystore2.database.Uuid.Insts.CoreCmpPartialOrdUuid

namespace keystore2.database.Uuid.Insts.CoreOpsDerefDerefArrayU816
open Aeneas Aeneas.Std Result

recall deref_spec (self : database.Uuid) :
    deref self ⦃ (result : Std.Array Std.U8 16#usize) =>
      result = self ⦄

/-- info: 'keystore2.database.Uuid.Insts.CoreOpsDerefDerefArrayU816.deref_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms deref_spec

end keystore2.database.Uuid.Insts.CoreOpsDerefDerefArrayU816

namespace keystore2.database.Uuid.Insts.CoreConvertFromSecurityLevel
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

recall from_spec (sec_level : SecurityLevel.SecurityLevel) :
    «from» sec_level ⦃ (result : database.Uuid) =>
      result.val.length = 16 ∧
      (beNat result.val : Int) = sec_level.val % 2 ^ 128 ⦄

/-- info: 'keystore2.database.Uuid.Insts.CoreConvertFromSecurityLevel.from_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms from_spec

end keystore2.database.Uuid.Insts.CoreConvertFromSecurityLevel

namespace keystore2.database.EncryptedBy.Insts.CoreCmpPartialEqEncryptedBy
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.EncryptedBy) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

/-- info: 'keystore2.database.EncryptedBy.Insts.CoreCmpPartialEqEncryptedBy.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.database.EncryptedBy.Insts.CoreCmpPartialEqEncryptedBy

namespace keystore2.database.EncryptedBy.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall cmp_spec (self other : database.EncryptedBy) :
    cmp self other ⦃ (result : Ordering) =>
      result = encryptedByCmp self other ⦄

/-- info: 'keystore2.database.EncryptedBy.Insts.CoreCmpOrd.cmp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_spec

end keystore2.database.EncryptedBy.Insts.CoreCmpOrd

namespace keystore2.database.EncryptedBy.Insts.CoreCmpPartialOrdEncryptedBy
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall partial_cmp_spec (self other : database.EncryptedBy) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (encryptedByCmp self other) ⦄

/-- info: 'keystore2.database.EncryptedBy.Insts.CoreCmpPartialOrdEncryptedBy.partial_cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_cmp_spec

end keystore2.database.EncryptedBy.Insts.CoreCmpPartialOrdEncryptedBy

namespace keystore2.database.DateTime.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : database.DateTime) :
    clone self ⦃ (result : database.DateTime) =>
      result = self ⦄

/-- info: 'keystore2.database.DateTime.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.database.DateTime.Insts.CoreCloneClone

namespace keystore2.database.DateTime.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result

recall default_spec :
    default ⦃ (result : database.DateTime) =>
      result = 0#i64 ⦄

/-- info: 'keystore2.database.DateTime.Insts.CoreDefaultDefault.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms default_spec

end keystore2.database.DateTime.Insts.CoreDefaultDefault

namespace keystore2.database.DateTime.Insts.CoreCmpPartialEqDateTime
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.DateTime) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

/-- info: 'keystore2.database.DateTime.Insts.CoreCmpPartialEqDateTime.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.database.DateTime.Insts.CoreCmpPartialEqDateTime

namespace keystore2.database.DateTime.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

recall cmp_spec (self other : database.DateTime) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄

/-- info: 'keystore2.database.DateTime.Insts.CoreCmpOrd.cmp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_spec

end keystore2.database.DateTime.Insts.CoreCmpOrd

namespace keystore2.database.DateTime.Insts.CoreCmpPartialOrdDateTime
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : database.DateTime) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄

/-- info: 'keystore2.database.DateTime.Insts.CoreCmpPartialOrdDateTime.partial_cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_cmp_spec

end keystore2.database.DateTime.Insts.CoreCmpPartialOrdDateTime

namespace keystore2.database.DateTime
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database
open std.time

recall from_millis_epoch_spec (millis : Std.I64) :
    from_millis_epoch millis ⦃ (result : database.DateTime) =>
      result = millis ⦄

/-- info: 'keystore2.database.DateTime.from_millis_epoch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms from_millis_epoch_spec

recall to_millis_epoch_spec (self : database.DateTime) :
    to_millis_epoch self ⦃ (result : Std.I64) =>
      result = self ⦄

/-- info: 'keystore2.database.DateTime.to_millis_epoch_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms to_millis_epoch_spec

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

/-- info: 'keystore2.database.DateTime.now_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.time.Duration,
 SystemTime,
 SystemTimeError,
 I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
 core.time.Duration.as_millis,
 SystemTime.UNIX_EPOCH,
 SystemTime.duration_since,
 SystemTime.now] -/
#guard_msgs (whitespace := lax) in
#print axioms now_spec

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

/-- info: 'keystore2.database.DateTime.Insts.CoreConvertTryFromSystemTimeDateTimeError.try_from_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.time.Duration,
 SystemTime,
 SystemTimeError,
 I64.Insts.CoreConvertTryFromU128TryFromIntError.try_from,
 core.time.Duration.as_millis,
 SystemTime.UNIX_EPOCH,
 SystemTime.duration_since] -/
#guard_msgs (whitespace := lax) in
#print axioms try_from_spec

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

/-- info: 'keystore2.database.DateTime.Insts.CoreConvertTryIntoSystemTimeDateTimeError.try_into_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.time.Duration,
 std.path.PathBuf,
 SystemTime,
 SystemTimeError,
 U64.Insts.CoreConvertTryFromI64TryFromIntError.try_from,
 core.option.Option.and_then,
 core.time.Duration.checked_sub,
 core.time.Duration.from_millis,
 SystemTime.UNIX_EPOCH,
 SystemTime.checked_add,
 SystemTime.checked_sub,
 SystemTime.duration_since,
 SystemTime.now,
 core.time.Duration.Insts.CoreCmpPartialEqDuration.eq,
 core.time.Duration.Insts.CoreCmpPartialOrdDuration.partial_cmp] -/
#guard_msgs (whitespace := lax) in
#print axioms try_into_spec

end keystore2.database.DateTime.Insts.CoreConvertTryIntoSystemTimeDateTimeError

namespace keystore2.database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure.Insts
namespace CoreOpsFunctionFnOnceTupleDurationOptionSystemTime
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

/-- info: 'keystore2.database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure.Insts.CoreOpsFunctionFnOnceTupleDurationOptionSystemTime.call_once_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.time.Duration,
 SystemTime,
 SystemTime.checked_sub] -/
#guard_msgs (whitespace := lax) in
#print axioms call_once_spec

end CoreOpsFunctionFnOnceTupleDurationOptionSystemTime
end keystore2.database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure.Insts

namespace keystore2.database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure_1.Insts
namespace CoreOpsFunctionFnOnceTupleDurationOptionSystemTime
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

/-- info: 'keystore2.database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure_1.Insts.CoreOpsFunctionFnOnceTupleDurationOptionSystemTime.call_once_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.time.Duration,
 SystemTime,
 SystemTime.checked_add] -/
#guard_msgs (whitespace := lax) in
#print axioms call_once_spec

end CoreOpsFunctionFnOnceTupleDurationOptionSystemTime
end keystore2.database.TryIntoDateTimeSystemTimeDateTimeError.try_into.closure_1.Insts

namespace keystore2.database.DateTimeError.Insts.CoreConvertFromSystemTimeError
open Aeneas Aeneas.Std Result

recall from_spec (source : std.time.SystemTimeError) :
    «from» source ⦃ (result : database.DateTimeError) =>
      result = .SystemTimeError source ⦄

/-- info: 'keystore2.database.DateTimeError.Insts.CoreConvertFromSystemTimeError.from_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.time.SystemTimeError] -/
#guard_msgs (whitespace := lax) in
#print axioms from_spec

end keystore2.database.DateTimeError.Insts.CoreConvertFromSystemTimeError

namespace keystore2.database.DateTimeError.Insts.CoreConvertFromTryFromIntError
open Aeneas Aeneas.Std Result

recall from_spec (source : core.num.error.TryFromIntError) :
    «from» source ⦃ (result : database.DateTimeError) =>
      ∃ e, result = .TypeConversion e ⦄

/-- info: 'keystore2.database.DateTimeError.Insts.CoreConvertFromTryFromIntError.from_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.time.SystemTimeError] -/
#guard_msgs (whitespace := lax) in
#print axioms from_spec

end keystore2.database.DateTimeError.Insts.CoreConvertFromTryFromIntError

namespace keystore2.database.KeyLifeCycle.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : database.KeyLifeCycle) :
    clone self ⦃ (result : database.KeyLifeCycle) =>
      result = self ⦄

/-- info: 'keystore2.database.KeyLifeCycle.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.database.KeyLifeCycle.Insts.CoreCloneClone

namespace keystore2.database.KeyLifeCycle.Insts.CoreCmpPartialEqKeyLifeCycle
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.KeyLifeCycle) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

/-- info: 'keystore2.database.KeyLifeCycle.Insts.CoreCmpPartialEqKeyLifeCycle.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.database.KeyLifeCycle.Insts.CoreCmpPartialEqKeyLifeCycle

namespace keystore2.database.KeyLifeCycle.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall cmp_spec (self other : database.KeyLifeCycle) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare (keyLifeCycleRank self) (keyLifeCycleRank other) ⦄

/-- info: 'keystore2.database.KeyLifeCycle.Insts.CoreCmpOrd.cmp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_spec

end keystore2.database.KeyLifeCycle.Insts.CoreCmpOrd

namespace keystore2.database.KeyLifeCycle.Insts.CoreCmpPartialOrdKeyLifeCycle
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall partial_cmp_spec (self other : database.KeyLifeCycle) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare (keyLifeCycleRank self) (keyLifeCycleRank other)) ⦄

/-- info: 'keystore2.database.KeyLifeCycle.Insts.CoreCmpPartialOrdKeyLifeCycle.partial_cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_cmp_spec

end keystore2.database.KeyLifeCycle.Insts.CoreCmpPartialOrdKeyLifeCycle

namespace keystore2.database.BlobState.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : database.BlobState) :
    clone self ⦃ (result : database.BlobState) =>
      result = self ⦄

/-- info: 'keystore2.database.BlobState.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.database.BlobState.Insts.CoreCloneClone

namespace keystore2.database.BlobState.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result

recall default_spec :
    default ⦃ (result : database.BlobState) =>
      result = database.BlobState.Current ⦄

/-- info: 'keystore2.database.BlobState.Insts.CoreDefaultDefault.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms default_spec

end keystore2.database.BlobState.Insts.CoreDefaultDefault

namespace keystore2.database.BlobState.Insts.CoreCmpPartialEqBlobState
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.BlobState) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

/-- info: 'keystore2.database.BlobState.Insts.CoreCmpPartialEqBlobState.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.database.BlobState.Insts.CoreCmpPartialEqBlobState

namespace keystore2.database.BlobState.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall cmp_spec (self other : database.BlobState) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare (blobStateRank self) (blobStateRank other) ⦄

/-- info: 'keystore2.database.BlobState.Insts.CoreCmpOrd.cmp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_spec

end keystore2.database.BlobState.Insts.CoreCmpOrd

namespace keystore2.database.BlobState.Insts.CoreCmpPartialOrdBlobState
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall partial_cmp_spec (self other : database.BlobState) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare (blobStateRank self) (blobStateRank other)) ⦄

/-- info: 'keystore2.database.BlobState.Insts.CoreCmpPartialOrdBlobState.partial_cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_cmp_spec

end keystore2.database.BlobState.Insts.CoreCmpPartialOrdBlobState

namespace keystore2.database.KeyEntryLoadBits.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : database.KeyEntryLoadBits) :
    clone self ⦃ (result : database.KeyEntryLoadBits) =>
      result = self ⦄

/-- info: 'keystore2.database.KeyEntryLoadBits.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.database.KeyEntryLoadBits.Insts.CoreCloneClone

namespace keystore2.database.KeyEntryLoadBits.Insts.CoreCmpPartialEqKeyEntryLoadBits
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.KeyEntryLoadBits) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

/-- info: 'keystore2.database.KeyEntryLoadBits.Insts.CoreCmpPartialEqKeyEntryLoadBits.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.database.KeyEntryLoadBits.Insts.CoreCmpPartialEqKeyEntryLoadBits

namespace keystore2.database.KeyEntryLoadBits.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

recall cmp_spec (self other : database.KeyEntryLoadBits) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄

/-- info: 'keystore2.database.KeyEntryLoadBits.Insts.CoreCmpOrd.cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_spec

end keystore2.database.KeyEntryLoadBits.Insts.CoreCmpOrd

namespace keystore2.database.KeyEntryLoadBits.Insts.CoreCmpPartialOrdKeyEntryLoadBits
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : database.KeyEntryLoadBits) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄

/-- info: 'keystore2.database.KeyEntryLoadBits.Insts.CoreCmpPartialOrdKeyEntryLoadBits.partial_cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_cmp_spec

end keystore2.database.KeyEntryLoadBits.Insts.CoreCmpPartialOrdKeyEntryLoadBits

namespace keystore2.database.KeyEntryLoadBits
open Aeneas Aeneas.Std Result

recall load_public_spec (self : database.KeyEntryLoadBits) :
    load_public self ⦃ (result : Bool) =>
      result = true ↔ (self &&& 2#u32) ≠ 0#u32 ⦄

/-- info: 'keystore2.database.KeyEntryLoadBits.load_public_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms load_public_spec

recall load_km_spec (self : database.KeyEntryLoadBits) :
    load_km self ⦃ (result : Bool) =>
      result = true ↔ (self &&& 1#u32) ≠ 0#u32 ⦄

/-- info: 'keystore2.database.KeyEntryLoadBits.load_km_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms load_km_spec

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

/-- info: 'Keystore2Verify.Database.key_entry_load_bits_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms key_entry_load_bits_constants

end Keystore2Verify.Database

namespace keystore2.database.KeyIdGuard
open Aeneas Aeneas.Std Result

recall id_spec (self : database.KeyIdGuard) :
    id self ⦃ (result : Std.I64) =>
      result = self ⦄

/-- info: 'keystore2.database.KeyIdGuard.id_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms id_spec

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

/-- info: 'keystore2.database.KeyIdLockDb.try_get_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.sync.poison.PoisonError,
 std.collections.hash.set.HashSet,
 std.sync.poison.condvar.Condvar,
 std.sync.poison.mutex.Mutex,
 std.sync.poison.mutex.MutexGuard,
 std.collections.hash.set.HashSet.insert,
 std.sync.poison.mutex.Mutex.lock,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher,
 std.sync.poison.PoisonError.Insts.CoreFmtDebug.fmt,
 std.sync.poison.mutex.MutexGuard.Insts.CoreOpsDerefDerefMut.deref_mut] -/
#guard_msgs (whitespace := lax) in
#print axioms try_get_spec

end keystore2.database.KeyIdLockDb

namespace keystore2.database.CertificateInfo.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database

recall default_spec (h : OptionDefaultSpec (alloc.vec.Vec Std.U8)) :
    default ⦃ (result : database.CertificateInfo) =>
      result = { cert := none, cert_chain := none } ⦄

/-- info: 'keystore2.database.CertificateInfo.Insts.CoreDefaultDefault.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.option.Option.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms default_spec

end keystore2.database.CertificateInfo.Insts.CoreDefaultDefault

namespace keystore2.database.CertificateInfo
open Aeneas Aeneas.Std Result

recall take_cert_spec (self : database.CertificateInfo) :
    take_cert self ⦃ (result : Option (alloc.vec.Vec Std.U8) × database.CertificateInfo) =>
      result = (self.cert, { self with cert := none }) ⦄

/-- info: 'keystore2.database.CertificateInfo.take_cert_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms take_cert_spec

recall take_cert_chain_spec (self : database.CertificateInfo) :
    take_cert_chain self ⦃ (result : Option (alloc.vec.Vec Std.U8) × database.CertificateInfo) =>
      result = (self.cert_chain, { self with cert_chain := none }) ⦄

/-- info: 'keystore2.database.CertificateInfo.take_cert_chain_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms take_cert_chain_spec

end keystore2.database.CertificateInfo

namespace keystore2.database.BlobInfo
open Aeneas Aeneas.Std Result

recall new_with_superseded_spec (blob : Slice Std.U8) (metadata : database.BlobMetaData)
    (superseded_blob : Option (Slice Std.U8 × database.BlobMetaData)) :
    new_with_superseded blob metadata superseded_blob ⦃ (result : database.BlobInfo) =>
      result = { blob := blob, metadata := metadata, superseded_blob := superseded_blob } ⦄

/-- info: 'keystore2.database.BlobInfo.new_with_superseded_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap] -/
#guard_msgs (whitespace := lax) in
#print axioms new_with_superseded_spec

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

/-- info: 'keystore2.database.KeyEntry.Insts.CoreDefaultDefault.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default,
 core.option.Option.Insts.CoreDefaultDefault.default,
 std.hash.random.RandomState.Insts.CoreDefaultDefault.default,
 std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms default_spec

end keystore2.database.KeyEntry.Insts.CoreDefaultDefault

namespace keystore2.database.KeyEntry.impl
open Aeneas Aeneas.Std Result

recall id_spec (self : database.KeyEntry) :
    id self ⦃ (result : Std.I64) =>
      result = self.id ⦄

/-- info: 'keystore2.database.KeyEntry.impl.id_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap] -/
#guard_msgs (whitespace := lax) in
#print axioms id_spec

recall key_blob_info_spec (self : database.KeyEntry) :
    key_blob_info self ⦃ (result : Option (alloc.vec.Vec Std.U8 × database.BlobMetaData)) =>
      result = self.key_blob_info ⦄

/-- info: 'keystore2.database.KeyEntry.impl.key_blob_info_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap] -/
#guard_msgs (whitespace := lax) in
#print axioms key_blob_info_spec

recall cert_spec (self : database.KeyEntry) :
    cert self ⦃ (result : Option (alloc.vec.Vec Std.U8)) =>
      result = self.cert ⦄

/-- info: 'keystore2.database.KeyEntry.impl.cert_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap] -/
#guard_msgs (whitespace := lax) in
#print axioms cert_spec

recall km_uuid_spec (self : database.KeyEntry) :
    km_uuid self ⦃ (result : database.Uuid) =>
      result = self.km_uuid ⦄

/-- info: 'keystore2.database.KeyEntry.impl.km_uuid_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap] -/
#guard_msgs (whitespace := lax) in
#print axioms km_uuid_spec

recall metadata_spec (self : database.KeyEntry) :
    metadata self ⦃ (result : database.KeyMetaData) =>
      result = self.metadata ⦄

/-- info: 'keystore2.database.KeyEntry.impl.metadata_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap] -/
#guard_msgs (whitespace := lax) in
#print axioms metadata_spec

recall pure_cert_spec (self : database.KeyEntry) :
    pure_cert self ⦃ (result : Bool) =>
      result = self.pure_cert ⦄

/-- info: 'keystore2.database.KeyEntry.impl.pure_cert_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap] -/
#guard_msgs (whitespace := lax) in
#print axioms pure_cert_spec

end keystore2.database.KeyEntry.impl

namespace keystore2.database.KeyEntry
open Aeneas Aeneas.Std Result

recall take_key_blob_info_spec (self : database.KeyEntry) :
    take_key_blob_info self
      ⦃ (result : Option (alloc.vec.Vec Std.U8 × database.BlobMetaData) × database.KeyEntry) =>
      result = (self.key_blob_info, { self with key_blob_info := none }) ⦄

/-- info: 'keystore2.database.KeyEntry.take_key_blob_info_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap] -/
#guard_msgs (whitespace := lax) in
#print axioms take_key_blob_info_spec

recall take_cert_spec (self : database.KeyEntry) :
    take_cert self ⦃ (result : Option (alloc.vec.Vec Std.U8) × database.KeyEntry) =>
      result = (self.cert, { self with cert := none }) ⦄

/-- info: 'keystore2.database.KeyEntry.take_cert_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap] -/
#guard_msgs (whitespace := lax) in
#print axioms take_cert_spec

recall take_cert_chain_spec (self : database.KeyEntry) :
    take_cert_chain self ⦃ (result : Option (alloc.vec.Vec Std.U8) × database.KeyEntry) =>
      result = (self.cert_chain, { self with cert_chain := none }) ⦄

/-- info: 'keystore2.database.KeyEntry.take_cert_chain_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap] -/
#guard_msgs (whitespace := lax) in
#print axioms take_cert_chain_spec

recall into_key_parameters_spec (self : database.KeyEntry) :
    into_key_parameters self ⦃ (result : alloc.vec.Vec key_parameter.KeyParameter) =>
      result = self.parameters ⦄

/-- info: 'keystore2.database.KeyEntry.into_key_parameters_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap] -/
#guard_msgs (whitespace := lax) in
#print axioms into_key_parameters_spec

recall is_attested_spec (self : database.KeyEntry) :
    is_attested self ⦃ (result : Bool) =>
      result = self.cert_chain.isSome ⦄

/-- info: 'keystore2.database.KeyEntry.is_attested_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap] -/
#guard_msgs (whitespace := lax) in
#print axioms is_attested_spec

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

/-- info: 'Keystore2Verify.Database.key_entry_default_seed_panics' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 alloc.vec.Vec.Insts.CoreDefaultDefault.default,
 core.option.Option.Insts.CoreDefaultDefault.default,
 std.hash.random.RandomState.Insts.CoreDefaultDefault.default,
 std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default] -/
#guard_msgs (whitespace := lax) in
#print axioms key_entry_default_seed_panics

end Keystore2Verify.Database

namespace keystore2.database.KeyEntry.Insts.CoreCmpPartialEqKeyEntry
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Database

recall eq_spec (self other : database.KeyEntry)
    (bview : MetaView database.BlobMetaEntry)
    (kview : MetaView database.KeyMetaEntry)
    (hoptB : self.id = other.id → self.pure_cert = other.pure_cert →
      OptionEqSpec (Pair.Insts.CoreCmpPartialEqPair
        (core.cmp.PartialEqVec core.cmp.PartialEqU8)
        database.BlobMetaData.Insts.CoreCmpPartialEqBlobMetaData))
    (hpair : self.id = other.id → self.pure_cert = other.pure_cert →
      (∃ x y, self.key_blob_info = some x ∧ other.key_blob_info = some y) →
      ExternalsMore.BlobInfoPairEqSpec)
    (hbm : self.id = other.id → self.pure_cert = other.pure_cert →
      (∃ xb mb nb, self.key_blob_info = some (xb, mb) ∧ other.key_blob_info = some (xb, nb)) →
      HashMapEqSpec bview database.BlobMetaEntry.Insts.CoreCmpPartialEqBlobMetaEntry)
    (hoptC : self.id = other.id → self.pure_cert = other.pure_cert →
      blobInfoEqv bview self.key_blob_info other.key_blob_info →
      OptionEqSpec (core.cmp.PartialEqVec core.cmp.PartialEqU8))
    (hkp : self.id = other.id → self.pure_cert = other.pure_cert →
      blobInfoEqv bview self.key_blob_info other.key_blob_info →
      self.cert = other.cert → self.cert_chain = other.cert_chain →
      self.km_uuid = other.km_uuid →
      self.parameters.val.length = other.parameters.val.length →
      self.parameters.val ≠ [] →
      KeyParameter.KeyPurposeTraitsSpec ∧
      KeyParameter.AlgorithmTraitsSpec ∧
      KeyParameter.BlockModeTraitsSpec ∧
      KeyParameter.DigestTraitsSpec ∧
      KeyParameter.PaddingModeTraitsSpec ∧
      KeyParameter.EcCurveTraitsSpec ∧
      KeyParameter.MlDsaVariantTraitsSpec ∧
      DatabasePerboot.HardwareAuthenticatorTypeEqSpec ∧
      KeyParameter.KeyOriginTraitsSpec ∧
      KeyParameter.SecurityLevelTraitsSpec)
    (hkm : self.id = other.id → self.pure_cert = other.pure_cert →
      blobInfoEqv bview self.key_blob_info other.key_blob_info →
      self.cert = other.cert → self.cert_chain = other.cert_chain →
      self.km_uuid = other.km_uuid → self.parameters = other.parameters →
      HashMapEqSpec kview database.KeyMetaEntry.Insts.CoreCmpPartialEqKeyMetaEntry) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔
        self.id = other.id ∧
        self.pure_cert = other.pure_cert ∧
        blobInfoEqv bview self.key_blob_info other.key_blob_info ∧
        self.cert = other.cert ∧
        self.cert_chain = other.cert_chain ∧
        self.km_uuid = other.km_uuid ∧
        self.parameters = other.parameters ∧
        metaEqv kview self.metadata.data other.metadata.data ⦄

/-- info: 'keystore2.database.KeyEntry.Insts.CoreCmpPartialEqKeyEntry.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 I64.Insts.CoreHashHash.hash,
 Pair.Insts.CoreCmpPartialEqPair.eq,
 Pair.Insts.CoreCmpPartialEqPair.ne,
 std.hash.random.DefaultHasher,
 std.hash.random.RandomState,
 std.collections.hash.map.HashMap,
 core.option.Option.Insts.CoreCmpPartialEqOption.eq,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.finish,
 std.hash.random.DefaultHasher.Insts.CoreHashHasher.write,
 std.hash.random.RandomState.Insts.CoreHashBuildHasherDefaultHasher.build_hasher,
 std.collections.hash.map.HashMap.Insts.CoreCmpPartialEqHashMap.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Algorithm.Algorithm.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Algorithm.Algorithm.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Algorithm.Algorithm.Insts.CoreCmpPartialEqAlgorithm.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.BlockMode.BlockMode.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.BlockMode.BlockMode.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.BlockMode.BlockMode.Insts.CoreCmpPartialEqBlockMode.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Digest.Digest.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Digest.Digest.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.Digest.Digest.Insts.CoreCmpPartialEqDigest.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.EcCurve.EcCurve.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.EcCurve.EcCurve.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.EcCurve.EcCurve.Insts.CoreCmpPartialEqEcCurve.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthenticatorType.HardwareAuthenticatorType.Insts.CoreCmpPartialEqHardwareAuthenticatorType.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyOrigin.KeyOrigin.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyOrigin.KeyOrigin.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyOrigin.KeyOrigin.Insts.CoreCmpPartialEqKeyOrigin.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyPurpose.KeyPurpose.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyPurpose.KeyPurpose.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.KeyPurpose.KeyPurpose.Insts.CoreCmpPartialEqKeyPurpose.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.MlDsaVariant.MlDsaVariant.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.MlDsaVariant.MlDsaVariant.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.MlDsaVariant.MlDsaVariant.Insts.CoreCmpPartialEqMlDsaVariant.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.PaddingMode.PaddingMode.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.PaddingMode.PaddingMode.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.PaddingMode.PaddingMode.Insts.CoreCmpPartialEqPaddingMode.eq,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCloneClone.clone,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpOrd.cmp,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel.SecurityLevel.Insts.CoreCmpPartialEqSecurityLevel.eq] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.database.KeyEntry.Insts.CoreCmpPartialEqKeyEntry

namespace keystore2.database.SubComponentType.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : database.SubComponentType) :
    clone self ⦃ (result : database.SubComponentType) =>
      result = self ⦄

/-- info: 'keystore2.database.SubComponentType.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.database.SubComponentType.Insts.CoreCloneClone

namespace keystore2.database.SubComponentType.Insts.CoreCmpPartialEqSubComponentType
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.SubComponentType) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

/-- info: 'keystore2.database.SubComponentType.Insts.CoreCmpPartialEqSubComponentType.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.database.SubComponentType.Insts.CoreCmpPartialEqSubComponentType

namespace keystore2.database.SubComponentType.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

recall cmp_spec (self other : database.SubComponentType) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄

/-- info: 'keystore2.database.SubComponentType.Insts.CoreCmpOrd.cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_spec

end keystore2.database.SubComponentType.Insts.CoreCmpOrd

namespace keystore2.database.SubComponentType.Insts.CoreCmpPartialOrdSubComponentType
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : database.SubComponentType) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄

/-- info: 'keystore2.database.SubComponentType.Insts.CoreCmpPartialOrdSubComponentType.partial_cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_cmp_spec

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

/-- info: 'keystore2.core.result.ResultTError.Insts.Keystore2DatabaseDoGc.do_gc_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode] -/
#guard_msgs (whitespace := lax) in
#print axioms do_gc_spec

recall no_gc_spec {T : Type} (self : core.result.Result T anyhow.Error)
    (root : anyhow.Error → ErrRoot) :
    no_gc self ⦃ (result : core.result.Result (Bool × T) anyhow.Error) =>
      match result with
      | .Ok p => self = .Ok p.2 ∧ p.1 = false
      | .Err e => ∃ e', self = .Err e' ∧ root e = root e' ⦄

/-- info: 'keystore2.core.result.ResultTError.Insts.Keystore2DatabaseDoGc.no_gc_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode] -/
#guard_msgs (whitespace := lax) in
#print axioms no_gc_spec

recall need_gc_spec {T : Type} (self : core.result.Result T anyhow.Error)
    (root : anyhow.Error → ErrRoot) :
    need_gc self ⦃ (result : core.result.Result (Bool × T) anyhow.Error) =>
      match result with
      | .Ok p => self = .Ok p.2 ∧ p.1 = true
      | .Err e => ∃ e', self = .Err e' ∧ root e = root e' ⦄

/-- info: 'keystore2.core.result.ResultTError.Insts.Keystore2DatabaseDoGc.need_gc_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 anyhow.Error,
 binder.ExceptionCode,
 binder.StatusCode] -/
#guard_msgs (whitespace := lax) in
#print axioms need_gc_spec

end keystore2.core.result.ResultTError.Insts.Keystore2DatabaseDoGc

namespace keystore2.database.BootTime.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result

recall clone_spec (self : database.BootTime) :
    clone self ⦃ (result : database.BootTime) =>
      result = self ⦄

/-- info: 'keystore2.database.BootTime.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.database.BootTime.Insts.CoreCloneClone

namespace keystore2.database.BootTime.Insts.CoreDefaultDefault
open Aeneas Aeneas.Std Result

recall default_spec :
    default ⦃ (result : database.BootTime) =>
      result = 0#i64 ⦄

/-- info: 'keystore2.database.BootTime.Insts.CoreDefaultDefault.default_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms default_spec

end keystore2.database.BootTime.Insts.CoreDefaultDefault

namespace keystore2.database.BootTime.Insts.CoreCmpPartialEqBootTime
open Aeneas Aeneas.Std Result

recall eq_spec (self other : database.BootTime) :
    eq self other ⦃ (result : Bool) =>
      result = true ↔ self = other ⦄

/-- info: 'keystore2.database.BootTime.Insts.CoreCmpPartialEqBootTime.eq_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_spec

end keystore2.database.BootTime.Insts.CoreCmpPartialEqBootTime

namespace keystore2.database.BootTime.Insts.CoreCmpOrd
open Aeneas Aeneas.Std Result

recall cmp_spec (self other : database.BootTime) :
    cmp self other ⦃ (result : Ordering) =>
      result = compare self.val other.val ⦄

/-- info: 'keystore2.database.BootTime.Insts.CoreCmpOrd.cmp_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cmp_spec

end keystore2.database.BootTime.Insts.CoreCmpOrd

namespace keystore2.database.BootTime.Insts.CoreCmpPartialOrdBootTime
open Aeneas Aeneas.Std Result

recall partial_cmp_spec (self other : database.BootTime) :
    partial_cmp self other ⦃ (result : Option Ordering) =>
      result = some (compare self.val other.val) ⦄

/-- info: 'keystore2.database.BootTime.Insts.CoreCmpPartialOrdBootTime.partial_cmp_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms partial_cmp_spec

end keystore2.database.BootTime.Insts.CoreCmpPartialOrdBootTime

namespace keystore2.database.BootTime
open Aeneas Aeneas.Std Result

recall now_spec (t : Std.I64) (h : utils.get_current_time_in_milliseconds = ok t) :
    now ⦃ (result : database.BootTime) =>
      result = t ⦄

/-- info: 'keystore2.database.BootTime.now_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 utils.get_current_time_in_milliseconds] -/
#guard_msgs (whitespace := lax) in
#print axioms now_spec

recall milliseconds_spec (self : database.BootTime) :
    milliseconds self ⦃ (result : Std.I64) =>
      result = self ⦄

/-- info: 'keystore2.database.BootTime.milliseconds_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms milliseconds_spec

recall seconds_spec (self : database.BootTime) :
    seconds self ⦃ (result : Std.I64) =>
      result.val = Int.tdiv self.val 1000 ⦄

/-- info: 'keystore2.database.BootTime.seconds_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seconds_spec

recall checked_sub_spec (self other : database.BootTime) :
    checked_sub self other ⦃ (result : Option database.BootTime) =>
      (Std.I64.min ≤ self.val - other.val ∧ self.val - other.val ≤ Std.I64.max →
        ∃ r, result = some r ∧ r.val = self.val - other.val) ∧
      (self.val - other.val < Std.I64.min ∨ Std.I64.max < self.val - other.val →
        result = none) ⦄

/-- info: 'keystore2.database.BootTime.checked_sub_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms checked_sub_spec

end keystore2.database.BootTime

namespace Keystore2Verify.Database
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open database.BootTime renaming now → bootTimeNow

example : boot_time_now_clock_intent =
    (∀ (t : Std.I64) (clock : BootClockRead)
    (_hsample : bootClockObservation = clock)
    (_h : BootClockAssumption clock utils.get_current_time_in_milliseconds)
    (_returned : bootTimeNow = ok t),
    ∃ success : clock.status.val = 0, bootClockMillis clock success = ok t) := rfl

/-- info: 'Keystore2Verify.Database.boot_time_now_clock_intent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 utils.get_current_time_in_milliseconds] -/
#guard_msgs (whitespace := lax) in
#print axioms boot_time_now_clock_intent

end Keystore2Verify.Database

namespace keystore2.database.AuthTokenEntry.Insts.CoreCloneClone
open Aeneas Aeneas.Std Result
open Keystore2Verify.Database Keystore2Verify.Externals

recall clone_spec (self : database.AuthTokenEntry) (h : HardwareAuthTokenCloneSpec) :
    clone self ⦃ (result : database.AuthTokenEntry) =>
      result = self ⦄

/-- info: 'keystore2.database.AuthTokenEntry.Insts.CoreCloneClone.clone_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 android_hardware_security_keymint.aidl.android.hardware.security.keymint.HardwareAuthToken.HardwareAuthToken.Insts.CoreCloneClone.clone] -/
#guard_msgs (whitespace := lax) in
#print axioms clone_spec

end keystore2.database.AuthTokenEntry.Insts.CoreCloneClone

namespace keystore2.database.AuthTokenEntry.satisfies.closure.Insts
namespace CoreOpsFunctionFnOnceTupleShared0SecureUserIdBool
open Aeneas Aeneas.Std Result

recall call_once_spec (c : database.AuthTokenEntry.satisfies.closure)
    (sui : utils.SecureUserId) :
    call_once c sui ⦃ (result : Bool) =>
      result = decide ((sui = c.1.auth_token.userId ∨ sui = c.1.auth_token.authenticatorId) ∧
        (c.2 &&& c.1.auth_token.authenticatorType) ≠ 0#i32) ⦄

/-- info: 'keystore2.database.AuthTokenEntry.satisfies.closure.Insts.CoreOpsFunctionFnOnceTupleShared0SecureUserIdBool.call_once_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms call_once_spec

end CoreOpsFunctionFnOnceTupleShared0SecureUserIdBool
end keystore2.database.AuthTokenEntry.satisfies.closure.Insts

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

/-- info: 'keystore2.database.AuthTokenEntry.satisfies_spec' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 std.path.PathBuf,
 std.time.SystemTime,
 core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any] -/
#guard_msgs (whitespace := lax) in
#print axioms satisfies_spec

recall take_auth_token_spec (self : database.AuthTokenEntry) :
    take_auth_token self ⦃ (result : HardwareAuthToken.HardwareAuthToken) =>
      result = self.auth_token ⦄

/-- info: 'keystore2.database.AuthTokenEntry.take_auth_token_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms take_auth_token_spec

recall challenge_spec (self : database.AuthTokenEntry) :
    challenge self ⦃ (result : utils.Challenge) =>
      result = self.auth_token.challenge ⦄

/-- info: 'keystore2.database.AuthTokenEntry.challenge_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms challenge_spec

end keystore2.database.AuthTokenEntry

namespace keystore2.database.AuthTokenEntry.impl
open Aeneas Aeneas.Std Result
open android_hardware_security_keymint.aidl.android.hardware.security.keymint

recall auth_token_spec (self : database.AuthTokenEntry) :
    auth_token self ⦃ (result : HardwareAuthToken.HardwareAuthToken) =>
      result = self.auth_token ⦄

/-- info: 'keystore2.database.AuthTokenEntry.impl.auth_token_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms auth_token_spec

recall time_received_spec (self : database.AuthTokenEntry) :
    time_received self ⦃ (result : database.BootTime) =>
      result = self.time_received ⦄

/-- info: 'keystore2.database.AuthTokenEntry.impl.time_received_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms time_received_spec

end keystore2.database.AuthTokenEntry.impl
