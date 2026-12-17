/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.DatabaseKeystoreDb
import Keystore2Verify.Proofs.Lemmas.SpecStyle
import Keystore2Verify.Proofs.Lemmas.StepAdapters
import Keystore2Verify.Proofs.Database.DoGc

/-!
# Spec theorems for `keystore2::database::KeystoreDB::load_key_descriptor`

`load_key_descriptor` returns the descriptor (domain, namespace and alias) of the key entry with a
given id. It runs a deferred transaction whose closure reads one row with `query_row`; a missing
row gives `None`.

`load_key_descriptor` runs a deferred transaction whose closure asks `query_row` for the domain,
the namespace and the alias of the key entry `key_id`, turns "no row" into `None` with `optional`,
adds a context to an error and asks for no garbage collection. The statements observe what SQLite
gives for the query through `foundS` (one read; `some` of the outcome, as the work of `query_row`
outside the row reader returns) and the columns of the row through `cell` and `vref`.

Source: "keystore2/src/database.rs"
-/

namespace keystore2.database.KeystoreDB.load_key_descriptor.closure.closure.Insts
namespace CoreOpsFunctionFnOnceTupleShared0RowResultKeyDescriptorError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)

private theorem descriptorUtf8Bytes_inj {s t : String}
    (h : ExternalsMore.utf8Bytes s = ExternalsMore.utf8Bytes t) : s = t := by
  unfold ExternalsMore.utf8Bytes at h
  have hf : Function.Injective (fun b : UInt8 => (⟨b.toBitVec⟩ : Std.U8)) := by
    intro a b hab
    exact UInt8.toBitVec_inj.mp (congrArg (fun x : Std.U8 => x.bv) hab)
  have he := (List.map_injective_iff.mpr hf) h
  apply String.toByteArray_inj.mp
  cases hs : s.toByteArray
  cases ht : t.toByteArray
  rw [hs, ht] at he
  simp only at he
  rw [Array.toList_inj.mp he]

@[local step]
private theorem from_residual_same_spec {T E : Type}
    (r : core.result.Result Never E) :
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
      T (core.convert.FromSame E) r
      ⦃ (res : core.result.Result T E) =>
        match r with
        | .Ok x => nomatch x
        | .Err e => res = .Err e ⦄ := by
  cases r with
  | Ok x => cases x
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_tc_ok, WP.spec_ok]

-- The extracted name repeats `closure`: the row reader is a closure inside the transaction closure.
set_option linter.dupNamespace false in
/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeystoreDB}::load_key_descriptor::{closure}::{impl
core::ops::function::FnOnce<(&'_0 rusqlite::row::Row<'_1>,),
core::result::Result<android_system_keystore2::aidl::android::system::keystore2::KeyDescriptor::
KeyDescriptor, rusqlite::error::Error>> for
keystore2::database::{keystore2::database::KeystoreDB}::load_key_descriptor::{closure}::
{closure}}::call_once`**

conditional: the row reader of `load_key_descriptor` reads column 0 (`domain`) at `i32`, then
column 1 (`namespace`) at `i64`, then column 2 (`alias`) at `Option<String>`. On a row whose column
0 holds an integer `i` in the range of `i32`, column 1 an integer `n`, and column 2 either `NULL`
(alias `none`) or the UTF-8 text of `s` (alias `some s`), it returns `Ok k` with the domain `i`,
the namespace `n`, the alias and no blob. Otherwise it returns an `Err x`, and `x` is not an error
that `Row::get` never returns (so not `noRows` under `DescriptorRowGetSpec`): it fails at column 0
when it is missing, is not an integer (`NULL`, as in the row of a key that `rebind_alias` unbound; a
real, text or a blob), or is an integer outside the range of `i32`, and the later columns are not
read; it fails at column 1 when column 0 is read and column 1 is missing or is not an integer, and
the alias is not read; in these two cases the root cause of `x` is of class `other`
(`InvalidColumnIndex`, `InvalidColumnType` or `IntegralValueOutOfRange`, which have no source). It
fails at column 2 when the first two are read and column 2 is missing, is neither `NULL` nor text,
or is text that is not valid UTF-8; when column 2 is not text, the root cause of `x` is of class
`other`; for text that is not UTF-8 the error is `FromSqlConversionFailure`, which wraps the
`Utf8Error`, and its root cause is not stated.
Hypotheses: `RowGetSpec`; the assumption about `FromSql` of `i32`. Only when column 0 is read
(an integer in the range of `i32`) and the row has a column 1: the assumption about `FromSql` of
`i64`; and only when column 1 is read too (an integer) and the row has a column 2: the assumption
about `FromSql` of `Option<String>`. `Row::get` checks the index before it calls the conversion,
so a row without that column gives `InvalidColumnIndex` and needs no assumption about the
conversion; the query of `load_key_descriptor` always selects three columns. The name of a column
that the reader reaches and whose value the target type rejects as `InvalidType` is valid UTF-8.
Intent: the code database.rs:3040-3047 and the (disabled) test `test_load_key_descriptor`
(database/tests.rs:2830-2843), which expects the domain, namespace and alias of the stored key.
Intent: the code database.rs:3040-3042 (`Domain(row.get(0)?)` is read first), and the code
database.rs:1824-1832 with the test `test_rebind_alias` (database/tests.rs:275-280): the row of an
unbound key stays in the table with a `NULL` domain and namespace.
Intent: the code database.rs:3040-3043 (`row.get(1)?` after the domain), and the code
database.rs:1824-1832 with the test `test_rebind_alias` (database/tests.rs:275-280) for a `NULL`
namespace.
Intent: the code database.rs:3040-3045 (`alias: row.get(2)?` after the domain and the namespace). -/
@[step]
theorem call_once_spec (cell : ExternalsMore.RowCells) (colName : ExternalsMore.ColNames)
    (fsk : rusqlite.types.from_sql.FromSqlError → ExternalsMore.FromSqlErrorKind)
    (rootSql : rusqlite.error.Error → ErrRoot)
    (vref : rusqlite.types.value_ref.ValueRef → ExternalsMore.SqlValue)
    (row : rusqlite.row.Row) (walksSql : rusqlite.error.Error → Prop)
    (hrg : ExternalsMore.RowGetSpec cell colName fsk walksSql rootSql)
    (h32 : ExternalsMore.I32FromSqlSpec vref fsk)
    (hcols : KeyDescriptorRowContract cell colName fsk vref row) :
    call_once () row ⦃ (result : core.result.Result KeyDesc rusqlite.error.Error) =>
      match result with
      | .Ok k => ∃ i v2, DescriptorDomainRead cell vref row i ∧
          DescriptorNamespaceRead cell vref row k.nspace ∧ cell row 2#usize = some v2 ∧
          (vref v2 = .null ∨ ∃ s, vref v2 = .text (ExternalsMore.utf8Bytes s)) ∧
          (vref v2 = .null → k.alias = none) ∧
          (∀ s, vref v2 = .text (ExternalsMore.utf8Bytes s) → k.alias = some s) ∧
          k.domain.val = i.val ∧ k.blob = none
      | .Err x => (∀ noRows, DescriptorRowGetSpec noRows → x ≠ noRows) ∧
          (((∀ v0, cell row 0#usize = some v0 → ∀ i : Std.I64, vref v0 = .integer i →
              ¬ (Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max)) ∧
            rootSql x = ErrRoot.other) ∨
          (∃ i, DescriptorDomainRead cell vref row i ∧
            (∀ v1, cell row 1#usize = some v1 → ∀ n : Std.I64, vref v1 ≠ .integer n) ∧
            rootSql x = ErrRoot.other) ∨
          (∃ i n, DescriptorDomainRead cell vref row i ∧ DescriptorNamespaceRead cell vref row n ∧
            (∀ v2, cell row 2#usize = some v2 → vref v2 ≠ .null ∧
              ∀ s, vref v2 ≠ .text (ExternalsMore.utf8Bytes s)) ∧
            ((¬ ∃ v bs, cell row 2#usize = some v ∧ vref v = .text bs) →
              rootSql x = ErrRoot.other))) ⦄ := by
  let get0 :=
    rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
      I32.Insts.RusqliteTypesFrom_sqlFromSql row 0#usize
  let get1 :=
    rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
      I64.Insts.RusqliteTypesFrom_sqlFromSql row 1#usize
  let get2 := rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
    (core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql
      alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql)
    row 2#usize
  have h0 :
      (∃ (i : Std.I64) (d : Std.I32),
        DescriptorDomainRead cell vref row i ∧ d.val = i.val ∧ get0 = ok (.Ok d)) ∨
      (∃ x, get0 = ok (.Err x) ∧ rootSql x = ErrRoot.other ∧
        ∀ v, cell row 0#usize = some v → ∀ i : Std.I64, vref v = .integer i →
          ¬ (Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max)) := by
    have hg := hrg.1 row 0#usize
    cases hc : cell row 0#usize with
    | none =>
      obtain ⟨x, hx, -, hr⟩ := hg.1 hc
      exact Or.inr ⟨x, hx, hr, fun _ h => by cases h⟩
    | some v =>
      have hv := hg.2 v hc
      by_cases hi : ∃ i, vref v = .integer i
      · obtain ⟨i, hi⟩ := hi
        by_cases hb : Std.I32.min ≤ i.val ∧ i.val ≤ Std.I32.max
        · obtain ⟨d, hd, hval⟩ := (h32 v).1 i hi hb.1 hb.2
          exact Or.inl ⟨i, d, ⟨v, hc, hi, hb⟩, hval, hv.1 d hd⟩
        · obtain ⟨fe, hf, hk⟩ := (h32 v).2.1 i hi (by omega)
          obtain ⟨x, hx, -, hr⟩ := hv.2.2.2.1 fe i.val hf hk
          refine Or.inr ⟨x, hx, hr, ?_⟩
          intro w hw j hj
          obtain rfl := Option.some.inj hw
          obtain rfl := ExternalsMore.SqlValue.integer.inj (hi.symm.trans hj)
          exact hb
      · obtain ⟨fe, hf, hk⟩ := (h32 v).2.2 hi
        obtain ⟨x, hx, -, hr⟩ := hv.2.1 fe hf hk (hcols.2.2.1 v hc hi)
        refine Or.inr ⟨x, hx, hr, ?_⟩
        intro w hw j hj _
        obtain rfl := Option.some.inj hw
        exact hi ⟨j, hj⟩
  rcases h0 with ⟨i, d, hdom, hd, h0⟩ | ⟨x, h0, hr, hx⟩
  · have h1 :
        (∃ n, DescriptorNamespaceRead cell vref row n ∧ get1 = ok (.Ok n)) ∨
        (∃ x, get1 = ok (.Err x) ∧ rootSql x = ErrRoot.other ∧
          ∀ v, cell row 1#usize = some v → ∀ n : Std.I64, vref v ≠ .integer n) := by
      have hg := hrg.2.2.2.2.2.1 row 1#usize
      cases hc : cell row 1#usize with
      | none =>
        obtain ⟨x, hx, -, hr⟩ := hg.1 hc
        exact Or.inr ⟨x, hx, hr, fun _ h => by cases h⟩
      | some v =>
        have hv := hg.2 v hc
        have h64 := hcols.1 i v hdom hc v
        by_cases hn : ∃ n, vref v = .integer n
        · obtain ⟨n, hn⟩ := hn
          exact Or.inl ⟨n, ⟨v, hc, hn⟩, hv.1 n (h64.1 n hn)⟩
        · obtain ⟨fe, hf, hk⟩ := h64.2 hn
          obtain ⟨x, hx, -, hr⟩ := hv.2.1 fe hf hk (hcols.2.2.2.1 i v hdom hc hn)
          refine Or.inr ⟨x, hx, hr, ?_⟩
          intro w hw j hj
          obtain rfl := Option.some.inj hw
          exact hn ⟨j, hj⟩
    rcases h1 with ⟨n, hns, h1⟩ | ⟨x, h1, hr, hx⟩
    · have h2 :
          (∃ v a, cell row 2#usize = some v ∧ get2 = ok (.Ok a) ∧
            (vref v = .null ∨ ∃ s, vref v = .text (ExternalsMore.utf8Bytes s)) ∧
            (vref v = .null → a = none) ∧
            (∀ s, vref v = .text (ExternalsMore.utf8Bytes s) → a = some s)) ∨
          (∃ x, get2 = ok (.Err x) ∧
            (∀ v, cell row 2#usize = some v → vref v ≠ .null ∧
              ∀ s, vref v ≠ .text (ExternalsMore.utf8Bytes s)) ∧
            ((¬ ∃ v bs, cell row 2#usize = some v ∧ vref v = .text bs) →
              rootSql x = ErrRoot.other)) := by
        have hg := hrg.2.2.2.2.2.2 row 2#usize
        cases hc : cell row 2#usize with
        | none =>
          obtain ⟨x, hx, -, hr⟩ := hg.1 hc
          exact Or.inr ⟨x, hx, (fun _ h => by cases h), fun _ => hr⟩
        | some v =>
          have hv := hg.2 v hc
          have ha := hcols.2.1 i n v hdom hns hc v
          by_cases hnull : vref v = .null
          · refine Or.inl ⟨v, none, rfl, hv.1 none (ha.1 hnull), Or.inl hnull, fun _ => rfl, ?_⟩
            intro s hs
            rw [hnull] at hs
            cases hs
          · by_cases htext : ∃ bs, vref v = .text bs
            · obtain ⟨bs, ht⟩ := htext
              by_cases hu : ExternalsMore.Utf8Ok bs
              · obtain ⟨s, hs⟩ := hu
                have hts : vref v = .text (ExternalsMore.utf8Bytes s) := by rw [ht, hs]
                refine Or.inl ⟨v, some s, rfl, hv.1 (some s) (ha.2.1 s hts),
                  Or.inr ⟨s, hts⟩, (fun h => False.elim (hnull h)), ?_⟩
                intro t h
                exact congrArg some (descriptorUtf8Bytes_inj
                  (ExternalsMore.SqlValue.text.inj (hts.symm.trans h)))
              · obtain ⟨fe, hf, hk⟩ := ha.2.2.1 bs ht hu
                obtain ⟨x, hx⟩ := hv.2.2.2.2.1 fe hf hk
                refine Or.inr ⟨x, hx, ?_, fun h => False.elim (h ⟨v, bs, rfl, ht⟩)⟩
                intro w hw
                obtain rfl := Option.some.inj hw
                exact ⟨hnull, fun s hs =>
                  hu ⟨s, (ExternalsMore.SqlValue.text.inj (ht.symm.trans hs)).symm⟩⟩
            · obtain ⟨fe, hf, hk⟩ := ha.2.2.2 ⟨hnull, htext⟩
              obtain ⟨x, hx, -, hr⟩ := hv.2.1 fe hf hk (hcols.2.2.2.2 i n v hdom hns hc hnull htext)
              refine Or.inr ⟨x, hx, ?_, fun _ => hr⟩
              intro w hw
              obtain rfl := Option.some.inj hw
              exact ⟨hnull, fun _ hs => htext ⟨_, hs⟩⟩
      rcases h2 with ⟨v, a, hv, h2, ha, hn, ht⟩ | ⟨x, h2, hx, hr⟩
      · dsimp only [get0] at h0
        dsimp only [get1] at h1
        dsimp only [get2] at h2
        unfold call_once
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h0 as ⟨r0, hr0⟩
        subst r0
        step as ⟨cf0, hcf0⟩
        subst cf0
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h1 as ⟨r1, hr1⟩
        subst r1
        step as ⟨cf1, hcf1⟩
        subst cf1
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h2 as ⟨r2, hr2⟩
        subst r2
        step as ⟨cf2, hcf2⟩
        subst cf2
        step*
      · dsimp only [get0] at h0
        dsimp only [get1] at h1
        dsimp only [get2] at h2
        unfold call_once
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h0 as ⟨r0, hr0⟩
        subst r0
        step as ⟨cf0, hcf0⟩
        subst cf0
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h1 as ⟨r1, hr1⟩
        subst r1
        step as ⟨cf1, hcf1⟩
        subst cf1
        step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h2 as ⟨r2, hr2⟩
        subst r2
        step as ⟨cf2, hcf2⟩
        subst cf2
        step*
        subst_vars
        exact ⟨(fun _ h => h.2.2 row 2#usize x h2), Or.inr (Or.inr ⟨i, n, hdom, hns, hx, hr⟩)⟩
    · dsimp only [get0] at h0
      dsimp only [get1] at h1
      unfold call_once
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h0 as ⟨r0, hr0⟩
      subst r0
      step as ⟨cf0, hcf0⟩
      subst cf0
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h1 as ⟨r1, hr1⟩
      subst r1
      step as ⟨cf1, hcf1⟩
      subst cf1
      step*
      subst_vars
      exact ⟨(fun _ h => h.2.1 row 1#usize x h1), Or.inr (Or.inl ⟨i, hdom, hx, hr⟩)⟩
  · dsimp only [get0] at h0
    unfold call_once
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr h0 as ⟨r0, hr0⟩
    subst r0
    step as ⟨cf0, hcf0⟩
    subst cf0
    step*
    subst_vars
    exact ⟨(fun _ h => h.1 row 0#usize x h0), Or.inl ⟨hx, hr⟩⟩

end CoreOpsFunctionFnOnceTupleShared0RowResultKeyDescriptorError
end keystore2.database.KeystoreDB.load_key_descriptor.closure.closure.Insts

namespace keystore2.database.KeystoreDB.load_key_descriptor.closure.Insts
namespace CoreOpsFunctionFnTupleShared1TransactionResultPairBoolOptionKeyDescriptorError
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)
open database.KeystoreDB.load_key_descriptor.closure.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultKeyDescriptorError → descriptorRow

@[local step]
private theorem no_gc_ok_spec {T : Type} (v : T) :
    core.result.ResultTError.Insts.Keystore2DatabaseDoGc.no_gc (.Ok v)
      ⦃ (res : core.result.Result (Bool × T) anyhow.Error) => res = .Ok (false, v) ⦄ := by
  unfold core.result.ResultTError.Insts.Keystore2DatabaseDoGc.no_gc
    core.result.ResultTError.Insts.Keystore2DatabaseDoGc.do_gc core.result.Result.map
  dsimp only
  unfold
    database.DoGcResultTErrorT.do_gc.closure.Insts.CoreOpsFunctionFnOnceTupleTPairBoolT.call_once
  step*

@[local step]
private theorem no_gc_err_spec {T : Type} (e : anyhow.Error) :
    core.result.ResultTError.Insts.Keystore2DatabaseDoGc.no_gc (T := T) (.Err e)
      ⦃ (res : core.result.Result (Bool × T) anyhow.Error) => res = .Err e ⦄ := by
  unfold core.result.ResultTError.Insts.Keystore2DatabaseDoGc.no_gc
    core.result.ResultTError.Insts.Keystore2DatabaseDoGc.do_gc core.result.Result.map
  step*

/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeystoreDB}::load_key_descriptor::{impl
core::ops::function::Fn<(&'_1 rusqlite::transaction::Transaction<'_2>,),
core::result::Result<(bool,
core::option::Option<android_system_keystore2::aidl::android::system::keystore2::KeyDescriptor::
KeyDescriptor>), anyhow::Error>> for
keystore2::database::{keystore2::database::KeystoreDB}::load_key_descriptor::{closure}<'_0>}::
call`**

boundary(rusqlite::Connection::query_row): `foundS` observes one SQLite lookup on `conn tx`.
The query selects `domain`, `namespace` and `alias` from `persistent.keyentry` by `key_id`. The
table contents are outside the model.
conditional: the transaction closure of `load_key_descriptor` asks for no garbage collection on
every `Ok`. When the query for the key entry `key_id` gives a first row on which the row reader
returns `Ok k`, it returns `Ok (false, some k)`: the descriptor. When the query gives no row, it
returns `Ok (false, none)`: no descriptor. When the row reader returns an error `x` on the first
row (a domain or namespace that is `NULL` or out of range, as in the row of a key that was unbound
and not yet collected, or an alias that is not UTF-8), it returns an `Err e` whose root cause is
the root cause of `x`: the error is not turned into `Ok None`; with the spec theorem of the row
reader, a `NULL` domain, or a `NULL` namespace after a domain in the range of `i32`, gives an error
of class `other`, and with `load_key_descriptor_transaction` the error is the result of the
method. When SQLite gives an error `x` other than `QueryReturnedNoRows` for the query, it returns
an `Err e` whose root cause is the root cause of `x` (`rootSql x`).
Hypotheses: `TxDerefSpec conn`; `QueryRowSpec`, and `conn tx` is a connection of keystore2
(`KeystoreConn stock`); `OptionalSpec`; the `context` assumption for a `rusqlite` error; for the
query `SELECT domain, namespace, alias FROM persistent.keyentry WHERE id = ?;` with the parameter
`key_id` on `conn tx`, the work of `query_row` outside the row reader returns (`foundS` is not
`none`). Only when SQLite gives a row: the reader returns on it, and the cause chain of an error
`x` that it returns can be walked (`walksSql x`); only when the reader returns an error: `Row::get`
never returns `QueryReturnedNoRows` (`DescriptorRowGetSpec`), so neither does the reader. Only when
SQLite gives an error `x`: `x` is not `noRows`, and its cause chain can be walked.
message text not specified (idealisation I6)
Intent: doc comment database.rs:3032 ("Load descriptor of a key by key id") and the test
`test_load_key_descriptor` (database/tests.rs:2830-2843).
Intent: the test `test_load_key_descriptor` (database/tests.rs:2841: `None` for an id with no key)
and `optional` (database.rs:3049).
Intent: database.rs:3049-3050 (`optional` keeps every other error, and the context is added).
Intent: the code database.rs:3040-3050 (each `row.get(..)?` of the reader returns its error, and
`optional` turns only `QueryReturnedNoRows` into `None`) and rusqlite 0.32.1 `src/row.rs:285-302`
(the errors of `Row::get`).
Intent: the code database.rs:3036-3050 (the query selects the row by id with no state filter, and
`optional` turns only `QueryReturnedNoRows` into `None`), the code database.rs:1824-1832 and the
test `test_rebind_alias` (database/tests.rs:275-280: the unbound row stays with a `NULL` domain and
namespace); the caller security_level.rs:370-378 logs a failure when no descriptor is returned. -/
@[step]
theorem call_spec (rootSql : rusqlite.error.Error → ErrRoot)
    (root : anyhow.Error → ErrRoot)
    (tx : rusqlite.transaction.Transaction) (key_id : Std.I64)
    (conn : rusqlite.transaction.Transaction → rusqlite.Connection)
    (stock : rusqlite.Connection → Prop)
    (foundS : rusqlite.Connection → Str → SqlParams → Option RowOutcome)
    (foundU : rusqlite.Connection → Str → Option RowOutcome) (noRows : rusqlite.error.Error)
    (hderef : ExternalsMore.TxDerefSpec conn)
    (hq : QueryRowSpec stock foundS foundU noRows rootSql) (hconn : KeystoreConn stock (conn tx))
    (hopt : OptionalSpec noRows)
    (walksSql : rusqlite.error.Error → Prop)
    (hctx : RusqliteStrCtxSpec walksSql rootSql root (Option KeyDesc))
    (hfound : foundS (conn tx) descriptorSql (i64Params key_id) ≠ none)
    (hrow : ∀ row, foundS (conn tx) descriptorSql (i64Params key_id) = some (.row row) →
      descriptorRow.call_once () row ⦃ (r : core.result.Result KeyDesc rusqlite.error.Error) =>
        ∀ x, r = .Err x → walksSql x ⦄)
    (hnr : ∀ row x, foundS (conn tx) descriptorSql (i64Params key_id) = some (.row row) →
      descriptorRow.call_once () row = ok (.Err x) → DescriptorRowGetSpec noRows)
    (hfail : ∀ x, foundS (conn tx) descriptorSql (i64Params key_id) = some (.failed x) →
      x ≠ noRows ∧ walksSql x) :
    call key_id tx ⦃ (result : core.result.Result (Bool × Option KeyDesc) anyhow.Error) =>
      match result with
      | .Ok (gc, d) => gc = false ∧
          ((∃ row k, foundS (conn tx) descriptorSql (i64Params key_id) = some (.row row) ∧
            descriptorRow.call_once () row = ok (.Ok k) ∧ d = some k) ∨
          (foundS (conn tx) descriptorSql (i64Params key_id) = some .noRow ∧ d = none))
      | .Err e =>
          (∃ row x, foundS (conn tx) descriptorSql (i64Params key_id) = some (.row row) ∧
            descriptorRow.call_once () row = ok (.Err x) ∧ root e = rootSql x) ∨
          (∃ x, foundS (conn tx) descriptorSql (i64Params key_id) = some (.failed x) ∧
            root e = rootSql x) ⦄ := by
  have hd := hderef tx
  have hq' := hq.2.2.1 (conn tx) descriptorSql key_id () ⟨hconn, rfl⟩
  let c := toStr "Trying to load key descriptor"
  let query := rusqlite.Connection.query_row Shared0SliceShared1P.Insts.RusqliteParamsParams
    descriptorRow (conn tx) descriptorSql (i64Params key_id) ()
  have hqret :
      ∃ r, query = ok r ∧ match r with
        | .Ok k => ∃ row, foundS (conn tx) descriptorSql (i64Params key_id) = some (.row row) ∧
            descriptorRow.call_once () row = ok (.Ok k)
        | .Err x => (foundS (conn tx) descriptorSql (i64Params key_id) = some .noRow ∧ x = noRows) ∨
            (x ≠ noRows ∧ walksSql x ∧
              ((∃ row, foundS (conn tx) descriptorSql (i64Params key_id) = some (.row row) ∧
                descriptorRow.call_once () row = ok (.Err x)) ∨
               foundS (conn tx) descriptorSql (i64Params key_id) = some (.failed x))) := by
    cases hs : foundS (conn tx) descriptorSql (i64Params key_id) with
    | none => exact False.elim (hfound hs)
    | some rowOutcome =>
      cases rowOutcome with
      | row row =>
        obtain ⟨r, hr, hw⟩ := Keystore2Verify.SpecStyle.spec_iff_ok.mp (hrow row hs)
        have h := (hq'.1 row hs).trans hr
        cases r with
        | Ok k => exact ⟨.Ok k, h, row, rfl, hr⟩
        | Err x =>
          have hc := hnr row x hs hr
          have hne : x ≠ noRows := by
            change descriptorRow.call_once () row = ok (.Err x) at hr
            unfold descriptorRow.call_once at hr
            cases h0 : rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
                I32.Insts.RusqliteTypesFrom_sqlFromSql row 0#usize with
            | vis e k => simp [h0] at hr
            | div => simp [h0] at hr
            | ret r =>
              change _ = ok r at h0
              cases r with
              | Err e =>
                simp only [h0, bind_ok, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch,
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                  core.convert.FromSame.from, Result.ok.injEq, core.result.Result.Err.injEq] at hr
                subst e
                exact hc.1 row _ _ h0
              | Ok v =>
                simp only [h0, bind_ok, core.result.Result.Insts.CoreOpsTry.branch] at hr
                cases h1 : rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
                    I64.Insts.RusqliteTypesFrom_sqlFromSql row 1#usize with
                | vis e k => simp [h1] at hr
                | div => simp [h1] at hr
                | ret r =>
                  change _ = ok r at h1
                  cases r with
                  | Err e =>
                    simp only [h1, bind_ok, bind_tc_ok,
                      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                      core.convert.FromSame.from, Result.ok.injEq,
                      core.result.Result.Err.injEq] at hr
                    subst e
                    exact hc.2.1 row _ _ h1
                  | Ok v =>
                    simp only [h1, bind_ok] at hr
                    cases h2 : (rusqlite.row.Row.get Usize.Insts.RusqliteRowRowIndex
                      (core.option.Option.Insts.RusqliteTypesFrom_sqlFromSql
                        alloc.string.String.Insts.RusqliteTypesFrom_sqlFromSql) row 2#usize) with
                    | vis e k => simp [h2] at hr
                    | div => simp [h2] at hr
                    | ret r =>
                      change _ = ok r at h2
                      cases r with
                      | Err e =>
                        simp only [h2, bind_ok, bind_tc_ok,
                          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
                          core.convert.FromSame.from, Result.ok.injEq,
                          core.result.Result.Err.injEq] at hr
                        subst e
                        exact hc.2.2 row _ _ h2
                      | Ok v =>
                        simp [h2] at hr
          exact ⟨.Err x, h, Or.inr ⟨hne, hw x rfl, Or.inl ⟨row, rfl, hr⟩⟩⟩
      | noRow => exact ⟨.Err noRows, hq'.2.2 .captureless hs, Or.inl ⟨rfl, rfl⟩⟩
      | failed x =>
        obtain ⟨hn, hw⟩ := hfail x hs
        exact ⟨.Err x, hq'.2.1 .captureless x hs, Or.inr ⟨hn, hw, Or.inr rfl⟩⟩
  obtain ⟨r, hr, hp⟩ := hqret
  dsimp only [query, descriptorSql, i64Params] at hr
  unfold call
  step as ⟨connTx, hconnTx⟩
  subst connTx
  simp only [hr]
  cases r with
  | Ok k =>
    obtain ⟨row, hs, hk⟩ := hp
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hopt.1 k) as ⟨r1, hr1⟩
    subst r1
    step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hctx.1 (Or.inr rfl) (some k) c)
      as ⟨r2, hr2⟩
    subst r2
    step*
  | Err x =>
    rcases hp with ⟨hs, rfl⟩ | ⟨hn, hw, hp⟩
    · step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr hopt.2.1 as ⟨r1, hr1⟩
      subst r1
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hctx.1 (Or.inr rfl) none c)
        as ⟨r2, hr2⟩
      subst r2
      step*
    · obtain ⟨e, he, hre⟩ := hctx.2 x c hw
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr (hopt.2.2 x hn) as ⟨r1, hr1⟩
      subst r1
      step with Keystore2Verify.SpecStyle.spec_eq_iff_ok.mpr he as ⟨r2, hr2⟩
      subst r2
      step*

end CoreOpsFunctionFnTupleShared1TransactionResultPairBoolOptionKeyDescriptorError
end keystore2.database.KeystoreDB.load_key_descriptor.closure.Insts

namespace Keystore2Verify.DatabaseKeystoreDb
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open Keystore2Verify.Permission (KeyDesc)
open I64.Insts renaming RusqliteTypesTo_sqlToSql → i64ToSql
open database.KeystoreDB.load_key_descriptor.closure.Insts renaming
  CoreOpsFunctionFnTupleShared1TransactionResultPairBoolOptionKeyDescriptorError → descriptorFn
open database.KeystoreDB.load_key_descriptor.closure.closure.Insts renaming
  CoreOpsFunctionFnOnceTupleShared0RowResultKeyDescriptorError → descriptorRow

/-- dropped effect: the rollback of the transaction when it is dropped after a closure error or a
failed commit; the model does not represent the drop (idealisation I1).
conditional: `load_key_descriptor` runs its closure in a deferred transaction. When the first
attempt of `with_transaction` returns and is final with the result `r0` (`TxFirstAttempt`) and the
method returns `r1`, `r1` is `r0` with context messages added to an error (`ContextOutcome`). The
database returned keeps the `gc` and `perboot` of `self` (`DbFrame`); its connection is SQLite state
that the model does not represent. Hypotheses: `watch` returns, and so does the drop of its watch
point when the method returns (`WatchDropReturns drops w`); the contract for `with_transaction`, and
the connection of `self` is one of keystore2 (`KeystoreConn stock`); the first attempt with the
closure on `key_id`, the deferred behaviour and the observations `begin`, `commit` (after the
closure) and `drops` (no watch point is armed for the deferred behaviour); the method returns `r1`
(the contract for `with_transaction` is stated on its returning path); `format` and
`from_str_nonconst` do not panic. If this call to `with_transaction` returns an error, its cause
chain is stable and
terminates, and the outer String context preserves its root. With the statements
about the closure, `r0` is `Ok (some k)`, `Ok none`, or an error.
Intent: doc comment database.rs:3032, the struct database.rs:823-827 (no method assigns `gc` or
`perboot`) and the test `test_load_key_descriptor` (database/tests.rs:2830-2843). -/
theorem load_key_descriptor_transaction (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key_id : Std.I64)
    (w : Option watchdog_rs.WatchPoint)
    (r0 : core.result.Result (Option KeyDesc) anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_descriptor") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (hfirst : TxFirstAttempt walks code begin commit drops descriptorFn key_id
      self database.TransactionBehavior.Deferred r0)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root (Option KeyDesc))
    (hwalk : ∀ (e : anyhow.Error) (db1 : database.KeystoreDB),
      database.KeystoreDB.with_transaction descriptorFn self .Deferred key_id =
        ok (.Err e, db1) → walks e)
    (r1 : core.result.Result (Option KeyDesc) anyhow.Error) (self1 : database.KeystoreDB)
    (hret : database.KeystoreDB.load_key_descriptor self key_id = ok (r1, self1)) :
    ContextOutcome root r0 r1 ∧ DbFrame self self1 := by
  have _ := hwdrop
  have hc := hwt.2.2.2.1 self .Deferred key_id hconn
  obtain ⟨fmt, hf⟩ := hargs (toStr "keystore2/src/database.rs:3053")
  obtain ⟨message, hm⟩ := hfmt fmt
  unfold database.KeystoreDB.load_key_descriptor at hret
  simp only [hwatch, bind_ok] at hret
  cases ht : database.KeystoreDB.with_transaction descriptorFn self .Deferred key_id with
  | vis i k => simp [ht] at hret
  | div => simp [ht] at hret
  | ret pair =>
    obtain ⟨r, db⟩ := pair
    change _ = ok (r, db) at ht
    have hh := hc.1 r0 hfirst r db ht
    have hd := hc.2.1 r db ht
    cases r with
    | Ok value =>
      have hx := hctx.1 (Or.inl rfl) value message
      simp only [ht, hf, hm, bind_ok, core.hint.must_use, uncurry_apply_pair] at hret
      rw [hx, bind_ok] at hret
      simp only [Result.ok.injEq, Prod.mk.injEq] at hret
      obtain ⟨hre, hdb⟩ := hret
      subst r1
      subst self1
      exact ⟨⟨fun x h => hh.1 x h, fun e h => (hh.2 e h).elim fun _ h' => by cases h'.1⟩, hd⟩
    | Err e =>
      obtain ⟨e', hx, he⟩ := hctx.2 e message (hwalk e db ht)
      simp only [ht, hf, hm, bind_ok, core.hint.must_use, uncurry_apply_pair] at hret
      rw [hx, bind_ok] at hret
      simp only [Result.ok.injEq, Prod.mk.injEq] at hret
      obtain ⟨hre, hdb⟩ := hret
      subst r1
      subst self1
      refine ⟨⟨(fun x h => by cases hh.1 x h), fun x h => ?_⟩, hd⟩
      obtain ⟨y, hy, hr⟩ := hh.2 x h
      cases hy
      exact ⟨e', rfl, he.trans hr⟩

end Keystore2Verify.DatabaseKeystoreDb

namespace keystore2.database.KeystoreDB
open Aeneas Aeneas.Std Result
open Keystore2Verify Keystore2Verify.Externals Keystore2Verify.DatabaseKeystoreDb
open Keystore2Verify.Permission (KeyDesc)
open database.KeystoreDB.load_key_descriptor.closure.Insts renaming
  CoreOpsFunctionFnTupleShared1TransactionResultPairBoolOptionKeyDescriptorError → descriptorFn

/-- **Spec theorem for
`keystore2::database::{keystore2::database::KeystoreDB}::load_key_descriptor`**

boundary(KeystoreDB::with_transaction): `with_transaction` is left opaque by extraction, so the
`ContextOutcome` against the first-attempt result `r0` and `DbFrame` come from its contract
(`WithTransactionContract`), while `load_key_descriptor` proves the watchdog call, deferred
transaction wiring with `key_id`, `ks_err!()` formatting, and outer `anyhow::Context::context`
root-cause preservation.
dropped effect: the rollback of the transaction when dropped after a closure error or failed
commit is not represented (idealisation I1).
message text not specified (idealisation I6).
conditional: when `watch` returns `w` (whose drop returns), `self.conn` is a keystore2 connection,
the first attempt of `with_transaction` is final with result `r0` (`TxFirstAttempt`), and
`with_transaction` returns a pair whose error (if any) has a walkable cause chain,
`load_key_descriptor` returns `(r1, self1)` where `r1` is `r0` with context messages added on
errors (`ContextOutcome root r0 r1`) and `self1` preserves `self.gc` and `self.perboot`
(`DbFrame`).
Intent: database.rs:3032-3054 (`load_key_descriptor` loads a key's descriptor by `key_id` in a
deferred transaction and wraps errors with `ks_err!()`), database.rs:823-827 (`DbFrame`), and
database/tests.rs:2830-2843. -/
@[step]
theorem load_key_descriptor_spec (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (code : anyhow.Error → SqliteRootCode)
    (begin : database.KeystoreDB → database.TransactionBehavior →
      core.result.Result rusqlite.transaction.Transaction anyhow.Error)
    (commit : TxCommit) (drops : watchdog_rs.WatchPoint → Prop)
    (dropsTx : rusqlite.transaction.Transaction → Prop) (stock : rusqlite.Connection → Prop)
    (self : database.KeystoreDB) (key_id : Std.I64)
    (w : Option watchdog_rs.WatchPoint)
    (r0 : core.result.Result (Option KeyDesc) anyhow.Error)
    (hwt : WithTransactionContract walks code begin commit drops dropsTx stock root)
    (hwatch : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_descriptor") = ok w)
    (hwdrop : WatchDropReturns drops w) (hconn : KeystoreConn stock self.conn)
    (hfirst : TxFirstAttempt walks code begin commit drops descriptorFn key_id
      self database.TransactionBehavior.Deferred r0)
    (htx : with_transaction descriptorFn self .Deferred key_id
      ⦃ ((r : core.result.Result (Option KeyDesc) anyhow.Error),
          (_db1 : database.KeystoreDB)) =>
        ∀ e, r = .Err e → walks e ⦄)
    (hfmt : AllocFmtFormatSpec) (hargs : CoreFmtArgumentsFromStrNonconstSpec)
    (hctx : ExternalsMore.AnyWalkedCtxSpec walks root (Option KeyDesc)) :
    load_key_descriptor self key_id ⦃
        ((r1 : core.result.Result (Option KeyDesc) anyhow.Error),
          (self1 : database.KeystoreDB)) =>
      ContextOutcome root r0 r1 ∧ DbFrame self self1 ⦄ := by
  have _ := hwdrop
  unfold load_key_descriptor
  have hw_spec : watchdog_helper.watchdog.watch (toStr "KeystoreDB::load_key_descriptor")
      ⦃ fun _ => True ⦄ := Keystore2Verify.SpecStyle.spec_of_ok hwatch trivial
  step with hw_spec
  step with Keystore2Verify.StepAdapters.spec_with_eq htx as ⟨r, self1, hteq, hwalk⟩
  step*
  have hc := hwt.2.2.2.1 self .Deferred key_id hconn
  have hh := hc.1 r0 hfirst r self1 hteq
  have hd := hc.2.1 r self1 hteq
  cases r with
  | Ok value =>
    have hx : core.result.Result.Insts.AnyhowContext.context
        anyhow.Error.Insts.AnyhowContextExtStdError alloc.string.String.Insts.CoreFmtDisplay
        (core.result.Result.Ok value) s1
        ⦃ (res : core.result.Result (Option KeyDesc) anyhow.Error) =>
          res = .Ok value ⦄ := by
      rw [hctx.1 (Or.inl rfl) value s1, WP.spec_ok]
    step with hx as ⟨r1, hr1⟩
    subst hr1
    exact ⟨⟨fun x h => hh.1 x h, fun e h => (hh.2 e h).elim fun _ h' => by cases h'.1⟩, hd⟩
  | Err e =>
    obtain ⟨e', hx, he⟩ := hctx.2 e s1 (hwalk e rfl)
    have hctx_spec : core.result.Result.Insts.AnyhowContext.context
        anyhow.Error.Insts.AnyhowContextExtStdError alloc.string.String.Insts.CoreFmtDisplay
        (core.result.Result.Err e) s1
        ⦃ (res : core.result.Result (Option KeyDesc) anyhow.Error) =>
          res = .Err e' ⦄ := by
      rw [hx, WP.spec_ok]
    step with hctx_spec as ⟨r1, hr1⟩
    subst hr1
    refine ⟨⟨(fun x h => by cases hh.1 x h), fun x h => ?_⟩, hd⟩
    obtain ⟨y, hy, hr⟩ := hh.2 x h
    cases hy
    exact ⟨e', rfl, he.trans hr⟩

end keystore2.database.KeystoreDB
