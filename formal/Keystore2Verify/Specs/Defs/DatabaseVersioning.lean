/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore

/-!
# Definitions for the statements about `database/versioning.rs`

`update_version` adds a context to the error of a `rusqlite` call. The definitions below name
that call of `context` as an instance of the shared assumption, and the arguments of the SQL
call. Nothing here is an axiom.
-/

namespace Keystore2Verify.DatabaseVersioning
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open core.result.Result.Insts.AnyhowContext
open anyhow.context.ext.StdError
open rusqlite.error.Error.Insts renaming CoreErrorError → rusqliteErrorError

/-- The shared assumption about an external function, `ExternalsMore.WalkedContextAssumption`,
for the call `Result::context` on the result of `Connection::execute`: an `Ok n` stays `Ok n`, and
an `Err x` of `rusqlite::Error` whose cause chain can be walked (`walksSql x`: the walk ends in
finitely many normally returning steps and gives the same causes on every walk) becomes an error
whose root class is `rootSql x`. The classifier `rootSql` is a parameter: a `rusqlite::Error` can
wrap another error (for example a boxed conversion failure), so its class is not fixed; a wrapped
error whose `source` never ends or answers differently between walks is outside the domain
(idealisation I3). The message type is `&str`. A call that blocks forever (the capture of a
backtrace for the new error, waiting on a lock that another thread never releases) does not
return: nothing is stated about it (idealisation I7).
It is the only translated call of `context` at this instance (a `usize` result, a `rusqlite::Error`
and a `&str` message).
Domain: `rusqlite` errors whose cause chain can be walked; call sites: database/versioning.rs:68. -/
abbrev RusqliteCtxSpec (walksSql : rusqlite.error.Error → Prop)
    (rootSql : rusqlite.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot) : Prop :=
  ExternalsMore.WalkedContextAssumption walksSql rootSql root
    (context (T := Std.Usize) (Blanket rusqliteErrorError)
      (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay))

/-- The parameters of the SQL call in `update_version`: the one value `new_version`. -/
noncomputable def updateParams (new_version : Std.U32) :=
  Array.to_slice (Array.make 1#usize [Dyn.mk _ U32.Insts.RusqliteTypesTo_sqlToSql new_version])

/-- The call of `Connection::execute` in `update_version`, on the connection `c`. -/
noncomputable def updateExecute (c : rusqlite.Connection) (new_version : Std.U32) :=
  rusqlite.Connection.execute Shared0SliceShared1P.Insts.RusqliteParamsParams c
    (toStr "UPDATE persistent.version SET version = ? WHERE id = 0;") (updateParams new_version)

/-- `anyhow::__private::format_err`: the shared assumption about this external function,
`ExternalsMore.AnyhowFormatErrSpec`: an error that the call returns has the class `other`. The
statement takes the outcome of its call, on the literal "In update_version: No rows were updated.",
as a hypothesis.
Domain: errors that the call returns; call sites: database/versioning.rs:72. -/
abbrev AnyhowFormatErrSpec (root : anyhow.Error → ErrRoot) : Prop :=
  ExternalsMore.AnyhowFormatErrSpec root

/-- `anyhow::__private::must_use` never panics and returns its argument: the shared assumption
about this external function, `ExternalsMore.AnyhowMustUseSpec`.
Domain: every `anyhow::Error`; call sites: database/versioning.rs:72. -/
abbrev AnyhowMustUseSpec : Prop := ExternalsMore.AnyhowMustUseSpec

end Keystore2Verify.DatabaseVersioning
