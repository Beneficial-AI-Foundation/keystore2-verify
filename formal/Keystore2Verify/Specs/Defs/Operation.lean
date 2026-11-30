import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore

/-!
# Definitions for the statements about `operation.rs`

The assumptions about three external functions that the paths of `check_input_length` and
`OperationDb::get` evaluate. Nothing here is an axiom.
-/

namespace Keystore2Verify.Operation
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open operation.OperationDb.get.closure.Insts
  renaming CoreOpsFunctionFnOnceTupleShared0WeakOperationGlobalOptionArcOperation → getClosure

/-- Assumption about an external function, over the function `new`: for every marker `t` and
keystore2 error `x`, `new t x` never panics, and the error it returns has the root cause `x`, of
class `ErrRoot.ks x`. This is the macro `anyhow!(x)` for an error type that implements
`std::error::Error` and has no `source`: it calls `Error::from_std`. Idealisation: allocation
never fails. The error type `Err` is a parameter so that a model can choose it; the closed
instance takes `anyhow::Error`.
Record `ks2-ext-anyhow-kind-trait-new`.
Domain: every marker and keystore2 error; call sites: all translated uses (not restricted). -/
def AnyhowKindTraitNewAssumption {Err : Type} (root : Err → ErrRoot)
    (new : anyhow.kind.Trait → error.Error → Result Err) : Prop :=
  ∀ (t : anyhow.kind.Trait) (x : error.Error),
    ∃ e, new t x = ok e ∧ root e = ErrRoot.ks x

/-- The closed instance of `AnyhowKindTraitNewAssumption` for `anyhow::kind::Trait::new` at the
conversion that `anyhow!` uses (record `ks2-ext-anyhow-kind-trait-new`). Source: `anyhow` 1.0.102,
src/kind.rs:89-97 (`error.into()`) and src/error.rs:674-683 (`From<E> for Error`: the error becomes
the first and last element of the cause chain, since a keystore2 error has no source). The
translated call is the `anyhow!` of `check_input_length` (operation.rs:360).
Domain: every marker and keystore2 error; call sites: all translated uses (not restricted). -/
def AnyhowKindTraitNewSpec (root : anyhow.Error → ErrRoot) : Prop :=
  AnyhowKindTraitNewAssumption root (anyhow.kind.Trait.new
    (core.convert.IntoFrom (anyhow.Error.Insts.CoreConvertFrom error.Error.Insts.CoreErrorError)))

/-- Assumption about an external function, over the function `must_use`: the call never panics and
returns its argument.
Domain: every `anyhow::Error`; call sites: all translated uses (not restricted). -/
def AnyhowMustUseAssumption (must_use : anyhow.Error → Result anyhow.Error) : Prop :=
  ∀ e : anyhow.Error, must_use e = ok e

/-- `anyhow::__private::must_use` never panics and returns its argument: the shared assumption about
this external function, `ExternalsMore.AnyhowMustUseSpec`.
Domain: every `anyhow::Error`; call sites: all translated uses (not restricted). -/
abbrev AnyhowMustUseSpec : Prop := ExternalsMore.AnyhowMustUseSpec

/-- The closed instance of the shared assumption `ExternalsMore.OptionAndThenAssumption` for
`Option::and_then` at the closure of `OperationDb::get` (record
`ks2-ext-core-option-option-and-then`). The closure captures nothing (`DropSafe.captureless`).
Domain: the closure of `OperationDb::get`; call sites: operation.rs:596. -/
def OptionAndThenSpec : Prop :=
  ExternalsMore.OptionAndThenAssumption getClosure (core.option.Option.and_then getClosure)

end Keystore2Verify.Operation
