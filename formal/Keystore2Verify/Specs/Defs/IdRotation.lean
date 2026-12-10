import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Specs.Defs.LegacyBlob
import Keystore2Verify.Specs.Defs.Database

/-!
# Definitions for the statements about `id_rotation.rs`

The `context` calls of `had_factory_reset_since_id_rotation`, the start of the current ID rotation
period, and the assumptions about external functions that it needs beyond those of `Database.lean`
(`Option::context`, `PathBuf::clone`, `u32::try_from(u128)` and the order of `SystemTime`).
Nothing here is an axiom.
-/

namespace Keystore2Verify.IdRotation
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open core.result.Result.Insts.AnyhowContext
open anyhow.context.ext.StdError
open alloc.string.String.Insts renaming CoreFmtDisplay → StringDisplay

/-- The `context` assumption at the call `result.context(s)` where `result` holds an
`io::Error` and a value of type `T`, and `s` is a `String`: the shared assumption
`ExternalsMore.IoContextAssumption`. The class of the new error is the class `rootIo x` of the
root cause of the `io::Error` `x`, stated only for an error that a `std::fs` call of keystore2
returned (`ExternalsMore.IoFromFs`); `ExternalsMore.IoRootSpec` gives the class `other` for it.
The sites below are the calls where the statements about `had_factory_reset_since_id_rotation`
take it; the statements about `legacy_blob.rs` take the same instance as `LegacyBlob.IoErrCtxSpec`
at their own calls.
Domain: errors in `IoFromFs` and every `T`; call sites: id_rotation.rs:76, 83, 86. -/
abbrev IoCtxAssumption (rootIo : core.io.error.Error → ErrRoot) (root : anyhow.Error → ErrRoot)
    (T : Type) : Prop :=
  ExternalsMore.IoContextAssumption rootIo root
    (context (T := T) (Blanket core.io.error.Error.Insts.CoreErrorError) StringDisplay)

/-- The `context` assumption at the call `result.context(s)` where `result` holds a
`SystemTimeError` and a value of type `T`, and `s` is a `String`. The root cause is observed only
as `ErrRoot.other`.
Domain: every `SystemTimeError` (it has no source) and every `T`;
call sites: all translated uses (not restricted). -/
abbrev SystemTimeCtxAssumption (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ResultContextLaw (fun _ => ErrRoot.other) root
    (context (T := T) (Blanket std.time.SystemTimeError.Insts.CoreErrorError) StringDisplay)

/-- Assumption about an external function: `Option::context` with a `String` message (record
`ks2-ext-core-option-option-insts-anyhowcontexttnever-context`). Over the function `ctx`: `ctx`
never panics, it keeps a `Some v` as `Ok v`, and turns `None` into an error whose root cause is
`ErrRoot.other` (the error has only the message). Idealisation: allocation never fails.
The `Some` clause requires that the drop of this message returns.
The error type `Err` is a parameter so that a model can choose it; the closed instance takes
`anyhow::Error`.
Domain: every option and message; call sites: id_rotation.rs:73-74. -/
def OptionContextAssumption {T C Err : Type} (root : Err → ErrRoot) (drops : C → Prop)
    (ctx : Option T → C → Result (core.result.Result T Err)) : Prop :=
  (∀ v c, drops c → ctx (some v) c = ok (.Ok v)) ∧
  (∀ c, ∃ e, ctx none c = ok (.Err e) ∧ root e = ErrRoot.other)

/-- The closed instance of `OptionContextAssumption` at the call of
`had_factory_reset_since_id_rotation`: `Option<SystemTime>` and a `String` message, whose drop runs
no code that can panic. Source: `anyhow` 1.0.102, src/context.rs:91-101 (`Some(ok)` gives
`Ok(ok)` and drops the message; `None` gives `Error::construct_from_display`, an error with no
source).
Record `ks2-ext-core-option-option-insts-anyhowcontexttnever-context`.
Domain: `Option<SystemTime>` with a `String` message;
call sites: id_rotation.rs:73-74. -/
def OptionContextSpec (root : anyhow.Error → ErrRoot) : Prop :=
  OptionContextAssumption (T := std.time.SystemTime) root (fun _ => True)
    (core.option.Option.Insts.AnyhowContextTNever.context StringDisplay)

/-- The call `fs::metadata(timestamp_path)`. -/
noncomputable abbrev statTimestamp (self : id_rotation.IdRotationState) :=
  std.fs.metadata (Shared0T.Insts.CoreConvertAsRef std.path.PathBuf.Insts.CoreConvertAsRefPath)
    self.timestamp_path

/-- The call `File::create(timestamp_path)`. -/
noncomputable abbrev createTimestamp (self : id_rotation.IdRotationState) :=
  std.fs.File.create (Shared0T.Insts.CoreConvertAsRef std.path.PathBuf.Insts.CoreConvertAsRefPath)
    self.timestamp_path

/-- The ID rotation period, `ID_ROTATION_PERIOD` (id_rotation.rs:31), in milliseconds: thirty days.
-/
def rotationPeriodMillis : Nat := 2592000000

/-- The index of the ID rotation period of a creation time that is `n ≥ 0` nanoseconds after the
epoch: its whole milliseconds divided by the period, dropping the remainder (the temporal counter
of id_rotation.rs:59-62). -/
def periodsSince (n : Int) : Nat := n.toNat / 1000000 / rotationPeriodMillis

/-- The start of the ID rotation period of a creation time `n ≥ 0` nanoseconds after the epoch, in
nanoseconds after the epoch: the index of its period times the period. -/
def periodStart (n : Int) : Int := (periodsSince n * rotationPeriodMillis * 1000000 : Nat)

/-- The shape of an assumption about `u32::try_from(u128)`: the conversion never panics; it keeps a
value that fits in a `u32` and returns an error otherwise.
Domain: every `u128`; call sites: id_rotation.rs:72 (through `U32TryFromU128Spec`). -/
def U32TryFromU128Assumption
    (try_from : Std.U128 → Result (core.result.Result Std.U32 core.num.error.TryFromIntError)) :
    Prop :=
  ∀ m : Std.U128,
    (m.val ≤ Std.U32.max → ∃ v, try_from m = ok (.Ok v) ∧ v.val = m.val) ∧
    (Std.U32.max < m.val → ∃ e, try_from m = ok (.Err e))

/-- Assumption about an external function: `u32::try_from(u128)` (record
`ks2-ext-u32-insts-coreconverttryfromu128tryfrominterror-try-from`). It is
`U32TryFromU128Assumption` at the extracted symbol. Source: `core/src/convert/num.rs`, the checked
`TryFrom` between integer types (`Ok` when the value is at most `u32::MAX`, else
`Err(TryFromIntError(()))`).
Domain: every `u128`; call sites: all translated uses (not restricted). -/
def U32TryFromU128Spec : Prop :=
  U32TryFromU128Assumption U32.Insts.CoreConvertTryFromU128TryFromIntError.try_from

/-- The shape of an assumption about the `partial_cmp` of `SystemTime`, over a type `Tm` of times,
the observation `nanos` of a time in nanoseconds since the epoch and the function `partial_cmp`: it
never panics and returns `Some` of the order of the two times.
Domain: every pair of times; call sites: id_rotation.rs:78 (through `SystemTimePartialCmpSpec`). -/
def SystemTimePartialCmpAssumption {Tm : Type} (nanos : Tm → Int)
    (partial_cmp : Tm → Tm → Result (Option Ordering)) : Prop :=
  ∀ a b, partial_cmp a b = ok (some (compare (nanos a) (nanos b)))

/-- Assumption about an external function: `PartialOrd::partial_cmp` of `SystemTime` (record
`ks2-ext-std-time-systemtime-insts-corecmppartialordsystemtime-partial-cmp`). It is
`SystemTimePartialCmpAssumption` at the extracted symbol, with the observation `nanos` of
`Database.lean`. Target assumption: Android is a Unix target. Source:
`std/src/sys/pal/unix/time.rs`, the derived order of `Timespec` (seconds, then nanoseconds in
`0..10^9`), which is the order of the
times in nanoseconds. `<=` is the trait's default `le`, which calls this function.
Domain: every pair of times; call sites: all translated uses (not restricted). -/
def SystemTimePartialCmpSpec (nanos : std.time.SystemTime → Int) : Prop :=
  SystemTimePartialCmpAssumption nanos
    std.time.SystemTime.Insts.CoreCmpPartialOrdSystemTime.partial_cmp

/-- Assumption about an external function, over the function `clone` and an observation `view` of
a path (for example its components): `clone p` never panics and returns a path with the same
observation. Idealisation: allocation never fails.
Record `ks2-ext-std-path-pathbuf-insts-corecloneclone-clone`.
Domain: every path; call sites: all translated uses (not restricted). -/
def PathBufCloneAssumption {β : Type} (view : std.path.PathBuf → β)
    (clone : std.path.PathBuf → Result std.path.PathBuf) : Prop :=
  ∀ p, ∃ q, clone p = ok q ∧ view q = view p

/-- The closed instance of `PathBufCloneAssumption` for `PathBuf::clone` (record
`ks2-ext-std-path-pathbuf-insts-corecloneclone-clone`). The calls are the derived `Clone` of
`IdRotationState` (id_rotation.rs:37) and the clones of the base path in legacy_blob.rs.
Domain: every path; call sites: all translated uses (not restricted). -/
def PathBufCloneSpec {β : Type} (view : std.path.PathBuf → β) : Prop :=
  PathBufCloneAssumption view std.path.PathBuf.Insts.CoreCloneClone.clone

end Keystore2Verify.IdRotation
