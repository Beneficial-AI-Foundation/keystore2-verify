/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
module
public import Keystore2Verify.Extraction.Keystore2
public import Mathlib.Data.Nat.Digits.Defs

/-!
# Assumptions about external functions

The translation of keystore2 declares some functions only by their type (an `axiom`). Lean knows
nothing about what such a function returns. This file states what we assume about them. It
contains definitions only: nothing here is an axiom and nothing is proved.

Each assumption is a `Prop`. Some are parameterized by a function; others constrain a concrete
symbol. A theorem about keystore2 takes the assumptions it needs as explicit hypotheses.

* An assumption that needs a shared observation of an opaque type takes it as a parameter: a view
  `VecDeque → List` for the queue, a classifier `root` for `anyhow::Error`. Such an assumption has
  no closed instance.
* Closed instances named `...Spec` refer to the corresponding extracted symbols.

The comments distinguish Rust behavior on valid inputs from target assumptions and stronger
model idealisations. These hypotheses have not been discharged for a running system:

* **idealisation: allocation never fails.** The real process aborts when memory runs out. An
  assumption with this label says the call does not fail.
* **idealisation: formatting never panics.** No `Display` or `Debug` implementation reached by
  the verified code returns an error or panics, and no writer panics. The assumption is stated for
  every argument, which is stronger than the real library.
* **idealisation: destruction never panics.** Dropping an element or an unused context does not
  panic.
* **idealisation: logging never panics.** Effects of logging are not modelled.
* **target assumption.** The spec depends on the target machine.

An external call is a Lean function application. Equal arguments (including any explicit state)
give the same result; policy, randomness or resource outcomes that change between identical calls
are not represented. This is a limit of the model, not a determinism claim about a running
Android system.

For `Result (core.result.Result T E)`, `ok (.Err e)` returns a Rust error; `fail x` is an
outer Aeneas failure. Its source interpretation depends on the operation and constructor. An
unconstrained opaque failure need not represent a Rust panic. Neither case is divergence.
-/

@[expose] public section

open Aeneas Aeneas.Std Result keystore2

namespace Keystore2Verify.Externals

/-! Short names for the axioms below, so that no identifier has more than two dots. -/

open keystore2.core.fmt.Arguments renaming from_str_nonconst → argumentsFromStr
open keystore2.log.Level.Insts.CoreCmpPartialOrdLevelFilter renaming partial_cmp → levelPartialCmp
open keystore2.core.panic.location renaming Location → LogLocation
open keystore2.log.__private_api.GlobalLogger.Insts renaming LogLog → globalLoggerLog
open keystore2.core.num.U32 renaming from_ne_bytes → u32FromNeBytes
open keystore2.core.num.I32 renaming from_ne_bytes → i32FromNeBytes
open keystore2.core.num.I64 renaming from_ne_bytes → i64FromNeBytes
open keystore2.core.slice.Slice renaming first → sliceFirst
open keystore2.alloc.vec.Vec renaming truncate → vecTruncate
open keystore2.Shared0Slice.Insts.CoreCmpPartialEqVec renaming ne → sliceVecNe
open keystore2.keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8 renaming
  deref → zvecDeref

/-! ## Shapes shared by several assumptions -/

/-- The function never panics, and always returns a value. Nothing is said about the value. -/
def TotalAssumption {A B : Type} (f : A → Result B) : Prop :=
  ∀ a, ∃ b, f a = ok b

/-- Same as `TotalAssumption`, for a function of two arguments. -/
def Total2Assumption {A B C : Type} (f : A → B → Result C) : Prop :=
  ∀ a b, ∃ c, f a b = ok c

/-! ## anyhow

The model observes an opaque `anyhow::Error` only through `root`, which classifies its root
cause (`keystore2/src/error.rs`: `e.root_cause().downcast_ref::<Error>()`). Binder can also return
formatted error text. The assumptions say nothing about that text, backtraces or equality of
errors. Source: `anyhow` 1.0.102, `src/error.rs` and `src/context.rs`.
-/

/-- The root-cause class of an `anyhow::Error`. One constructor for each error type that keystore2
code downcasts to and that the four verified files wrap. All other types are `other`. -/
inductive ErrRoot where
  /-- `keystore2::error::Error` -/
  | ks (e : error.Error)
  /-- `keystore2_selinux::Error` -/
  | selinux (e : keystore2_selinux.Error)
  /-- `keystore2_crypto::error::Error` -/
  | crypto (e : keystore2_crypto.error.Error)
  /-- any other error type -/
  | other

/-- Assumption for `anyhow::Error::new` (register record `ks2-ext-anyhow-error-error-new`).
`new x` never panics, and the error it returns has the root cause `x`. The class of `x` is
`wrap x`: use `ErrRoot.ks`, `ErrRoot.selinux` or `ErrRoot.crypto` for the three wrapped types.
Idealisation: allocation never fails. Source: `anyhow` `Error::new` and `Error::from_std`.
It holds for these types because none of them has a `source`: for the variants that wrap
another error, `#[error(transparent)]` hands `source` on to a type without one. -/
def ErrorNewAssumption {Err E : Type} (root : Err → ErrRoot) (wrap : E → ErrRoot)
    (new : E → Result Err) : Prop :=
  ∀ x, ∃ e, new x = ok e ∧ root e = wrap x

/-- Assumption for `From<E> for anyhow::Error` (register record
`ks2-ext-anyhow-error-insts-coreconvertfrom-from`).
Same content as `ErrorNewAssumption`: `from x` never panics and the root cause is `x`.
Idealisation: allocation never fails. Source: `anyhow` `impl From<E> for Error`, which calls
`Error::from_std`. -/
def ErrorFromAssumption {Err E : Type} (root : Err → ErrRoot) (wrap : E → ErrRoot)
    (from_ : E → Result Err) : Prop :=
  ErrorNewAssumption root wrap from_

/-- Assumption for `anyhow::Error::context` (register record `ks2-ext-anyhow-error-error-context`).
`context e c` never panics. The new error has the same root cause as `e`.
Idealisation: allocation never fails. The context is moved into the new error, not dropped.
Source: `anyhow` `Error::context`, which wraps the error in a `ContextError` whose `source` is
`e`. -/
def ErrorContextAssumption {Err C : Type} (root : Err → ErrRoot)
    (context : Err → C → Result Err) : Prop :=
  ∀ e c, ∃ e', context e c = ok e' ∧ root e' = root e

/-- Assumption for `StdError::ext_context` on `anyhow::Error` (register record
`ks2-ext-anyhow-error-insts-anyhowcontextextstderror-ext-context`).
`ext_context e c` never panics. The new error has the same root cause as `e`.
Idealisation: allocation never fails. The context is moved into the new error, not dropped.
Source: `anyhow` `src/context.rs`, where this method calls `Error::context`.
Only the joint consistency statement `anyhow_assumptions_satisfiable` uses this assumption. The
statements about the four Rust files take no hypothesis about this method. -/
def ExtContextErrorAssumption {Err C : Type} (root : Err → ErrRoot)
    (ext_context : Err → C → Result Err) : Prop :=
  ErrorContextAssumption root ext_context

/-- Assumption for `StdError::ext_context` on a standard error type (register record
`ks2-ext-anyhow-context-ext-stderror-blanket-ext-context`).
`ext_context x c` never panics. The new error has the root cause `x`, of class `wrap x`.
Idealisation: allocation never fails. The context is moved into the new error, not dropped.
Source: `anyhow` `src/context.rs`, where this method calls `Error::from_context`.
Only the joint consistency statement `anyhow_assumptions_satisfiable` uses this assumption. The
statements about the four Rust files take no hypothesis about this method. -/
def ExtContextBlanketAssumption {Err E C : Type} (root : Err → ErrRoot) (wrap : E → ErrRoot)
    (ext_context : E → C → Result Err) : Prop :=
  ∀ x c, ∃ e, ext_context x c = ok e ∧ root e = wrap x

/-- Assumption for `anyhow::Context::context` on a `Result` (register record
`ks2-ext-core-result-result-insts-anyhowcontext-context`).
The call never panics. An `Ok v` stays `Ok v`. An `Err x` becomes an `Err e` whose class is
`rootE x`: `rootE` is `root` when the input error is an `anyhow::Error`, and `wrap` when it is a
wrapped standard error type.
Idealisation: allocation never fails.
Idealisation: destruction never panics. On the `Ok` branch Rust drops the unused context, and a
destructor may panic in general. The verified code passes two context types: `&'static str`
literals and `String` values built by `format!`. Neither can panic when dropped: assert the
assumption only for these two.
Source: `anyhow` `src/context.rs`, `impl Context for Result`. -/
def ResultContextAssumption {T E Err C : Type} (rootE : E → ErrRoot) (root : Err → ErrRoot)
    (context : core.result.Result T E → C → Result (core.result.Result T Err)) : Prop :=
  (∀ v c, context (.Ok v) c = ok (.Ok v)) ∧
  (∀ x c, ∃ e, context (.Err x) c = ok (.Err e) ∧ root e = rootE x)

/-! ## Formatting

Used by the `ks_err!` and `bloberr!` macros and by `format!`.

The model of formatting is small. In the Aeneas library `core.fmt.Arguments` and
`core.fmt.rt.Argument` are `Unit`, and the argument constructors (`Argument.new_debug`,
`new_display` and the others) drop the `Debug` or `Display` implementation they receive. So the
translated code never calls a `fmt` function of any type. The text that formatting produces, and
every effect of formatting, are outside the model. The assumptions here do not constrain the output
text. Because the arguments are erased, no assumption can state the relation between the Rust input
and the text.

The only formatting assumptions that a statement can need are that `alloc::fmt::format` and
`Arguments::from_str_nonconst` do not panic, because the translated code calls both. The assumption
for `format` carries the label **idealisation: formatting never panics**. Real `format` panics when
a `Display` or `Debug` implementation returns an error or panics. The assumption holds for every
argument, so it says more than the library does. It is true of the code under verification, where
all implementations are derived or are those of integers, `str`, `String` and the error types, and
the writer is a `String`. -/

/-- Assumption for `alloc::fmt::format` (register record `ks2-ext-alloc-fmt-format`).
`format a` never panics.
Idealisation: formatting never panics (see the group comment), and allocation never fails. -/
def AllocFmtFormatSpec : Prop := TotalAssumption alloc.fmt.format

/-- Assumption for `core::fmt::Arguments::from_str_nonconst` (register record
`ks2-ext-core-fmt-arguments-from-str-nonconst`).
`from_str_nonconst s` never panics. It builds a value on the stack and does not allocate. -/
def CoreFmtArgumentsFromStrNonconstSpec : Prop := TotalAssumption argumentsFromStr

/-! ## log

The `log::error!` and `log::warn!` expansions. Idealisation for every assumption of this group: a
logging call never panics. Effects (the text written to the log, the current maximum level) are
not modelled, and two calls are not compared. Source: `log` 0.4.29, `src/lib.rs` and
`src/__private_api.rs`. -/

/-- Assumption for `log::max_level` (register record `ks2-ext-log-max-level`).
The call returns a level and does not panic. Which level is not stated: it is the current
setting of the logger. Idealisation: logging never panics; effects are not modelled. -/
def LogMaxLevelSpec : Prop := ∃ l, log.max_level = ok l

/-- Assumption for the comparison of `Level` with `LevelFilter` (register record
`ks2-ext-log-level-insts-corecmppartialordlevelfilter-partial-cmp`).
`partial_cmp` never panics. The order itself is not stated. Idealisation: logging never panics;
effects are not modelled. -/
def LogLevelPartialCmpSpec : Prop :=
  Total2Assumption levelPartialCmp

/-- Assumption for `log::__private_api::loc` (register record `ks2-ext-log-private-api-loc`).
The call returns a location and does not panic. Idealisation: logging never panics;
effects are not modelled. -/
def LogLocSpec : Prop := ∃ l, log.__private_api.loc = ok l

/-- Assumption for `log::__private_api::log` (register record `ks2-ext-log-private-api-log`).
For the global logger and no key-value pairs, which is what the macros use, the call returns
`()` and does not panic. Idealisation: logging never panics; effects are not modelled. -/
def LogPrivateApiLogSpec : Prop :=
  ∀ (l : log.__private_api.GlobalLogger) (a : core.fmt.Arguments) (lv : log.Level)
    (t : Str × Str × LogLocation),
    log.__private_api.log Tuple.Insts.Log__private_apiSealedKVs
      globalLoggerLog l a lv t () = ok ()

/-! ## VecDeque

Observation: `VecDeque T A` is an opaque type. The view `view : Q → List T` gives the elements,
front of the queue first. Source: Rust standard library documentation of
`alloc::collections::VecDeque`. A theorem takes the view `view` once and passes it to every
assumption. -/

/-- Assumption for `VecDeque::new` (the register record is on `ZVecQueueNewSpec`).
`new` never panics, and the queue it returns is empty. `new` does not allocate. -/
def VecDequeNewAssumption {Q T : Type} (view : Q → List T) (new : Result Q) : Prop :=
  ∃ q, new = ok q ∧ view q = []

/-- Assumption for `VecDeque::len` (the register record is on `ZVecQueueLenSpec`).
`len` never panics and returns the number of elements. -/
def VecDequeLenAssumption {Q T : Type} (view : Q → List T) (len : Q → Result Std.Usize) : Prop :=
  ∀ q, ∃ n, len q = ok n ∧ n.val = (view q).length

/-- Assumption for `VecDeque::is_empty` (the register record is on `ZVecQueueIsEmptySpec`).
`is_empty` never panics. It returns `true` exactly when the queue has no element. -/
def VecDequeIsEmptyAssumption {Q T : Type} (view : Q → List T)
    (is_empty : Q → Result Bool) : Prop :=
  ∀ q, ∃ b, is_empty q = ok b ∧ (b = true ↔ view q = [])

/-- Assumption for `VecDeque::clear` (the register record is on `ZVecQueueClearSpec`).
`clear` never panics. The queue it returns is empty. The Lean function returns the new queue.
Idealisation: destruction never panics. `clear` drops the elements, and a destructor may panic
in general. The element type in the verified code is `ZVec`, whose `drop` overwrites the buffer
and calls `munlock`; an `munlock` error is only logged. -/
def VecDequeClearAssumption {Q T : Type} (view : Q → List T) (clear : Q → Result Q) : Prop :=
  ∀ q, ∃ q', clear q = ok q' ∧ view q' = []

/-- The length below which `push_back` is assumed to succeed: a 128th of the largest `usize`,
that is `2^57 - 1` on 64-bit targets.
The bound is justified only for small elements. When the queue is full, Rust doubles the
capacity, and it panics with "capacity overflow" if the new buffer would exceed `isize::MAX`
bytes. For `ZVec` (24 bytes, the element type of the verified code) the buffer then holds at
most `2 * 2^57 * 24 < 2^63` bytes, so the bound is safe. For an element of `s` bytes the bound
would have to be at most `isize::MAX / (2 * s)`: a larger element type needs a smaller one. -/
def queueBound : Nat := Std.Usize.max / 128

/-- Assumption for `VecDeque::push_back` (the register record is on `ZVecQueuePushBackSpec`).
If the queue has fewer than `queueBound` elements, `push_back q x` never panics, and the queue
it returns holds the old elements and then `x`. Nothing is said for longer queues: capacity
overflow is possible outside this sufficient bound. The bound keeps the assumptions consistent with
`len`, which returns a `usize`. Idealisation: allocation never fails.
The assumption is asserted of the real `push_back` only at the element type of the verified code,
`ZVec` with the global allocator (see `ZVecQueuePushBackSpec`). For a larger element type the
bound would have to be smaller (see `queueBound`); the abstract shape is kept for other types
only so that the consistency of the assumptions can be stated for every type. -/
def VecDequePushBackAssumption {Q T : Type} (view : Q → List T) (push_back : Q → T → Result Q) :
    Prop :=
  ∀ q x, (view q).length < queueBound →
    ∃ q', push_back q x = ok q' ∧ view q' = view q ++ [x]

/-- Assumption for `VecDeque::split_off` (the register record is on `ZVecQueueSplitOffSpec`).
`split_off q n` splits the queue at index `n`. If `n` is larger than the length, it panics
(`fail`). Otherwise it returns a pair. Following the Aeneas convention for `&mut self`, the first
component is the value Rust returns: the elements from index `n`. The second component is the
queue `q` after the call: the first `n` elements.
Idealisation: allocation never fails. -/
def VecDequeSplitOffAssumption {Q T : Type} (view : Q → List T)
    (split_off : Q → Std.Usize → Result (Q × Q)) : Prop :=
  (∀ q n, (view q).length < n.val → split_off q n = fail Error.panic) ∧
  (∀ q n, n.val ≤ (view q).length → ∃ tl hd, split_off q n = ok (tl, hd) ∧
    view tl = (view q).drop n.val ∧ view hd = (view q).take n.val)

/-! ## The queue of `ZVec`

The one real instance of the six queue assumptions asserted by this file: the field `cache` of
`BootLevelKeyCache` (`keystore2/src/boot_level_keys.rs`) has the type `VecDeque<ZVec>` with the
global allocator. `view` is the shared view, front of the queue first. -/

section ZVecQueue

open keystore2.alloc.collections.vec_deque

/-- The queue type of the field `cache` of `BootLevelKeyCache`. -/
abbrev ZVecQueue : Type :=
  VecDeque keystore2_crypto.zvec.ZVec alloc.alloc.Global

/-- Assumption for `VecDeque::new` for `ZVec` (register record
`ks2-ext-alloc-collections-vec-deque-vecdequetglobal-new`).
It is `VecDequeNewAssumption` at the real axiom;
see that assumption for what it says. -/
def ZVecQueueNewSpec (view : ZVecQueue → List keystore2_crypto.zvec.ZVec) : Prop :=
  VecDequeNewAssumption view (VecDequeTGlobal.new keystore2_crypto.zvec.ZVec)

/-- Assumption for `VecDeque::len` for `ZVec` (register record
`ks2-ext-alloc-collections-vec-deque-vecdeque-len`).
It is `VecDequeLenAssumption` at the real axiom;
see that assumption for what it says. -/
def ZVecQueueLenSpec (view : ZVecQueue → List keystore2_crypto.zvec.ZVec) : Prop :=
  VecDequeLenAssumption view VecDeque.len

/-- Assumption for `VecDeque::is_empty` for `ZVec` (register record
`ks2-ext-alloc-collections-vec-deque-vecdeque-is-empty`).
It is `VecDequeIsEmptyAssumption` at the real axiom;
see that assumption for what it says. -/
def ZVecQueueIsEmptySpec (view : ZVecQueue → List keystore2_crypto.zvec.ZVec) : Prop :=
  VecDequeIsEmptyAssumption view VecDeque.is_empty

/-- Assumption for `VecDeque::clear` for `ZVec` (register record
`ks2-ext-alloc-collections-vec-deque-vecdeque-clear`).
It is `VecDequeClearAssumption` at the real axiom;
see that assumption for what it says. -/
def ZVecQueueClearSpec (view : ZVecQueue → List keystore2_crypto.zvec.ZVec) : Prop :=
  VecDequeClearAssumption view VecDeque.clear

/-- Assumption for `VecDeque::push_back` for `ZVec` (register record
`ks2-ext-alloc-collections-vec-deque-vecdeque-push-back`).
It is `VecDequePushBackAssumption` at the real axiom;
see that assumption for what it says. -/
def ZVecQueuePushBackSpec (view : ZVecQueue → List keystore2_crypto.zvec.ZVec) : Prop :=
  VecDequePushBackAssumption view VecDeque.push_back

/-- Assumption for `VecDeque::split_off` for `ZVec` (register record
`ks2-ext-alloc-collections-vec-deque-vecdeque-split-off`).
It is `VecDequeSplitOffAssumption` at the real axiom;
see that assumption for what it says, with the clone instance of the global allocator. -/
def ZVecQueueSplitOffSpec (view : ZVecQueue → List keystore2_crypto.zvec.ZVec) : Prop :=
  VecDequeSplitOffAssumption view (VecDeque.split_off core.clone.CloneGlobal)

end ZVecQueue

/-! ## Standard library -/

/-- The little-endian number of a list of bytes, first byte least significant. -/
def leNat (bs : List Std.U8) : Nat := Nat.ofDigits 256 (bs.map (·.val))

/-- Assumption for `core::mem::size_of` (register record `ks2-ext-core-mem-size-of`).
For the types the code uses, the call never panics and gives the size in bytes: 4 for `u32`,
4 for `i32`, 8 for `i64`. Nothing is said for other types. -/
def SizeOfSpec (T : Type) (bytes : Nat) : Prop :=
  ∃ n, core.mem.size_of T = ok n ∧ n.val = bytes

/-- Assumption for `from_ne_bytes` on `n` bytes, as a shape: the call never panics and the value has
the little-endian bit pattern of the bytes. -/
def FromNeBytesAssumption {α : Type} (n : Std.Usize) (bv : α → BitVec (8 * n.val))
    (f : Array Std.U8 n → Result α) : Prop :=
  ∀ b, ∃ x, f b = ok x ∧ bv x = BitVec.ofNat (8 * n.val) (leNat b.val)

/-- Assumption for `u32::from_ne_bytes` (register record `ks2-ext-core-num-u32-from-ne-bytes`).
Target assumption (little-endian: aarch64 and x86_64 Android): the first byte is the least
significant. The call never panics. -/
def CoreNumU32FromNeBytesSpec : Prop :=
  FromNeBytesAssumption 4#usize (fun x => x.bv) u32FromNeBytes

/-- Assumption for `i32::from_ne_bytes` (register record `ks2-ext-core-num-i32-from-ne-bytes`).
Target assumption (little-endian: aarch64 and x86_64 Android): the first byte is the least
significant, and the value is the two's complement reading of the bit pattern. The call never
panics. -/
def CoreNumI32FromNeBytesSpec : Prop :=
  FromNeBytesAssumption 4#usize (fun x => x.bv) i32FromNeBytes

/-- Assumption for `i64::from_ne_bytes` (register record `ks2-ext-core-num-i64-from-ne-bytes`).
Target assumption (little-endian: aarch64 and x86_64 Android): the first byte is the least
significant, and the value is the two's complement reading of the bit pattern. The call never
panics. -/
def CoreNumI64FromNeBytesSpec : Prop :=
  FromNeBytesAssumption 8#usize (fun x => x.bv) i64FromNeBytes

/-- Assumption for `<[T]>::first` (register record `ks2-ext-core-slice-slice-first`).
For bytes: `first s` never panics. It returns the first byte, or `None` for an empty slice. -/
def CoreSliceFirstSpec : Prop :=
  ∀ s : Slice Std.U8, sliceFirst s = ok s.val.head?

/-- Assumption for `Vec::truncate` (register record `ks2-ext-alloc-vec-vec-truncate`).
For bytes: `truncate v n` never panics. It keeps the first `n` bytes (all of them if `n` is
larger than the length). It frees memory only. -/
def AllocVecTruncateSpec : Prop :=
  ∀ (v : alloc.vec.Vec Std.U8) (n : Std.Usize),
    ∃ w, vecTruncate alloc.alloc.Global v n = ok w ∧ w.val = v.val.take n.val

/-- Assumption for the inequality of a slice and a `Vec` (register record
`ks2-ext-shared0slice-insts-corecmppartialeqvec-ne`).
For bytes, with the global allocator: `ne s v` never panics. It returns `true` exactly when the
two byte sequences differ. -/
def Shared0SliceNeSpec : Prop :=
  ∀ (s : Slice Std.U8) (v : alloc.vec.Vec Std.U8),
    ∃ b, sliceVecNe alloc.alloc.Global core.cmp.PartialEqU8 s v
        = ok b ∧ (b = true ↔ s.val ≠ v.val)

/-! ## Crypto and SELinux helpers

Facts that hold for every successful call. Nothing is said about the outcome of a call, about
two calls, or about cryptographic strength: `generate_salt` and the key functions use random
data, and the helpers read the environment. Source: `keystore2/src/crypto/lib.rs`,
`keystore2/src/crypto/zvec.rs`, `keystore2/src/crypto/crypto.cpp`. -/

/- Deferred concrete contract for `ZVec::deref` (register record
`ks2-ext-keystore2-crypto-zvec-zvec-insts-coreopsderefderefsliceu8-deref`).
`deref` never panics: the slice `elems[0..len]` always fits, because `len` never exceeds the
size of the buffer.
No statement takes this contract as a hypothesis. -/

/- Deferred concrete contract for `Deref for keystore2_selinux::Context` (register record
`ks2-ext-keystore2-selinux-context-insts-coreopsderefderefcstr-deref`).
Total dereference would require a valid pointer. For `Raw p`, Rust's `Deref for
Context` requires a pointer to a valid, live, NUL-terminated C string. The Lean constructor
carries no proof of that condition. No concrete totality contract is assumed. -/

/-- Assumption for `hkdf_expand`, over the observation `deref` of a secret vector as a slice.
If `expand n prk info` returns `Ok z`, then `z` has exactly `n` bytes. Nothing is said when the
call returns `Err` or panics. -/
def HkdfExpandLenAssumption {Z : Type} (deref : Z → Result (Slice Std.U8))
    (expand : Std.Usize → Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result Z keystore2_crypto.error.Error)) : Prop :=
  ∀ n prk info z, expand n prk info = ok (.Ok z) → ∃ s, deref z = ok s ∧ s.length = n.val

/-- Assumption for `keystore2_crypto::hkdf_expand` (register record
`ks2-ext-keystore2-crypto-hkdf-expand`).
If the call returns `Ok z`, then `z` has the requested length. The view of `z` as a slice is the
`deref` axiom of `ZVec`. Source: `crypto/lib.rs`, `hkdf_expand`, which makes the vector with
`ZVec::new(out_len)`. -/
def KeystoreCryptoHkdfExpandSpec : Prop :=
  HkdfExpandLenAssumption zvecDeref
    keystore2_crypto.hkdf_expand

/-- Assumption for `hkdf_extract`, over the observation `deref` of a secret vector as a slice.
If `extract secret salt` returns `Ok z`, then `z` has 32 bytes, the output size of SHA-256.
Nothing is said when the call returns `Err` or panics. -/
def HkdfExtractLenAssumption {Z : Type} (deref : Z → Result (Slice Std.U8))
    (extract : Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result Z keystore2_crypto.error.Error)) : Prop :=
  ∀ secret salt z, extract secret salt = ok (.Ok z) → ∃ s, deref z = ok s ∧ s.length = 32

/- Deferred concrete contract for `keystore2_crypto::hkdf_extract` (register record
`ks2-ext-keystore2-crypto-hkdf-extract`).
If the call returns `Ok z`, then `z` has 32 bytes. The view of `z` as a slice is the `deref`
axiom of `ZVec`. Source: `crypto/lib.rs`, `hkdf_extract`, which shortens the buffer to the length
BoringSSL reports, and `crypto/crypto.cpp`, which fixes the digest to SHA-256. That the report
is 32 is a fact about BoringSSL, not about this repository.
No statement takes this contract as a hypothesis. -/

/-- Assumption for the result of a call that returns a salt. If the call returns `Ok s`, then `s`
has 16 bytes (`SALT_LENGTH`). Nothing is said when it returns `Err` or panics. -/
def SaltLenAssumption {E : Type}
    (gen : Result (core.result.Result (alloc.vec.Vec Std.U8) E)) : Prop :=
  ∀ s, gen = ok (.Ok s) → s.val.length = 16

/-- Assumption for `keystore2_crypto::generate_salt` (register record
`ks2-ext-keystore2-crypto-generate-salt`).
If the call returns `Ok s`, then `s` has 16 bytes. Nothing is said about the bytes: they are
random. Source: `crypto/lib.rs`, `generate_salt` and `generate_random_data`. -/
def KeystoreCryptoGenerateSaltSpec : Prop := SaltLenAssumption keystore2_crypto.generate_salt

/-- Assumption for `keystore2_crypto::hmac_sha256` (register record
`ks2-ext-keystore2-crypto-hmac-sha256`).
If the call returns `Ok v`, then `v` has 32 bytes (`HMAC_SHA256_LEN`). Nothing is said about
the bytes or about the other outcomes. Source: `crypto/lib.rs`, `hmac_sha256`, which returns a
vector made as `vec![0; HMAC_SHA256_LEN]`. -/
def KeystoreCryptoHmacSha256Spec : Prop :=
  ∀ key msg v, keystore2_crypto.hmac_sha256 key msg = ok (.Ok v) → v.val.length = 32

section
open alloc.string.String.Insts renaming CoreFmtDisplay → StringDisplay
open core.result.Result.Insts.AnyhowContext
open anyhow.Error.Insts
open anyhow.context.ext.StdError
open keystore2_crypto.error.Error.Insts

/-- The `context` assumption at the call `result.context(..)` where `result` holds a crypto error
and a value of type `T`. The root cause of the new error is that crypto error. -/
abbrev CryptoCtxSpec (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ResultContextAssumption (fun x => ErrRoot.crypto x) root
    (context (T := T)
      (Blanket CoreErrorError)
      StringDisplay)

/-- The `context` assumption at the call `result.context(..)` where `result` holds an
`anyhow::Error` and a value of type `T`. The root cause of the new error is the root cause of the
old one. -/
abbrev AnyCtxSpec (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ResultContextAssumption root root
    (context (T := T)
      AnyhowContextExtStdError StringDisplay)

end

end Keystore2Verify.Externals
