/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore
import Keystore2Verify.Specs.Defs.KeyParameter

/-!
# Definitions for the statements about `legacy_blob.rs`

Pure helper definitions, and new assumptions about external functions that the statements of
`legacy_blob.rs` need. Nothing here is an axiom and nothing is proved.

The filename contracts retain the user ID, UID, prefix and alias bytes used to build path
components (legacy_blob.rs:921-969). Diagnostic formatting erases the message text. File reads
and changes are observed at their call sites.
-/

namespace Keystore2Verify.LegacyBlob
open Aeneas Aeneas.Std Result keystore2
open Keystore2Verify.Externals
open android_hardware_security_keymint.aidl.android.hardware.security.keymint
open keystore2_crypto.zvec.ZVec.Insts renaming CoreCmpPartialEqZVec.eq → zvecEqFn
open keystore2.alloc.vec.Vec.Insts.CoreCmpOrd renaming cmp → vecCmpFn
open keystore2.std.path.Path renaming read_dir → pathReadDirFn
open keystore2.std.path.Path.Insts renaming CoreConvertAsRefPath → pathAsRefPath
open keystore2.std.path.PathBuf.Insts renaming CoreConvertAsRefPath → pathBufAsRefPath
open Aeneas.Std.core.iter.traits.iterator renaming Iterator → IteratorTrait
open Aeneas.Std.core.ops.function renaming FnMut → FnMutTrait
open key_parameter.KeyParameter.Insts renaming CoreCmpOrd → kpOrdInst
open keystore2.alloc.string.String.Insts renaming CoreConvertAsRefPath → stringAsRefPath
open keystore2.alloc.string.String.Insts.CoreOpsDerefDerefStr renaming deref → stringDeref
open keystore2.alloc.string.String renaming from_utf8 → stringFromUtf8
open keystore2.alloc.string.ToString.Blanket renaming to_string → toStringBlanket
open keystore2.alloc.vec.Vec.Insts.CoreDefaultDefault renaming default → vecDefault
open Aeneas.Std.alloc.vec.into_iter renaming IntoIter → VecIntoIter
open keystore2.core.io.error renaming Error → ioErrorTy
open keystore2.core.io.error.Error renaming kind → ioErrorKindFn
open keystore2.core.io.error renaming ErrorKind → ioErrorKindTy
open keystore2.core.io.error.ErrorKind.Insts.CoreCmpPartialEqErrorKind renaming eq → ioKindEqFn
open keystore2.core.io.error.ErrorKind renaming Interrupted → kindInterrupted
open keystore2.core.io.error.ErrorKind renaming NotFound → kindNotFound
open keystore2.core.iter.adapters.chain renaming Chain → ChainAdapter
open keystore2.core.iter.adapters.chain.Chain.Insts renaming
  CoreIterTraitsIteratorIterator → chainIteratorInst
open keystore2.core.iter.adapters.chain.Chain.Insts.CoreIterTraitsIteratorIterator renaming
  next → chainNext
open keystore2.core.iter.adapters.flatten renaming Flatten → FlattenAdapter
open keystore2.core.iter.adapters.flatten.Flatten.Insts renaming
  CoreIterTraitsIteratorIterator → flattenIteratorInst
open Aeneas.Std.core.iter.adapters.map renaming Map → MapAdapter
open keystore2.core.iter.adapters.map.Map.Insts renaming
  CoreIterTraitsIteratorIterator → mapIteratorInst
open Aeneas.Std.core.iter.traits.collect.IntoIterator renaming Blanket → intoIteratorBlanket
open keystore2.core.iter.traits.iterator.Iterator.chain renaming default → chainDefault
open keystore2.core.iter.traits.iterator.Iterator.flatten renaming default → flattenDefault
open keystore2.core.iter.traits.iterator.Iterator.map renaming default → mapDefault
open Aeneas.Std.core.iter.traits.iterator renaming IteratorVecIntoIter → vecIntoIterInst
open Aeneas.Std.core.ops.function renaming Fn → FnTrait
open Aeneas.Std.core.ops.function renaming FnOnce → FnOnceTrait
open keystore2.core.option.IntoIter.Insts renaming CoreIterTraitsIteratorIterator → optionIterInst
open keystore2.core.option.Option.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter renaming
  into_iter → optionIntoIter
open keystore2.core.option.Option renaming and_then → optionAndThen
open keystore2.core.str.Str renaming bytes → strBytes
open keystore2.core.str.iter renaming Bytes → BytesIter
open keystore2.core.str.iter.Bytes.Insts.CoreIterTraitsIteratorIteratorU8 renaming next → bytesNext
open keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file renaming closure → hwClosure
open keystore2.legacy_blob.LegacyBlobLoader.read_characteristics_file renaming closure_1 → swClosure
open keystore2.std.ffi.os_str.OsStr renaming to_str → osStrToStr
open keystore2.std.ffi.os_str.OsString.Insts.CoreOpsDerefDerefOsStr renaming deref → osStringDeref
open keystore2.std.fs.DirEntry renaming file_name → dirEntryFileName
open keystore2.std.path.PathBuf.Insts.CoreCloneClone renaming clone → pathBufClone
open keystore2.std.path.PathBuf.Insts.CoreOpsDerefDerefPath renaming deref → pathBufDerefFn
open keystore2.std.path.PathBuf renaming push → pathBufPush
open alloc.string.String.Insts renaming CoreFmtDisplay → StringDisplay
open legacy_blob.Error.Insts renaming CoreErrorError → legacyErrorInst
open alloc.string.FromUtf8Error.Insts renaming CoreErrorError → utf8ErrorInst
open core.io.error.Error.Insts renaming CoreErrorError → ioErrorInst
open error.Error.Insts renaming CoreErrorError → ksErrorInst
open keystore2_crypto.zvec.Error.Insts renaming CoreErrorError → zvecErrorInst

/-- The security level of a key parameter. -/
abbrev SecLevel : Type := SecurityLevel.SecurityLevel

/-- An `io::Error`. -/
abbrev IoError : Type := ioErrorTy

/-- An `io::ErrorKind`. -/
abbrev IoErrorKind : Type := ioErrorKindTy

/-- The kind of an `io::Error` (the external function `Error::kind`). -/
noncomputable abbrev ioErrorKind : IoError → Result IoErrorKind := ioErrorKindFn

/-- The comparison of two kinds (the external function `ErrorKind::eq`). -/
noncomputable abbrev ioKindEq : IoErrorKind → IoErrorKind → Result Bool :=
  ioKindEqFn

/-- The kind `NotFound`. -/
def ioNotFound : IoErrorKind := kindNotFound

/-- The kind `Interrupted`. -/
def ioInterrupted : IoErrorKind := kindInterrupted

/-- The view of a path buffer as a path (the external function `PathBuf::deref`). -/
noncomputable abbrev pathBufDeref : std.path.PathBuf → Result std.path.Path :=
  pathBufDerefFn

/-- The view of a `String` as a `&str` (the external function `String::deref`). -/
noncomputable abbrev stringAsStr : String → Result Str := stringDeref

/-- The clone of a path buffer (the external function `PathBuf::clone`). -/
noncomputable abbrev pathBufCloneFn : std.path.PathBuf → Result std.path.PathBuf := pathBufClone

/-- Pushing a `String` component onto a path buffer (the external function `PathBuf::push`). -/
noncomputable abbrev pathPushString : std.path.PathBuf → String → Result std.path.PathBuf :=
  pathBufPush stringAsRefPath

/-- The shape of the assumption about the equality of `io::ErrorKind`, over the function `eq`: it
never panics and returns `true` exactly when the two kinds are the same.
Domain: every pair of kinds; call sites: all translated uses (not restricted). -/
def IoKindEqAssumption (eq : IoErrorKind → IoErrorKind → Result Bool) : Prop :=
  ∀ a b : IoErrorKind, ∃ r, eq a b = ok r ∧ (r = true ↔ a = b)

/-- Assumption about an external function (register record
`ks2-ext-core-io-error-errorkind-insts-corecmppartialeqerrorkind-eq`). `ErrorKind::eq` never panics
and returns `true` exactly when the two kinds are the same: `IoKindEqAssumption` at the extracted
symbol. Source: `std/src/io/error.rs`, the derived `PartialEq` of the field-less enum `ErrorKind`.
Domain: every pair of kinds; call sites: all translated uses (not restricted). -/
def IoKindEqSpec : Prop :=
  IoKindEqAssumption ioKindEq

/-- Removing a file (the external function `fs::remove_file`, as the closure of the retry loop
calls it). -/
noncomputable abbrev removeFileCall : std.path.Path → Result (core.result.Result Unit IoError) :=
  std.fs.remove_file (Shared0T.Insts.CoreConvertAsRef pathAsRefPath)

/-- Removing a directory (the external function `fs::remove_dir`, as the closure of the retry loop
calls it). -/
noncomputable abbrev removeDirCall : std.path.Path → Result (core.result.Result Unit IoError) :=
  std.fs.remove_dir (Shared0T.Insts.CoreConvertAsRef pathAsRefPath)

/-- Reading a directory by `fs::read_dir`, as the closure of `list_user` calls it. -/
noncomputable abbrev readDirCall :
    std.path.Path → Result (core.result.Result std.fs.ReadDir IoError) :=
  std.fs.read_dir (Shared0T.Insts.CoreConvertAsRef pathAsRefPath)

/-- Reading a directory by `Path::read_dir`, as the closure of `is_empty_user` calls it. -/
noncomputable abbrev pathReadDirCall :
    std.path.Path → Result (core.result.Result std.fs.ReadDir IoError) :=
  pathReadDirFn

/-- Renaming a file (the external function `fs::rename`, as the closure of
`move_keystore_file_if_exists` calls it). -/
noncomputable abbrev renameCall :
    std.path.PathBuf → std.path.PathBuf → Result (core.result.Result Unit IoError) :=
  std.fs.rename (Shared0T.Insts.CoreConvertAsRef pathBufAsRefPath)
    (Shared0T.Insts.CoreConvertAsRef pathBufAsRefPath)

/-- A call that the retry loop does not repeat: it returns `Ok`, or an error whose kind is not
`Interrupted`. A statement that takes this as a hypothesis covers a run whose first call is not
interrupted. In the model the closure of `with_retry_interrupted` is a function of its captures,
so a second call after `Interrupted` returns what the first returned (idealisation I4); a run in
which the OS returns `Interrupted` and then another result is not represented, and a run that is
interrupted forever does not return (I7). The statements of the callers cover the first attempt
that is final, and cite this restriction in a `Domain:` line.
Domain: first attempts that are final; call sites: legacy_blob.rs:839, 994, 1015, 1170, 1233, 1349,
1352 (the closures passed to `with_retry_interrupted`). -/
def CallReturns {T : Type} (c : Result (core.result.Result T IoError)) : Prop :=
  (∃ v, c = ok (.Ok v)) ∨
    (∃ e k, c = ok (.Err e) ∧ ioErrorKind e = ok k ∧ k ≠ ioInterrupted)

/-- The instance of a closure that `with_retry_interrupted` calls. -/
abbrev RetryFn (F T : Type) : Type :=
  FnTrait F Unit (core.result.Result T IoError)

/-- The byte iterator of a string. -/
abbrev StrBytesIter : Type := BytesIter

/-- A successful result of reading a directory entry. -/
def okEntry (d : std.fs.DirEntry) : core.result.Result std.fs.DirEntry IoError := .Ok d

/-- The flag bit `i` of a blob: whether bit `i` of its flag byte is set. -/
def flagSet (b : legacy_blob.Blob) (i : Nat) : Bool := Nat.testBit b.flags.val i

/-! ## Text helpers -/

/-- The bytes of the UTF-8 encoding of a string: `ExternalsMore.utf8Bytes`. -/
abbrev utf8Bytes (s : String) : List Std.U8 := ExternalsMore.utf8Bytes s

/-- A byte list is valid UTF-8 when some string has it as its encoding. -/
def ValidUtf8 (bs : List Std.U8) : Prop := ∃ s, utf8Bytes s = bs

/-- The state machine of `LegacyBlobLoader::decode_alias`, on the numeric values of the bytes.
`decodeNat multi bytes acc` reads `bytes` with the pending first half `multi` of a two-byte
sequence and the decoded bytes `acc`. It returns `none` where the Rust code returns
`Error::BadEncoding`, and the decoded bytes at the end of the input. The arms are those of the
Rust `match`: `'0'..='o'` with a pending half completes it (`m | (c - '0')`); `'+'..='.'` with no
pending half starts one (`(c - '+') << 6`); `'0'..='~'` with no pending half is a literal byte;
every other pair is an error. -/
def decodeNat : Option Nat → List Nat → List Nat → Option (List Nat)
  | some m, c :: cs, acc =>
      if 48 ≤ c ∧ c ≤ 111 then decodeNat none cs (acc ++ [m ||| (c - 48)]) else none
  | none, c :: cs, acc =>
      if 43 ≤ c ∧ c ≤ 46 then decodeNat (some ((c - 43) <<< 6)) cs acc
      else if 48 ≤ c ∧ c ≤ 126 then decodeNat none cs (acc ++ [c]) else none
  | some _, [], _ => none
  | none, [], acc => some acc

/-- The path that `PathBuf::push` gives, on the bytes of the path: pushing an absolute component
replaces the path; otherwise a `/` is added when the path is not empty and does not end in `/`. -/
def pathPush (base s : List Std.U8) : List Std.U8 :=
  if s.head? = some 47#u8 then s
  else if base = [] ∨ base.getLast? = some 47#u8 then base ++ s
  else base ++ [47#u8] ++ s

/-! ## `context` calls

The assumptions at the `context` calls of this file. Each is `ResultContextAssumption` at one error
type, so the root cause of the new error is the class of the old one. `ErrRoot` has no
constructor for the error types `legacy_blob::Error`, `FromUtf8Error`, `io::Error` and
`keystore2_crypto::zvec::Error`, so their class is `other`. -/

section
open core.result.Result.Insts.AnyhowContext
open anyhow.context.ext.StdError

/-- The `context` assumption for a `legacy_blob::Error` (class `other`).
Domain: `legacy_blob::Error` inputs, a `String` context; call sites: legacy_blob.rs:355, 360. -/
abbrev LegacyErrCtxSpec (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ResultContextAssumption (fun _ => ErrRoot.other) root
    (context (T := T) (Blanket legacyErrorInst) StringDisplay)

/-- The `context` assumption for a `FromUtf8Error` (class `other`).
Domain: `FromUtf8Error` inputs, a `String` context; call sites: legacy_blob.rs:363. -/
abbrev Utf8ErrCtxSpec (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ResultContextAssumption (fun _ => ErrRoot.other) root
    (context (T := T) (Blanket utf8ErrorInst) StringDisplay)

/-- The `context` assumption for an `io::Error` with a `String` message (record
`ks2-ext-core-result-result-insts-anyhowcontext-context`): the shared assumption
`ExternalsMore.IoContextAssumption`. The class of the new error is `rootIo x`, the class of the
root cause of the `io::Error` `x`, stated only for an error that a `std::fs` call of keystore2
returned (`ExternalsMore.IoFromFs`); `ExternalsMore.IoRootSpec` gives the class `other` for it.
Domain: errors in `IoFromFs` and every `T`; call sites: legacy_blob.rs:842, 995, 1021, 1027,
1172. -/
abbrev IoErrCtxSpec (rootIo : IoError → ErrRoot) (root : anyhow.Error → ErrRoot) (T : Type) :
    Prop :=
  ExternalsMore.IoContextAssumption rootIo root
    (context (T := T) (Blanket ioErrorInst) StringDisplay)

/-- The `context` assumption for a `legacy_blob::Error`, seen through the finer observation
`detail`: the root cause of the new error is that `legacy_blob::Error`.
Domain: `legacy_blob::Error` inputs; call sites: legacy_blob.rs:355, 360. -/
abbrev LegacyErrDetailCtxSpec (detail : anyhow.Error → ExternalsMore.ErrDetail) (T : Type) : Prop :=
  ExternalsMore.ResultContextObsAssumption ExternalsMore.ErrDetail.legacy detail
    (context (T := T) (Blanket legacyErrorInst) StringDisplay)

/-- The `context` assumption for a `FromUtf8Error`, seen through the finer observation `detail`:
the root cause of the new error is that `FromUtf8Error`.
Domain: `FromUtf8Error` inputs; call sites: legacy_blob.rs:363. -/
abbrev Utf8ErrDetailCtxSpec (detail : anyhow.Error → ExternalsMore.ErrDetail) (T : Type) : Prop :=
  ExternalsMore.ResultContextObsAssumption ExternalsMore.ErrDetail.utf8 detail
    (context (T := T) (Blanket utf8ErrorInst) StringDisplay)

/-- The `context` assumption for an `anyhow::Error`, seen through the finer observation `detail` of
its root cause: for an error whose cause chain can be walked (`walks`), the root cause is kept, so
its `detail` is kept. It is `ExternalsMore.WalkedContextAssumption` with `detail` as both
observations; the `Ok` case drops the `String` message. The new error walks the chain of the old
one after the message (anyhow `context.rs`), so an error whose `source` answers differently from
one walk to the next could show two root causes; in the model an external call is a function of
its arguments (idealisation I3), and the premise `walks` leaves such an error out.
Domain: `anyhow::Error` inputs whose cause chain can be walked, a `String` context; call sites:
legacy_blob.rs:707, 821. -/
abbrev AnyDetailCtxSpec (walks : anyhow.Error → Prop)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (T : Type) : Prop :=
  ExternalsMore.WalkedContextAssumption walks detail detail
    (context (T := T) anyhow.Error.Insts.AnyhowContextExtStdError StringDisplay)

/-- The `context` assumption for a `keystore2::error::Error` (class `ks`).
The database statements use the same instance through `DatabaseKeystoreDb.KsErrCtxSpec`.
Domain: `keystore2::error::Error` inputs, a `String` context;
call sites: legacy_blob.rs:714, 1335. -/
abbrev KsErrCtxSpec (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ResultContextAssumption (fun x => ErrRoot.ks x) root
    (context (T := T) (Blanket ksErrorInst) StringDisplay)

/-- The `context` assumption for a `keystore2_crypto::zvec::Error` (class `other`).
Domain: `keystore2_crypto::zvec::Error` inputs, a `String` context; call sites:
legacy_blob.rs:1330. -/
abbrev ZVecErrCtxSpec (root : anyhow.Error → ErrRoot) (T : Type) : Prop :=
  ResultContextAssumption (fun _ => ErrRoot.other) root
    (context (T := T) (Blanket zvecErrorInst) StringDisplay)

end

/-- The two calls used to format diagnostic messages return. Their text is erased. Filename
contracts separately specify the component bytes passed to `PathBuf::push`. -/
def MessageSpecs : Prop := AllocFmtFormatSpec ∧ CoreFmtArgumentsFromStrNonconstSpec

/-- The assumptions that a log statement in this file needs: the five calls of the `info!` and
`warn!` expansions do not panic. Assumptions about external functions, all stated in
`Externals.lean`. -/
def LogSpecs : Prop :=
  LogMaxLevelSpec ∧ LogLevelPartialCmpSpec ∧ LogLocSpec ∧ LogPrivateApiLogSpec

/-! ## Iteration over the bytes of a string -/

/-- The shape of the assumption about `str::bytes`, over the type `I` of the iterator and the
observation `view` of the bytes it has left: `bytes s` never panics and returns an iterator that
yields the bytes of `s` in order.
Domain: every `&str`; call sites: all translated uses (`decode_alias`, legacy_blob.rs:342). -/
def StrBytesAssumption {I : Type} (view : I → List Std.U8) (bytes : Str → Result I) : Prop :=
  ∀ s : Str, ∃ it, bytes s = ok it ∧ view it = s.val

/-- Assumption about an external function (register record `ks2-ext-core-str-str-bytes`).
`s.bytes()` never panics. Seen through `view`, the iterator yields the bytes of `s` in order: it is
`StrBytesAssumption` at the extracted symbol. Source: `core/src/str/mod.rs`, `str::bytes`
(`Bytes(self.as_bytes().iter().copied())`).
Domain: every `&str`; call sites: all translated uses (`decode_alias`, legacy_blob.rs:342). -/
def StrBytesSpec (view : BytesIter → List Std.U8) : Prop :=
  StrBytesAssumption view strBytes

/-- The shape of an assumption for `Iterator::next`. Seen through `view`, `next` never panics. It
returns the first element (or `none` when no element is left) and an iterator for the rest.
Domain: every iterator of the closed instances; call sites: all translated uses (not
restricted). -/
def NextAssumption {I T : Type} (view : I → List T)
    (next : I → Result (Option T × I)) : Prop :=
  ∀ it, ∃ o it', next it = ok (o, it') ∧
    (view it = [] → o = none ∧ view it' = []) ∧
    (∀ x xs, view it = x :: xs → o = some x ∧ view it' = xs)

/-- Assumption about an external function (register record
`ks2-ext-core-str-iter-bytes-insts-coreitertraitsiteratoriteratoru8-next`).
It is `NextAssumption` for the byte iterator of a string. Source: `core/src/str/iter.rs`,
`Iterator for Bytes` (the `next` of the copied slice iterator).
Domain: every byte iterator of a string;
call sites: all translated uses (the `for` expansion at legacy_blob.rs:342). -/
def BytesNextSpec (view : BytesIter → List Std.U8) : Prop :=
  NextAssumption view bytesNext

/-- The shape of the assumption about `String::from_utf8`, over the type `E` of its error: the call
never panics; it returns `Ok s` only when `s` has the bytes of `v`, and `Err` only when `v` is not
valid UTF-8.
Domain: every byte vector; call sites: all translated uses (not restricted). -/
def StringFromUtf8Assumption {E : Type}
    (from_utf8 : alloc.vec.Vec Std.U8 → Result (core.result.Result String E)) : Prop :=
  ∀ v : alloc.vec.Vec Std.U8, ∃ r, from_utf8 v = ok r ∧
    (∀ s, r = .Ok s → utf8Bytes s = v.val) ∧ (∀ e, r = .Err e → ¬ ValidUtf8 v.val)

/-- Assumption about an external function (register record `ks2-ext-alloc-string-string-from-utf8`).
`String::from_utf8 v` never panics. It returns `Ok s` when `v` is valid UTF-8, and then `s` has
the bytes of `v`; otherwise it returns `Err`: `StringFromUtf8Assumption` at the extracted symbol.
Source: `alloc/src/string.rs`, `String::from_utf8` (`str::from_utf8` on the bytes, which keeps the
vector on success).
Domain: every byte vector; call sites: all translated uses (not restricted). -/
def StringFromUtf8Spec : Prop :=
  StringFromUtf8Assumption stringFromUtf8

/-! ## Paths

`view` is the observation of a `PathBuf`: the bytes of the path. -/

/-- The shape of the assumption about the `clone` of a path buffer, over the type `B` of buffers and
the observation `view` of their bytes: `clone` never panics and returns a buffer with the same
bytes. Idealisation: allocation never fails.
Domain: every path buffer; call sites: all translated uses (not restricted). -/
def PathBufCloneAssumption {B : Type} (view : B → List Std.U8) (clone : B → Result B) : Prop :=
  ∀ p, ∃ q, clone p = ok q ∧ view q = view p

/-- Assumption about an external function, `PathBuf::clone`: it never panics and returns a path
with the same bytes, `PathBufCloneAssumption` at the extracted symbol. It is the instance of
`IdRotation.PathBufCloneSpec` (which cites the register record of the function) at the view of the
bytes of a path; this module cannot import that one, as `IdRotation` imports this module.
Idealisation: allocation never fails. Source: `std/src/path.rs`, `Clone for PathBuf` (a clone of
the `OsString`).
Domain: every path buffer; call sites: all translated uses (not restricted). -/
def PathBufCloneSpec (view : std.path.PathBuf → List Std.U8) : Prop :=
  PathBufCloneAssumption view pathBufClone

/-- The shape of the assumption for `PathBuf::push` at a type `A` of path components, over the type
`B` of buffers, the observation `view` of their bytes and `bytes` the bytes of a component:
`push p a` never panics and returns the path `pathPush (view p) (bytes a)`. Idealisation:
allocation never fails.
Domain: every path buffer and component; call sites: all translated uses (not restricted). -/
def PathBufPushAssumption {A B : Type} (view : B → List Std.U8) (bytes : A → List Std.U8)
    (push : B → A → Result B) : Prop :=
  ∀ p a, ∃ q, push p a = ok q ∧ view q = pathPush (view p) (bytes a)

/-- Assumption about an external function (register record `ks2-ext-std-path-pathbuf-push`), for a
component of type `String`. It is `PathBufPushAssumption` at the extracted symbol, with the bytes
of the string. Source: `std/src/path.rs`, `PathBuf::push` (an absolute component replaces the path;
otherwise a separator is added unless the path is empty or ends in one).
Domain: every path buffer and `String` component; call sites: all translated uses (not
restricted). -/
def PathBufPushStringSpec (view : std.path.PathBuf → List Std.U8) : Prop :=
  PathBufPushAssumption view utf8Bytes (pathBufPush stringAsRefPath)

/-- Assumption about an external function (register record `ks2-ext-std-path-pathbuf-push`), for
a component of type `&str`. It is `PathBufPushAssumption` at the extracted symbol, with the bytes
of the string. Source: `std/src/path.rs`, `PathBuf::push`.
Domain: every path buffer and `&str` component; call sites: all translated uses (not
restricted). -/
def PathBufPushStrSpec (view : std.path.PathBuf → List Std.U8) : Prop :=
  PathBufPushAssumption view (fun s : Str => s.val)
    (pathBufPush (Shared0T.Insts.CoreConvertAsRef Str.Insts.CoreConvertAsRefPath))

/-- Assumption about an external function, over a conversion `own` of a `Path` into a `PathBuf`
and the observations `pview` of a `Path` and `view` of a `PathBuf` (their bytes): the call never
panics and returns a buffer with the same bytes. Idealisation: allocation never fails.
Domain: every `Path`; call sites: database.rs:1173; legacy_blob.rs:294; id_rotation.rs:47
(through `PathToPathBufSpec` and `PathToOwnedSpec`). -/
def PathToPathBufAssumption {P B : Type} (pview : P → List Std.U8) (view : B → List Std.U8)
    (own : P → Result B) : Prop :=
  ∀ p, ∃ q, own p = ok q ∧ view q = pview p

/-- Assumption about an external function: `Path::to_path_buf` (register record
`ks2-ext-std-path-path-to-path-buf`). It is `PathToPathBufAssumption` at the extracted symbol.
Source: `std/src/path.rs`, `Path::to_path_buf` (`PathBuf::from(self.inner.to_os_string())`).
Domain: every `Path`; call sites: database.rs:1173. -/
def PathToPathBufSpec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) :
    Prop :=
  PathToPathBufAssumption pview view std.path.Path.to_path_buf

/-- Assumption about an external function: `ToOwned for Path` (register record
`ks2-ext-std-path-path-insts-allocborrowtoownedpathbuf-to-owned`). It is
`PathToPathBufAssumption` at the extracted symbol. Source: `std/src/path.rs`, `ToOwned for Path`
(`self.to_path_buf()`).
Domain: every `Path`; call sites: legacy_blob.rs:294, id_rotation.rs:47. -/
def PathToOwnedSpec (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8) :
    Prop :=
  PathToPathBufAssumption pview view std.path.Path.Insts.AllocBorrowToOwnedPathBuf.to_owned

/-- Assumption about an external function, over the view `deref` of a `PathBuf` as a `Path` and
the observations `pview` and `view` of their bytes: the call never panics and returns a path with
the same bytes.
Domain: every `PathBuf`; call sites: all translated uses (implicit dereferences at database.rs:1178
and legacy_blob.rs:698, 820, 994, 1310, 1316). -/
def PathBufDerefAssumption {P B : Type} (pview : P → List Std.U8) (view : B → List Std.U8)
    (deref : B → Result P) : Prop :=
  ∀ b, ∃ p, deref b = ok p ∧ pview p = view b

/-- Assumption about an external function: `Deref<Target = Path>` of `PathBuf` (register record
`ks2-ext-std-path-pathbuf-insts-coreopsderefderefpath-deref`). It is `PathBufDerefAssumption` at
the extracted symbol. Source: `std/src/path.rs`, `Deref for PathBuf`
(`Path::new(&self.inner)`). The translation calls it where Rust dereferences a `PathBuf`
implicitly (in `make_persistent_path` and in the loader of the legacy database).
Domain: every `PathBuf`; call sites: all translated uses (implicit dereferences at database.rs:1178
and legacy_blob.rs:698, 820, 994, 1310, 1316). -/
def PathBufDerefSpec (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8) :
    Prop :=
  PathBufDerefAssumption pview view pathBufDerefFn

/-- `lo ≤ c ≤ hi`, as a `Bool`. -/
def inRange (lo hi c : Nat) : Bool := decide (lo ≤ c ∧ c ≤ hi)

/-- The first unit that Rust's `Utf8Chunks` reads from bytes that start with the byte `b`, followed
by `c1`, `c2` and `c3` (`core/src/str/lossy.rs`, `Utf8Chunks::next`; a position after the end reads
as 0, which is not a continuation byte, as `safe_get` does there): `(true, n)` for a valid character
of `n` bytes, and `(false, n)` for an invalid sequence of `n` bytes, the longest prefix of a valid
character (1 to 3 bytes), which `String::from_utf8_lossy` replaces by one U+FFFD. The ranges are
those of Rust: a lead byte `C2`-`DF` takes one continuation byte; `E0` takes `A0`-`BF`, `ED` takes
`80`-`9F` and the other leads `E1`-`EF` take `80`-`BF`, then one continuation byte; `F0` takes
`90`-`BF`, `F4` takes `80`-`8F` and `F1`-`F3` take `80`-`BF`, then two continuation bytes
(`80`-`BF`); any other byte from `80` on is invalid on its own. -/
def utf8LossyUnit (b c1 c2 c3 : Nat) : Bool × Nat :=
  if b < 0x80 then (true, 1)
  else if inRange 0xC2 0xDF b then (if inRange 0x80 0xBF c1 then (true, 2) else (false, 1))
  else if inRange 0xE0 0xEF b then
    (if (if b = 0xE0 then inRange 0xA0 0xBF c1 else if b = 0xED then inRange 0x80 0x9F c1
          else inRange 0x80 0xBF c1) then
      (if inRange 0x80 0xBF c2 then (true, 3) else (false, 2))
    else (false, 1))
  else if inRange 0xF0 0xF4 b then
    (if (if b = 0xF0 then inRange 0x90 0xBF c1 else if b = 0xF4 then inRange 0x80 0x8F c1
          else inRange 0x80 0xBF c1) then
      (if inRange 0x80 0xBF c2 then (if inRange 0x80 0xBF c3 then (true, 4) else (false, 3))
       else (false, 2))
    else (false, 1))
  else (false, 1)

/-- The bytes of `String::from_utf8_lossy` of the bytes `bs` (alloc `string.rs`): each valid
character is kept, and each invalid sequence that `Utf8Chunks` reads (`utf8LossyUnit`) is replaced
by the 3 bytes `EF BF BD` of U+FFFD. For valid UTF-8 these are the bytes `bs`. -/
def utf8LossyBytes : List Std.U8 → List Std.U8
  | [] => []
  | b :: rest =>
    let u := utf8LossyUnit b.val (rest.getD 0 0#u8).val (rest.getD 1 0#u8).val
      (rest.getD 2 0#u8).val
    (if u.1 then b :: rest.take (u.2 - 1) else [0xEF#u8, 0xBF#u8, 0xBD#u8]) ++
      utf8LossyBytes (rest.drop (u.2 - 1))
termination_by bs => bs.length
decreasing_by simp only [List.length_drop, List.length_cons]; omega

/-- Assumption about an external function, over `to_string_lossy` of a path and the observation
`pview` of its bytes: when the bytes are valid UTF-8 (and fit in a slice) the call never panics
and borrows them unchanged; when they are not, and 4 bytes for each byte of the path fit in
`isize::MAX` bytes, it never panics and returns an owned string whose bytes are
`utf8LossyBytes` of the bytes of the path: each valid character kept and each invalid sequence
replaced by U+FFFD (3 bytes), as Rust's `String::from_utf8_lossy` does, so at most 3 bytes for each
byte of the path. The owned string starts with the capacity `n` of the path, and growing it
requests at least double the capacity: the first growth gives `2 * n` (at most `2 * n` bytes are
needed then) and a second one `4 * n` (at most `3 * n` bytes are ever needed), so no capacity
above `4 * n` bytes (or 16 for a short path) is requested; above `isize::MAX` bytes Rust panics
with a capacity overflow, which is outside the assumption (idealisation I5). Idealisation:
allocation never fails.
Domain: Unix paths (byte strings), for invalid UTF-8 those of at most `isize::MAX / 4` bytes;
call sites: database.rs:1178 (through `PathToStringLossySpec`). -/
def PathToStringLossyAssumption {P : Type} (pview : P → List Std.U8)
    (lossy : P → Result (alloc.borrow.Cow Str String)) : Prop :=
  ∀ p, (ValidUtf8 (pview p) → (pview p).length ≤ Std.Usize.max →
      ∃ t, lossy p = ok (.Borrowed t) ∧ t.val = pview p) ∧
    (¬ ValidUtf8 (pview p) → 4 * (pview p).length ≤ Std.Isize.max →
      ∃ s, lossy p = ok (.Owned s) ∧ utf8Bytes s = utf8LossyBytes (pview p))

/-- Assumption about an external function: `Path::to_string_lossy` (register record
`ks2-ext-std-path-path-to-string-lossy`). It is `PathToStringLossyAssumption` at the extracted
symbol. Source: `std/src/path.rs`, `Path::to_string_lossy`, and `alloc/src/string.rs`,
`String::from_utf8_lossy` (`Cow::Borrowed` for valid UTF-8, `Cow::Owned` otherwise: a
`String::with_capacity` of the length of the path, then a `push_str` of each valid run and of
`"\u{FFFD}"` for each invalid sequence of one to three bytes that `Utf8Chunks` gives,
`core/src/str/lossy.rs`), and `alloc/src/raw_vec/mod.rs`, `grow_amortized` (the new capacity is the
larger of double the old one and the length needed).
Intent: the documentation of `Path::to_string_lossy` ("Any non-UTF-8 sequences are replaced with
U+FFFD REPLACEMENT CHARACTER") and of `String::from_utf8_lossy`; the caller `make_persistent_path`
(database.rs:1177-1178) passes the text to SQLite as the file name.
Domain: Unix paths (byte strings), for invalid UTF-8 those of at most `isize::MAX / 4` bytes;
call sites: database.rs:1178. -/
def PathToStringLossySpec (pview : std.path.Path → List Std.U8) : Prop :=
  PathToStringLossyAssumption pview std.path.Path.to_string_lossy

/-- Assumption about an external function, over the view `deref` of a `Cow<str>` as a `&str`: a
borrowed `&str` is returned unchanged, and an owned string whose encoding fits in a slice gives
the `Str` of its bytes. The call never panics.
Domain: `Cow<str>`; call sites: database.rs:1178 (through `CowStrDerefSpec`). -/
def CowStrDerefAssumption (deref : alloc.borrow.Cow Str String → Result Str) : Prop :=
  (∀ t, deref (.Borrowed t) = ok t) ∧
  (∀ s, (utf8Bytes s).length ≤ Std.Usize.max → ∃ t, deref (.Owned s) = ok t ∧ t.val = utf8Bytes s)

/-- Assumption about an external function: `Deref` of `Cow<str>` (register record
`ks2-ext-alloc-borrow-cow-insts-coreopsderefderef-deref`). It is `CowStrDerefAssumption` at the
extracted symbol. Source: `alloc/src/borrow.rs`, `Deref for Cow` (`Borrowed(b) => b`,
`Owned(o) => o.borrow()`).
Domain: `Cow<str>`; call sites: database.rs:1178. -/
def CowStrDerefSpec : Prop :=
  CowStrDerefAssumption
    (alloc.borrow.Cow.Insts.CoreOpsDerefDeref.deref Str.Insts.AllocBorrowToOwnedString)

/-! ## Other standard-library calls -/

/-- The shape of the assumption about the `default` of `Vec<String>`: it never panics and returns
the empty vector.
Domain: the one call; call sites: all translated uses (not restricted). -/
def VecStringDefaultAssumption (default : Result (alloc.vec.Vec String)) : Prop :=
  ∃ v, default = ok v ∧ v.val = []

/-- Assumption about an external function (register record
`ks2-ext-alloc-vec-vec-insts-coredefaultdefault-default`), for `Vec<String>`.
`default` never panics and returns the empty vector: `VecStringDefaultAssumption` at the extracted
symbol. Source: `alloc/src/vec/mod.rs`, `Default for Vec` (`Vec::new()`, no allocation).
Domain: the one call `Vec::<String>::default()`; call sites: all translated uses (not
restricted). -/
def VecStringDefaultSpec : Prop :=
  VecStringDefaultAssumption (vecDefault String)

/-- `ToString::to_string`: the shared assumption about this external function,
`ExternalsMore.ToStringSpec`. For a `&str` that holds the text `s` (its bytes are valid UTF-8 and
are `utf8Bytes s`), `to_string` never panics and returns `s`; nothing is said for other byte
lists: the Rust type `&str` is always valid UTF-8, but the translated type is a slice of bytes.
It also gives the decimal text of `i32`, `i64` and `u32`.
Domain: the four `Display` instances; call sites: legacy_blob.rs:933, 934, 944, 954, 966, 990,
1029. -/
abbrev StrToStringSpec : Prop := ExternalsMore.ToStringSpec

/-- Assumption about an external function, over `to_str` of an OS string and the observation
`bytes` of its encoded bytes: the call never panics; it returns `Some` of a `Str` with exactly
those bytes when they are valid UTF-8 (and fit in a slice), and `None` when they are not valid
UTF-8. Whenever it returns `Some f`, `f` has exactly the bytes of the OS string (so they are valid
UTF-8).
Domain: every `OsStr` (Unix byte strings); call sites: legacy_blob.rs:1028 (through
`OsStrToStrSpec`). -/
def OsStrToStrAssumption {O : Type} (bytes : O → List Std.U8) (to_str : O → Result (Option Str)) :
    Prop :=
  ∀ os, (ValidUtf8 (bytes os) → (bytes os).length ≤ Std.Usize.max →
      ∃ f, to_str os = ok (some f) ∧ f.val = bytes os) ∧
    (¬ ValidUtf8 (bytes os) → to_str os = ok none) ∧
    (∀ f, to_str os = ok (some f) → f.val = bytes os)

/-- Assumption about an external function (register record `ks2-ext-std-ffi-os-str-osstr-to-str`):
`OsStrToStrAssumption` at the extracted symbol, with the observation `bytes` of the bytes of an
`OsStr`. On Android an `OsStr` is a byte string. Source: `std/src/ffi/os_str.rs`, `OsStr::to_str`
(`self.inner.to_str().ok()`), and `std/src/sys/os_str/bytes.rs`, `Slice::to_str`
(`str::from_utf8`).
Domain: every `OsStr` (Unix byte strings); call sites: legacy_blob.rs:1028 (the file names of
`list_user`). -/
def OsStrToStrSpec (bytes : std.ffi.os_str.OsStr → List Std.U8) : Prop :=
  OsStrToStrAssumption bytes osStrToStr

/-- Assumption about an external function (register record `ks2-ext-core-option-option-and-then`).
`and_then` keeps `none`, and applies the closure to the value of a `some`: the shared assumption
`ExternalsMore.OptionAndThenAssumption`, whose `None` case is stated only for a closure type in
`ExternalsMore.DropSafe` (the closure of `read_legacy_keystore_entry` captures nothing,
`DropSafe.captureless`). The closure instance is a parameter, so the assumption covers every
`and_then` of an `Option` in the translation; at a closure type outside `DropSafe` it states only
the `Some` case.
Domain: the `None` case at closure types in `DropSafe`; call sites: database.rs:463, 469;
globals.rs:111; legacy_blob.rs:823; operation.rs:596; super_key.rs:429. -/
def OptionAndThenSpec {T U F : Type}
    (inst : FnOnceTrait F T (Option U)) :
    Prop :=
  ExternalsMore.OptionAndThenAssumption inst (optionAndThen inst)

/-! ## Iterators over directory entries

The iterator `next` is an external function that reads the file system. A theorem takes the
sequence of its results as one hypothesis, `NextRun`: the iterator yields the listed items and
then `none`. -/

/-- The iterator `it` yields exactly the items `es`, one `next` call each, and then `none`. -/
def NextRun {I T : Type} (next : I → Result (Option T × I)) : I → List T → Prop
  | it, [] => ∃ it', next it = ok (none, it')
  | it, e :: es => ∃ it', next it = ok (some e, it') ∧ NextRun next it' es

/-- The iterator `it` yields the items `es` in order, one `next` call each, and the iterator that
remains after them is `it'`. The empty list needs no call. The result of any later call is not
constrained. -/
def NextPrefix {I T : Type} (next : I → Result (Option T × I)) : I → List T → I → Prop
  | it, [], it' => it' = it
  | it, e :: es, it' => ∃ it1, next it = ok (some e, it1) ∧ NextPrefix next it1 es it'

/-- The file name of the directory entry `d` is `o`: the three calls that read it return. -/
def FileNameIs (d : std.fs.DirEntry) (o : Option Str) : Prop :=
  ∃ os os', dirEntryFileName d = ok os ∧
    osStringDeref os = ok os' ∧
    osStrToStr os' = ok o

/-! ## Variants -/

/-- The position of a variant of `legacy_blob::Error`, in declaration order. -/
def errorIndex : legacy_blob.Error → Nat
  | .BadLen => 0
  | .BadEncoding => 1
  | .LockedComponent => 2
  | .AndroidUserMismatch => 3

/-- The position of a variant of `BlobValue`, in declaration order. -/
def blobValueIndex : legacy_blob.BlobValue → Nat
  | .Generic _ => 0
  | .Characteristics _ => 1
  | .EncryptedCharacteristics _ _ _ => 2
  | .CharacteristicsCache _ => 3
  | .PwEncrypted _ _ _ _ _ => 4
  | .Encrypted _ _ _ => 5
  | .EncryptedGeneric _ _ _ => 6
  | .Decrypted _ => 7

/-- The position of a variant of `LegacyKeyCharacteristics`, in declaration order. -/
def characteristicsIndex : legacy_blob.LegacyKeyCharacteristics → Nat
  | .Cache _ => 0
  | .File _ => 1

/-- A blob value that holds key characteristics, `Characteristics` or `CharacteristicsCache`: the
test that `read_characteristics_file` makes on the value after `decrypt_if_required`
(legacy_blob.rs:709-716) and before it reads the parameter lists. An `EncryptedCharacteristics`
file passes it only after decryption with the super key, which turns it into `Characteristics`. -/
def IsCharacteristics (v : legacy_blob.BlobValue) : Prop :=
  (∃ d, v = .Characteristics d) ∨ (∃ d, v = .CharacteristicsCache d)

/-! ## Comparisons -/

/-- The lexicographic order on lists, given the order `c` of the elements: the first difference
decides, and a proper prefix is smaller. -/
def lexOrd {T : Type} (c : T → T → Ordering) : List T → List T → Ordering
  | [], [] => Ordering.eq
  | [], _ :: _ => Ordering.lt
  | _ :: _, [] => Ordering.gt
  | x :: xs, y :: ys => match c x y with
    | Ordering.eq => lexOrd c xs ys
    | o => o

/-- The vector of a `LegacyKeyCharacteristics`, as a list. -/
def lkcList : legacy_blob.LegacyKeyCharacteristics → List key_parameter.KeyParameter
  | .Cache v => v.val
  | .File v => v.val

/-- The order of two `LegacyKeyCharacteristics` that the derived `Ord` gives, from the order `c` of
the key parameters: `Cache` is smaller than `File`; two values of one variant compare as their
vectors. -/
def lkcOrder (c : key_parameter.KeyParameter → key_parameter.KeyParameter → Ordering)
    (a b : legacy_blob.LegacyKeyCharacteristics) : Ordering :=
  if characteristicsIndex a < characteristicsIndex b then Ordering.lt
  else if characteristicsIndex b < characteristicsIndex a then Ordering.gt
  else lexOrd c (lkcList a) (lkcList b)

/-- The shape of the assumption about the equality of two `ZVec`, over their type `Z` and the
observation `view` of what the comparison reads: the call never panics and returns `true` exactly
when the views are equal.
Domain: every pair of values; call sites: all translated uses (not restricted). -/
def ZVecEqAssumption {Z α : Type} (view : Z → α) (eq : Z → Z → Result Bool) : Prop :=
  ∀ a b, ∃ r, eq a b = ok r ∧ (r = true ↔ view a = view b)

/-- Assumption about an external function (register record
`ks2-ext-keystore2-crypto-zvec-zvec-insts-corecmppartialeqzvec-eq`).
`ZVec::eq` never panics. `view` gives what the derived comparison reads: the whole buffer `elems`
and the length `len`. The buffer can hold bytes after `len` (`try_from` fills the vector to its
capacity, `reduce_len` keeps the allocation), so two vectors with the same secret bytes can compare
unequal. `view` is not the slice that `deref` gives. The result is `true` exactly when the views
are equal. It is `ZVecEqAssumption` at the extracted symbol. Source: keystore2/src/crypto/zvec.rs,
the derived `PartialEq` of `ZVec` (the fields `elems` and `len`).
Domain: every pair of `ZVec`; call sites: all translated uses (not restricted). -/
def ZVecEqSpec {α : Type} (view : keystore2_crypto.zvec.ZVec → α) : Prop :=
  ZVecEqAssumption view zvecEqFn

/-- The shape of the assumption about the `cmp` of a vector, over the comparison `ecmp` of its
elements and an order `c`: if comparing two elements returns `c x y`, then `cmp` never panics and
returns the lexicographic order `lexOrd c`.
Domain: element comparisons that never fail and return `c` (the premise), every pair of vectors;
call sites: legacy_blob.rs:174 (through `VecCmpSpec`). -/
def VecCmpAssumption {T : Type} (ecmp : T → T → Result Ordering) (c : T → T → Ordering)
    (cmp : alloc.vec.Vec T → alloc.vec.Vec T → Result Ordering) : Prop :=
  (∀ x y, ecmp x y = ok (c x y)) → ∀ a b, cmp a b = ok (lexOrd c a.val b.val)

/-- Assumption about an external function (register record
`ks2-ext-alloc-vec-vec-insts-corecmpord-cmp`), for the vector of key parameters with the global
allocator. If the order of the elements is `c`, that is, comparing two elements returns `c x y`,
then `Vec::cmp` never panics and returns the lexicographic order: `VecCmpAssumption` at the
extracted symbol. Source: `alloc/src/vec/mod.rs`, `Ord for Vec`, and `core/src/slice/cmp.rs`,
`Ord for [T]`. The call is that of the derived `Ord` of `LegacyKeyCharacteristics`.
Domain: element comparisons that never fail and return `c` (the premise), every pair of vectors
of key parameters; call sites: legacy_blob.rs:174. -/
def VecCmpSpec (c : key_parameter.KeyParameter → key_parameter.KeyParameter → Ordering) :
    Prop :=
  VecCmpAssumption kpOrdInst.cmp c (vecCmpFn alloc.alloc.Global kpOrdInst)

/-! ## The iterator chain of `read_characteristics_file`

`read_characteristics_file` builds its result with
`hw_list.into_iter().flatten().chain(sw_list).collect()`. The adapters are external types, observed
here through list views: `viewHw` and `viewSw` for the two `map` adapters, `viewOpt` for the
`Option` iterator, `viewFlat` for the `flatten` adapter and `viewChain` for the `chain` adapter. The
views are parameters; the assumptions below say how each external function acts on them. The `Vec`
iterator `into_iter` is a Rust-translated item and is viewed as its list. -/

section CharPipeline

open legacy_blob.LegacyBlobLoader.read_characteristics_file
open legacy_blob.LegacyBlobLoader.read_characteristics_file.closure.Insts renaming
  CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter → hwFnMutInst
open legacy_blob.LegacyBlobLoader.read_characteristics_file.closure_1.Insts renaming
  CoreOpsFunctionFnMutTupleKeyParameterValueKeyParameter → swFnMutInst

/-- The iterator of a vector of key parameter values. -/
abbrev KpvIntoIter := VecIntoIter key_parameter.KeyParameterValue

/-- The `map` adapter with the closure that tags a value with the hardware security level. -/
abbrev HwMap := MapAdapter KpvIntoIter
  hwClosure

/-- The `map` adapter with the closure that tags a value with `SecurityLevel::KEYSTORE`. -/
abbrev SwMap := MapAdapter KpvIntoIter
  swClosure

/-- The iterator over the `Option` of the hardware list. -/
abbrev HwOpt := core.option.IntoIter HwMap

/-- The `flatten` adapter over the hardware list. -/
abbrev HwFlat := FlattenAdapter HwOpt HwMap key_parameter.KeyParameter HwMap

/-- The `chain` adapter of the two lists. -/
abbrev ParamChain := ChainAdapter HwFlat SwMap

/-- The iterator instance of the `Vec` iterator. -/
noncomputable abbrev kpvIterInst :=
  vecIntoIterInst key_parameter.KeyParameterValue

/-- The `FnMut` instance of the closure for the hardware security level. -/
noncomputable abbrev hwFnMut := hwFnMutInst

/-- The `FnMut` instance of the closure for `SecurityLevel::KEYSTORE`. -/
noncomputable abbrev swFnMut := swFnMutInst

/-- The iterator instance of `HwMap`. -/
noncomputable abbrev hwMapIter :=
  mapIteratorInst kpvIterInst hwFnMut

/-- The iterator instance of `SwMap`. -/
noncomputable abbrev swMapIter :=
  mapIteratorInst kpvIterInst swFnMut

/-- The iterator instance of `HwOpt`. -/
noncomputable abbrev hwOptIter := optionIterInst HwMap

/-- The `IntoIterator` instance of `HwMap` (an iterator is its own `IntoIterator`). -/
noncomputable abbrev hwMapInto := intoIteratorBlanket hwMapIter

/-- The `IntoIterator` instance of `SwMap`. -/
noncomputable abbrev swMapInto := intoIteratorBlanket swMapIter

/-- The iterator instance of `HwFlat`. -/
noncomputable abbrev hwFlatIter :=
  flattenIteratorInst hwOptIter hwMapInto
    hwMapIter

/-- A key parameter with a value and a security level. -/
def mkKeyParameter (v : key_parameter.KeyParameterValue)
    (sl : SecLevel) : key_parameter.KeyParameter :=
  { value := v, security_level := sl }

/-- The shape of the assumption for `Iterator::map` (register record
`ks2-ext-core-iter-traits-iterator-iterator-map-default`), over the type `M` of the adapter, the
observations `viewIn` of the source and `viewOut` of the adapter, and the call `mapFn`. If each call
of the closure `f` returns `g a` and leaves the closure unchanged, `map` never panics and the
adapter yields `g` of each item, in order.
Domain: closures that return `g a` and keep their state (the premise); call sites:
legacy_blob.rs:725, 733 (through `MapHwSpec` and `MapSwSpec`). -/
def MapAssumption {I F A B M : Type} (fnInst : FnMutTrait F A B) (viewIn : I → List A)
    (viewOut : M → List B) (mapFn : I → F → Result M) : Prop :=
  ∀ (it : I) (f : F) (g : A → B), (∀ a, fnInst.call_mut f a = ok (g a, f)) →
    ∃ m, mapFn it f = ok m ∧ viewOut m = (viewIn it).map g

/-- Assumption about an external function (register record
`ks2-ext-core-iter-traits-iterator-iterator-map-default`), for the closure that tags a value with
a security level. It is `MapAssumption` at the extracted symbol, for the closure of the hardware
list. Source: `core/src/iter/traits/iterator.rs`, `Iterator::map`, and
`core/src/iter/adapters/map.rs` (each item is passed to the closure).
Domain: the closure of legacy_blob.rs:725, which returns `KeyParameter::new(value, hw_sec_level)`
and keeps its state; call sites: legacy_blob.rs:725. -/
def MapHwSpec (viewHw : HwMap → List key_parameter.KeyParameter) : Prop :=
  MapAssumption hwFnMut (fun it : KpvIntoIter => it.val) viewHw (mapDefault kpvIterInst hwFnMut)

/-- Assumption about an external function (register record
`ks2-ext-core-iter-traits-iterator-iterator-map-default`), for the closure that tags a value with
`SecurityLevel::KEYSTORE`. It is `MapAssumption` at the extracted symbol, for the closure of the
software list. Source: as for `MapHwSpec`.
Domain: the closure of legacy_blob.rs:733, which returns `KeyParameter::new(value,
SecurityLevel::KEYSTORE)` and keeps its state; call sites: legacy_blob.rs:733. -/
def MapSwSpec (viewSw : SwMap → List key_parameter.KeyParameter) : Prop :=
  MapAssumption swFnMut (fun it : KpvIntoIter => it.val) viewSw (mapDefault kpvIterInst swFnMut)

/-- The shape of the assumption about `Option::into_iter`, over the type `I` of the iterator and
the observation `viewOpt` of the items it yields: the call never panics; the iterator yields the
value of a `some`, and nothing for `none`.
Domain: every option; call sites: all translated uses (not restricted). -/
def OptionIntoIterAssumption {T I : Type} (viewOpt : I → List T) (into : Option T → Result I) :
    Prop :=
  ∀ o : Option T, ∃ it, into o = ok it ∧ viewOpt it = o.toList

/-- Assumption about an external function (register record
`ks2-ext-core-option-option-insts-coreitertraitscollectintoiteratortintoiter-into-iter`).
`Option::into_iter` never panics. Seen through `viewOpt`, the iterator yields the value of a
`some`, and nothing for `none`: `OptionIntoIterAssumption` at the extracted symbol. Source:
`core/src/option.rs`, `IntoIterator for Option` (`IntoIter { inner: Item { opt: self } }`).
Domain: every option of a hardware `map` adapter; call sites: all translated uses (not
restricted). -/
def OptionIntoIterSpec (viewOpt : HwOpt → List HwMap) : Prop :=
  OptionIntoIterAssumption viewOpt optionIntoIter

/-- The shape of the assumption about `Iterator::flatten`, over the types `I` of the outer
iterator, `J` of the inner iterators and `F` of the adapter, and the observations `viewOpt`,
`viewIn` and `viewFlat` of the items they yield: the call never panics, and the adapter yields the
items of each inner iterator in turn.
Domain: every outer iterator; call sites: all translated uses (not restricted). -/
def FlattenAssumption {I J T F : Type} (viewOpt : I → List J) (viewIn : J → List T)
    (viewFlat : F → List T) (flatten : I → Result F) : Prop :=
  ∀ it, ∃ f, flatten it = ok f ∧ viewFlat f = (viewOpt it).flatMap viewIn

/-- Assumption about an external function (register record
`ks2-ext-core-iter-traits-iterator-iterator-flatten-default`).
`flatten` never panics. Seen through the views, the adapter yields the items of each inner
iterator in turn: `FlattenAssumption` at the extracted symbol. Source:
`core/src/iter/traits/iterator.rs`, `Iterator::flatten`, and `core/src/iter/adapters/flatten.rs`.
Domain: every iterator of an option of a hardware `map` adapter; call sites: all translated uses
(not restricted). -/
def FlattenSpec (viewOpt : HwOpt → List HwMap)
    (viewHw : HwMap → List key_parameter.KeyParameter)
    (viewFlat : HwFlat → List key_parameter.KeyParameter) : Prop :=
  FlattenAssumption viewOpt viewHw viewFlat (flattenDefault hwOptIter hwMapInto)

/-- The shape of the assumption about `Iterator::chain`, over the types `A` and `B` of the two
iterators and `C` of the adapter, and the observations `viewA`, `viewB` and `viewC` of the items
they yield: the call never panics, and the adapter yields the items of the first iterator and then
those of the second.
Domain: every pair of iterators; call sites: all translated uses (not restricted). -/
def ChainAssumption {A B C T : Type} (viewA : A → List T) (viewB : B → List T)
    (viewC : C → List T) (chain : A → B → Result C) : Prop :=
  ∀ f m, ∃ c, chain f m = ok c ∧ viewC c = viewA f ++ viewB m

/-- Assumption about an external function (register record
`ks2-ext-core-iter-traits-iterator-iterator-chain-default`).
`chain` never panics. Seen through the views, the adapter yields the items of the first iterator
and then those of the second: `ChainAssumption` at the extracted symbol. Source:
`core/src/iter/traits/iterator.rs`, `Iterator::chain`, and `core/src/iter/adapters/chain.rs`.
Domain: every pair of the two adapters; call sites: all translated uses (not restricted). -/
def ChainSpec (viewFlat : HwFlat → List key_parameter.KeyParameter)
    (viewSw : SwMap → List key_parameter.KeyParameter)
    (viewChain : ParamChain → List key_parameter.KeyParameter) : Prop :=
  ChainAssumption viewFlat viewSw viewChain (chainDefault hwFlatIter swMapInto)

/-- Assumption about an external function (register record
`ks2-ext-core-iter-adapters-chain-chain-insts-coreitertraitsiteratoriterator-next`).
It is `NextAssumption` for the `chain` adapter. Source: `core/src/iter/adapters/chain.rs`,
`Chain::next` (the items of the first iterator, then those of the second). The calls are made by
the `collect` of `read_characteristics_file`.
Domain: every `chain` adapter of the two lists; call sites: all translated uses (not
restricted). -/
def ChainNextSpec (viewChain : ParamChain → List key_parameter.KeyParameter) : Prop :=
  NextAssumption viewChain
    (chainNext hwFlatIter
      swMapIter)

end CharPipeline

/-! ## The names of the files of the legacy database

The loader builds every file name from its root `self.path` by `PathBuf::push` of `String`
components, which the translation builds with `to_owned`, `push_str` and `to_string` (the
translation patches of `make_user_path_name`, `make_legacy_keystore_entry_filename`,
`make_blob_filename`, `make_chr_filename` and `is_empty_user`). The functions below give the bytes
of these paths from the bytes `root` of the root path; `pathPush` is the join of `PathBuf::push`.
The aliases are encoded by `encode_alias` (`encodeAlias`). -/

/-- The bytes that `encode_alias` writes for the byte `c` (legacy_blob.rs:319-333): a byte in
`'0'..='~'` (48 to 126) is kept; any other byte becomes the two bytes `'+' + (c >> 6)` and
`'0' + (c & 0x3F)`. -/
def encodeByte (c : Std.U8) : List Std.U8 :=
  if 48 ≤ c.val ∧ c.val ≤ 126 then [c]
  else [⟨BitVec.ofNat 8 (43 + c.val / 64)⟩, ⟨BitVec.ofNat 8 (48 + c.val % 64)⟩]

/-- The bytes of the encoding of the alias bytes `bs` by `encode_alias`: each byte encoded in
turn. Every byte of the result is in `'+'..='.'` or `'0'..='~'`, so the result is ASCII text.
`decodeNat` reverses it. -/
def encodeAlias (bs : List Std.U8) : List Std.U8 := bs.flatMap encodeByte

/-- The bytes of the directory of the Android user `user` under the root `root`:
`<root>/user_<user>`, with the user in decimal (legacy_blob.rs:931-933, 966, 990). -/
def userDirBytes (root : List Std.U8) (user : utils.AndroidUserId) : List Std.U8 :=
  pathPush root (utf8Bytes ("user_" ++ ExternalsMore.decimal user.val))

/-- The bytes of the path of the legacy keystore entry of the uid `uid` (in the directory of
`user`, its owning user) with the alias bytes `al`: `<root>/user_<user>/<uid>_<encoded alias>`
(doc comment legacy_blob.rs:918-920; code 930-935). -/
def entryFileBytes (root : List Std.U8) (user : utils.AndroidUserId) (uid : utils.AppUid)
    (al : List Std.U8) : List Std.U8 :=
  pathPush (userDirBytes root user)
    (utf8Bytes (ExternalsMore.decimal uid.val ++ "_") ++ encodeAlias al)

/-- The bytes of the path of the key blob file of `uid` with the prefix bytes `pre` and the alias
bytes `al`: `<root>/user_<user>/<uid>_<encoded prefix_alias>` (doc comment legacy_blob.rs:938-939;
code 940-946). -/
def blobFileBytes (root : List Std.U8) (user : utils.AndroidUserId) (uid : utils.AppUid)
    (pre al : List Std.U8) : List Std.U8 :=
  pathPush (userDirBytes root user)
    (utf8Bytes (ExternalsMore.decimal uid.val ++ "_") ++ encodeAlias (pre ++ utf8Bytes "_" ++ al))

/-- The bytes of the path of the characteristics file of `uid` with the prefix bytes `pre` and the
alias bytes `al`: `<root>/user_<user>/.<uid>_chr_<encoded prefix_alias>` (doc comment
legacy_blob.rs:948-949; code 950-956). -/
def chrFileBytes (root : List Std.U8) (user : utils.AndroidUserId) (uid : utils.AppUid)
    (pre al : List Std.U8) : List Std.U8 :=
  pathPush (userDirBytes root user)
    (utf8Bytes ("." ++ ExternalsMore.decimal uid.val ++ "_chr_") ++
      encodeAlias (pre ++ utf8Bytes "_" ++ al))

/-- The bytes of the path of the super key file of `user`: `<root>/user_<user>/.masterkey`
(legacy_blob.rs:958-962). -/
def superKeyFileBytes (root : List Std.U8) (user : utils.AndroidUserId) : List Std.U8 :=
  pathPush (userDirBytes root user) (utf8Bytes ".masterkey")

/-- Assumption about an external function: `PathBuf::as_path` (record
`ks2-ext-std-path-pathbuf-as-path`). It is `PathBufDerefAssumption` at the extracted symbol: the
call never panics and returns a path with the same bytes. Source: `std/src/path.rs`,
`PathBuf::as_path` (`self` through `Deref`, `Path::new(&self.inner)`).
Domain: every `PathBuf`; call sites: legacy_blob.rs:839, 991, 1015, 1233, 1349, 1352. -/
def PathBufAsPathSpec (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) : Prop :=
  PathBufDerefAssumption pview view std.path.PathBuf.as_path

/-- The assumptions about the external functions that build and view the paths of the legacy
database, with the observations `pview` of a `Path` and `view` of a `PathBuf` (their bytes):
`PathBuf::clone`, `PathBuf::push` of a `String` and of a `&str`, the views of a `PathBuf` as a
`Path` (`deref` and `as_path`), and `str::to_owned`, `String::push_str`, `ToString::to_string` and
the dereference of `String`, which build the components. Each is an assumption about an external
function with its own record. -/
def PathSpecs (pview : std.path.Path → List Std.U8) (view : std.path.PathBuf → List Std.U8) :
    Prop :=
  PathBufCloneSpec view ∧ PathBufPushStringSpec view ∧ PathBufPushStrSpec view ∧
    PathBufDerefSpec pview view ∧ PathBufAsPathSpec pview view ∧ ExternalsMore.StrToOwnedSpec ∧
    ExternalsMore.StringPushStrSpec ∧ ExternalsMore.StringDerefSpec ∧ ExternalsMore.ToStringSpec

/-! ## Two helpers of the loader: `encode_alias` and `is_keystore_alias`

The translation keeps both opaque (`EXTRACTION-ISSUES.md`). -/

/-- Unproved assumption about keystore2 code: `LegacyBlobLoader::encode_alias`
(legacy_blob.rs:319-333), over the function `enc`. For an alias whose encoding fits, with the
doubling growth of a `String`, in `isize::MAX` bytes, the call never panics and returns the
ASCII text whose bytes are `encodeAlias` of the bytes of the alias. Above that bound Rust panics
with a capacity overflow, which is outside the assumption (idealisation I5).
Intent: the doc comment legacy_blob.rs:297-318 ("The function cannot fail because we have a
representation for each of the 256 possible values of each byte") and the test
`decode_encode_alias_test` (legacy_blob/tests.rs:30-77), which checks the encoding of a fixed alias
and that `decode_alias` gives back the bytes of every encoded alias.
Domain: aliases with `2 * (encodeAlias t.val).length ≤ isize::MAX`; call sites: legacy_blob.rs:932,
942, 952 (through `EncodeAliasContract`). -/
def EncodeAliasAssumption (enc : Str → Result String) : Prop :=
  ∀ t : Str, 2 * (encodeAlias t.val).length ≤ Std.Isize.max →
    ∃ s, enc t = ok s ∧ utf8Bytes s = encodeAlias t.val

/-- Unproved assumption about keystore2 code: `LegacyBlobLoader::encode_alias` (record
`ks2-ext-legacy-blob-legacyblobloader-encode-alias`), the contract `EncodeAliasAssumption` at the
opaque function.
Intent: legacy_blob.rs:297-318 and the test `decode_encode_alias_test`
(legacy_blob/tests.rs:30-77).
Domain: aliases with `2 * (encodeAlias t.val).length ≤ isize::MAX`; call sites: legacy_blob.rs:932
(`make_legacy_keystore_entry_filename`), 942 (`make_blob_filename`), 952 (`make_chr_filename`). -/
def EncodeAliasContract : Prop :=
  EncodeAliasAssumption legacy_blob.LegacyBlobLoader.encode_alias

/-- The four prefixes of the aliases of Keystore 1.0 entries (`KNOWN_KEYSTORE_PREFIXES`,
legacy_blob.rs:750-751): `USRPKEY_`, `USRSKEY_`, `USRCERT_` and `CACERT_`, with the underscore. -/
def knownKeystorePrefixes : List (List Std.U8) :=
  [utf8Bytes "USRPKEY_", utf8Bytes "USRSKEY_", utf8Bytes "USRCERT_", utf8Bytes "CACERT_"]

/-- Whether the bytes `bs` start with one of the four prefixes. -/
def hasKnownPrefix (bs : List Std.U8) : Bool :=
  knownKeystorePrefixes.any (fun p => p.isPrefixOf bs)

/-- Unproved assumption about keystore2 code: `LegacyBlobLoader::is_keystore_alias`
(legacy_blob.rs:753-757), over the function `isk`: the call never panics and returns `true`
exactly when the bytes of the (encoded) alias start with one of the four prefixes
`USRPKEY_`, `USRSKEY_`, `USRCERT_`, `CACERT_` (the underscore included). `USRPKEY` alone, or a
prefix that is not at the start, does not count.
Intent: the comments legacy_blob.rs:743-748 and 754-755 and the doc comment of
`make_legacy_keystore_entry_filename` (legacy_blob.rs:918-920: "Legacy blob file names must not
use known keystore prefixes"); the doc comment of `list_legacy_keystore_entries_for_user`
(legacy_blob.rs:892-894: "Only returns entries that do not begin with KNOWN_KEYSTORE_PREFIXES").
Domain: every `&str`; call sites: legacy_blob.rs:885, 923 (through `IsKeystoreAliasContract`). -/
def IsKeystoreAliasAssumption (isk : Str → Result Bool) : Prop :=
  ∀ t : Str, isk t = ok (hasKnownPrefix t.val)

/-- Unproved assumption about keystore2 code: `LegacyBlobLoader::is_keystore_alias` (record
`ks2-ext-legacy-blob-legacyblobloader-is-keystore-alias`), the contract
`IsKeystoreAliasAssumption` at the opaque function.
Intent: legacy_blob.rs:743-751, 754-755, 918-920.
Domain: every `&str`; call sites: legacy_blob.rs:885 (`extract_legacy_alias`), 923
(`make_legacy_keystore_entry_filename`). -/
def IsKeystoreAliasContract : Prop :=
  IsKeystoreAliasAssumption legacy_blob.LegacyBlobLoader.is_keystore_alias

/-- The closures that `move_keystore_entry` passes to `move_keystore_file_if_exists` as
`make_filename` (legacy_blob.rs:1202, 1216): `|uid, alias, prefix| self.make_blob_filename(uid,
alias, prefix)` and the same with `make_chr_filename`. Each captures `&self`, so in the translation
its type is that of the loader (a shared reference has the type of the value it points to), and
its drop runs no code. `move_keystore_entry` is opaque, so the translation has no instance for
these closures: the premise states the call of each.
Domain: the two closures of `move_keystore_entry`; call sites: legacy_blob.rs:1202, 1216 (through
the statements of `move_keystore_file_if_exists`). -/
def MakeFilenameClosure
    (inst : FnTrait legacy_blob.LegacyBlobLoader (utils.AppUid × Str × Str) std.path.PathBuf) :
    Prop :=
  (∀ l u a p, inst.call l (u, a, p) = legacy_blob.LegacyBlobLoader.make_blob_filename l u a p) ∨
  (∀ l u a p, inst.call l (u, a, p) = legacy_blob.LegacyBlobLoader.make_chr_filename l u a p)

/-! ## Legacy blob files

`read_generic_blob` opens a file and parses it with `new_from_stream` (legacy_blob.rs:366-471);
the file system is not modelled. A statement observes the file at a path through the partial
observation `file : List Std.U8 → Option FileRead`, a function of the bytes of the path
(idealisation I3: one read per statement): `none` when opening or reading the file has no outcome,
otherwise `some` of the outcome: absent, unreadable, or its bytes. The functions below read the
header of a blob file from its bytes as `new_from_stream` does: the version (byte 0), the type
(byte 1), the flags (byte 2), the size of the info field (byte 3), the IV (bytes 4 to 19), the tag
(bytes 20 to 35), the big-endian length of the value (bytes 36 to 39), the value after the 40
bytes of the header, and the salt, the last 16 bytes, when byte 3 is 16. The two readers require
`System.Platform.numBits = 64` for the recorded AArch64 target (EXTRACTION.md:49-52).
The 40-byte header plus a 32-bit payload length fits in its `usize` (legacy_blob.rs:389-400). -/

/-- What a statement observes of the file at a path when opening and reading it returns: `absent`
(opening it fails with `NotFound`), `failed` (opening or reading it fails with another error), or
its `bytes`. `with_retry_interrupted` repeats an opening that fails with `Interrupted`
(legacy_blob.rs:1084-1096); the observed outcome is that of the final attempt (idealisation I4). A
path whose opening or reading has no outcome is observed as `none`, not as a `FileRead`: a FIFO
without a writer blocks `File::open`, and an opening that keeps failing with `Interrupted` is
retried forever; such a run does not return (I7). -/
inductive FileRead where
  /-- opening the file fails with an error of kind `NotFound` -/
  | absent
  /-- opening or reading the file fails with another error (an `io::Error` from the OS) -/
  | failed
  /-- the file is read; these are its bytes -/
  | bytes (bs : List Std.U8)

/-- The byte at position `i` of a blob file, as a number (0 past the end). -/
def blobByte (bs : List Std.U8) (i : Nat) : Nat := (bs.getD i 0#u8).val

/-- The length of the value of a blob file: the big-endian `u32` at bytes 36 to 39
(legacy_blob.rs:389-391). -/
def blobLength (bs : List Std.U8) : Nat :=
  16777216 * blobByte bs 36 + 65536 * blobByte bs 37 + 256 * blobByte bs 38 + blobByte bs 39

/-- The value of a blob file: the `blobLength` bytes after the header of 40 bytes. -/
def blobPayload (bs : List Std.U8) : List Std.U8 := (bs.drop 40).take (blobLength bs)

/-- The IV of a blob file: bytes 4 to 19. -/
def blobIv (bs : List Std.U8) : List Std.U8 := (bs.drop 4).take 16

/-- The AEAD tag of a blob file: bytes 20 to 35. -/
def blobTag (bs : List Std.U8) : List Std.U8 := (bs.drop 20).take 16

/-- The salt of a blob file: its last 16 bytes when byte 3 (the size of the info field) is 16,
otherwise none (legacy_blob.rs:379-382). -/
def blobSalt (bs : List Std.U8) : Option (List Std.U8) :=
  if blobByte bs 3 = 16 then some (bs.drop (bs.length - 16)) else none

/-- Whether a blob file is encrypted: bit `ENCRYPTED` (0) or `SUPER_ENCRYPTED` (2) of its flags
is set (legacy_blob.rs:378). -/
def blobEncrypted (bs : List Std.U8) : Bool :=
  Nat.testBit (blobByte bs 2) 0 || Nat.testBit (blobByte bs 2) 2

/-- The header of a blob file is complete, its version is 3 and the file holds its value
(legacy_blob.rs:370-397). -/
def BlobHeaderOk (bs : List Std.U8) : Prop :=
  40 ≤ bs.length ∧ blobByte bs 0 = 3 ∧ 40 + blobLength bs ≤ bs.length

/-- The value that `new_from_stream` builds from the bytes `bs` of a blob file whose header is
complete (legacy_blob.rs:399-461), by the type (byte 1) and whether the file is encrypted:
`Generic` (type 1), `EncryptedGeneric` (type 1, encrypted), `Characteristics` (5),
`EncryptedCharacteristics` (5, encrypted), `CharacteristicsCache` (6), `PwEncrypted` (2 with the
key size 16, `AES_128_KEY_LENGTH`, or 7 with 32, `AES_256_KEY_LENGTH`, both with a salt) and
`Encrypted` (4, encrypted). The vectors hold the value, the IV, the tag and the salt of the file.
An unencrypted type 4 (`Decrypted`, a `ZVec` built by `try_into`) is described by `BlobKmPlain`
instead, because its `ZVec` is not determined by the bytes. -/
def BlobValueOf (bs : List Std.U8) : legacy_blob.BlobValue → Prop
  | .Generic d => blobByte bs 1 = 1 ∧ blobEncrypted bs = false ∧ d.val = blobPayload bs
  | .EncryptedGeneric iv tag d => blobByte bs 1 = 1 ∧ blobEncrypted bs = true ∧
      iv.val = blobIv bs ∧ tag.val = blobTag bs ∧ d.val = blobPayload bs
  | .Characteristics d => blobByte bs 1 = 5 ∧ blobEncrypted bs = false ∧ d.val = blobPayload bs
  | .EncryptedCharacteristics iv tag d => blobByte bs 1 = 5 ∧ blobEncrypted bs = true ∧
      iv.val = blobIv bs ∧ tag.val = blobTag bs ∧ d.val = blobPayload bs
  | .CharacteristicsCache d => blobByte bs 1 = 6 ∧ d.val = blobPayload bs
  | .PwEncrypted iv tag d salt n =>
      ((blobByte bs 1 = 2 ∧ n.val = 16) ∨ (blobByte bs 1 = 7 ∧ n.val = 32)) ∧
      blobSalt bs = some salt.val ∧ iv.val = blobIv bs ∧ tag.val = blobTag bs ∧
      d.val = blobPayload bs
  | .Encrypted iv tag d => blobByte bs 1 = 4 ∧ blobEncrypted bs = true ∧
      iv.val = blobIv bs ∧ tag.val = blobTag bs ∧ d.val = blobPayload bs
  | .Decrypted _ => False

/-- A blob file holds a Keymaster blob that is not encrypted: its header is good, its type is 4
(`KM_BLOB`) and neither encryption flag is set. `new_from_stream` converts its value into a `ZVec`
with `try_into` (legacy_blob.rs:457-460): `TryFrom<&[u8]> for ZVec` (crypto/zvec.rs:116-126) makes
the vector with `ZVec::new`, whose `mlock` can fail, and copies the bytes. -/
def BlobKmPlain (bs : List Std.U8) : Prop :=
  BlobHeaderOk bs ∧ blobByte bs 1 = 4 ∧ blobEncrypted bs = false

/-- The header of a blob file is cut off, or its version is 3 and the file is shorter than its
value: on the 64-bit target `new_from_stream` returns `Error::BadLen`
(legacy_blob.rs:370-372, 392-397). -/
def BlobBadLen (bs : List Std.U8) : Prop :=
  bs.length < 40 ∨ (blobByte bs 0 = 3 ∧ 40 ≤ bs.length ∧ bs.length < 40 + blobLength bs)

/-- `new_from_stream` returns `Rc VALUE_CORRUPTED`: the header is complete and the version is not
3 (legacy_blob.rs:384-387), or the header is good and the type is a super key type (2 or 7)
without a salt, or an unknown type (legacy_blob.rs:462-470). -/
def BlobCorrupted (bs : List Std.U8) : Prop :=
  (40 ≤ bs.length ∧ blobByte bs 0 ≠ 3) ∨
  (BlobHeaderOk bs ∧ (((blobByte bs 1 = 2 ∨ blobByte bs 1 = 7) ∧ blobSalt bs = none) ∨
    blobByte bs 1 ∉ [1, 2, 4, 5, 6, 7]))

/-- The outcome of the conversion of the value of an unencrypted Keymaster blob into a `ZVec`
(`TryFrom<&[u8]> for ZVec`, crypto/zvec.rs:116-126, called by `new_from_stream` at
legacy_blob.rs:457-460), a function of the bytes of the value (idealisation I3: one conversion per
statement): `Ok z`, or the error of the `mlock` of `ZVec::new` (crypto/zvec.rs:46-54). -/
abbrev ZVecConv : Type :=
  List Std.U8 → core.result.Result keystore2_crypto.zvec.ZVec keystore2_crypto.zvec.Error

open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode in
/-- The outcome `r` of reading a blob file with the bytes `bs`, with the observation `zconv` of the
conversion of an unencrypted Keymaster blob, the classifier `root` of an error and the observation
`walks` of errors whose cause chain can be walked: a file whose header is good gives the blob with
the flags of the file (byte 2) and the value of `BlobValueOf`; an unencrypted Keymaster blob
(`BlobKmPlain`) gives `Decrypted z` when the conversion of its value gives `z`, and an error of
class `other` (the `ZVec` error) when it fails; a short file gives an error of class `other` (a
`legacy_blob::Error`); a file of another version, a super key without a salt or an unknown type
gives an error with the root cause `Rc VALUE_CORRUPTED`. Each error is a chain of `context` errors
over an error without a source (an `io::Error` of the OS, a `legacy_blob::Error`, a
`keystore2::error::Error` or a `ZVec` error), so its cause chain can be walked (`walks`). -/
def BlobBytesRead {Err : Type} (_h64 : System.Platform.numBits = 64) (zconv : ZVecConv)
    (root : Err → ErrRoot) (walks : Err → Prop)
    (bs : List Std.U8) (r : Result (core.result.Result (Option legacy_blob.Blob) Err)) : Prop :=
  (BlobHeaderOk bs → ∀ v, BlobValueOf bs v →
    r = ok (.Ok (some { flags := bs.getD 2 0#u8, value := v }))) ∧
  (BlobKmPlain bs → ∀ z, zconv (blobPayload bs) = .Ok z →
    r = ok (.Ok (some { flags := bs.getD 2 0#u8, value := .Decrypted z }))) ∧
  (BlobKmPlain bs → ∀ x, zconv (blobPayload bs) = .Err x →
    ∃ e, r = ok (.Err e) ∧ root e = ErrRoot.other ∧ walks e) ∧
  (BlobBadLen bs → ∃ e, r = ok (.Err e) ∧ root e = ErrRoot.other ∧ walks e) ∧
  (BlobCorrupted bs → ∀ rc, VALUE_CORRUPTED = ok rc →
    ∃ e, r = ok (.Err e) ∧ root e = ErrRoot.ks (error.Error.Rc rc) ∧ walks e)

/-- The forward clauses of `ReadGenericBlobAssumption`, without the return converse: for every
path `p`, an absent file (`file (pview p) = some .absent`) gives `Ok None`, a file that cannot be
opened or read gives an error of class `other` whose cause chain can be walked, and a file with the
bytes `bs` gives the outcome `BlobBytesRead` on `bs`. It says nothing about a path with
`file (pview p) = none`. Arguments as in `ReadGenericBlobAssumption`. -/
def ReadGenericBlobForwardAssumption {Err : Type} (h64 : System.Platform.numBits = 64)
    (pview : std.path.Path → List Std.U8)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv) (root : Err → ErrRoot)
    (walks : Err → Prop)
    (rgb : std.path.Path → Result (core.result.Result (Option legacy_blob.Blob) Err)) : Prop :=
  ∀ p, (file (pview p) = some .absent → rgb p = ok (.Ok none)) ∧
    (file (pview p) = some .failed →
      ∃ e, rgb p = ok (.Err e) ∧ root e = ErrRoot.other ∧ walks e) ∧
    (∀ bs, file (pview p) = some (.bytes bs) → BlobBytesRead h64 zconv root walks bs (rgb p))

/-- The forward-only clauses `ReadGenericBlobForwardAssumption` at the function
`LegacyBlobLoader::read_generic_blob`, without the return converse of `ReadGenericBlobContract`. -/
def ReadGenericBlobForwardContract (h64 : System.Platform.numBits = 64)
    (pview : std.path.Path → List Std.U8)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv) (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) : Prop :=
  ReadGenericBlobForwardAssumption h64 pview file zconv root walks
    legacy_blob.LegacyBlobLoader.read_generic_blob

/-- Unproved assumption about keystore2 code: `LegacyBlobLoader::read_generic_blob`
(legacy_blob.rs:778-788), over the observation `pview` of the bytes of a path, the partial
observation `file` of the file at a path (by its bytes), the observation `zconv` of the conversion
of an unencrypted Keymaster blob, the classifier `root`, the observation `walks` and the function
`rgb`. For a path `p` whose opening and reading return (`file` gives `some`; the outcome of the
final `File::open`, after the retries on `Interrupted`, idealisation I4), the call does not panic:
an absent file gives `Ok None`; a file that cannot be opened or read gives an error of class
`other` (an `io::Error` from the OS, with a context) whose cause chain can be walked; a file with
the bytes `bs` gives the outcome `BlobBytesRead` of `new_from_stream` on `bs`, with a context added
to an error. Conversely, `read_generic_blob` opens and reads `p` before returning
(legacy_blob.rs:778-788), so a path whose opening or reading has no outcome (`file` gives `none`,
idealisation I7) never returns: every returning call `rgb p = ok y` has `file (pview p) = some fr`
for some `fr`.
Intent: the code and comments of `new_from_stream` (legacy_blob.rs:366-471, the header layout at
268-279) and `read_generic_blob` (778-788: `NotFound` gives `Ok(None)`); the tests
`read_golden_key_blob_test`, `read_golden_key_blob_too_short_test` and `test_legacy_blobs`
(legacy_blob/tests.rs:80-102, 138-145, 177-297; the last reads an unencrypted Keymaster blob as
`Decrypted` of its value, 255-262), whose files are the vectors of
legacy_blob/test_utils/legacy_blob_test_vectors.rs.
Domain: the 64-bit AArch64 extraction target, paths whose opening and reading return (`file` gives
`some`) and runs that return, the final outcome of `File::open`; call sites: legacy_blob.rs:698
(`read_characteristics_file`), 1316 (`load_super_key`) (through `ReadGenericBlobContract`). -/
def ReadGenericBlobAssumption {Err : Type} (h64 : System.Platform.numBits = 64)
    (pview : std.path.Path → List Std.U8)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv) (root : Err → ErrRoot)
    (walks : Err → Prop)
    (rgb : std.path.Path → Result (core.result.Result (Option legacy_blob.Blob) Err)) : Prop :=
  ReadGenericBlobForwardAssumption h64 pview file zconv root walks rgb ∧
  (∀ p y, rgb p = ok y → ∃ fr, file (pview p) = some fr)

/-- Unproved assumption about keystore2 code: `LegacyBlobLoader::read_generic_blob` (record
`ks2-ext-legacy-blob-legacyblobloader-read-generic-blob`), the contract
`ReadGenericBlobAssumption` at the opaque function.
Intent: legacy_blob.rs:268-279, 366-471, 778-788 and the tests `read_golden_key_blob_test`,
`read_golden_key_blob_too_short_test`, `test_legacy_blobs`.
Domain: the 64-bit AArch64 extraction target, paths whose opening and reading return, the final
outcome of `File::open`; call sites: legacy_blob.rs:698, 1316 (the calls in `read_km_blob_file` and
`load_by_uid_alias` are in functions the translation keeps opaque). -/
def ReadGenericBlobContract (h64 : System.Platform.numBits = 64)
    (pview : std.path.Path → List Std.U8)
    (file : List Std.U8 → Option FileRead) (zconv : ZVecConv) (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) : Prop :=
  ReadGenericBlobAssumption h64 pview file zconv root walks
    legacy_blob.LegacyBlobLoader.read_generic_blob

/-- The arguments of the decryption closure: the ciphertext, the IV, the tag, an optional salt and
an optional key size. -/
abbrev DecryptArgs : Type :=
  (Slice Std.U8) × (Slice Std.U8) × (Slice Std.U8) × (Option (Slice Std.U8)) × (Option Std.Usize)

/-- The type of the decryption closure that `read_generic_blob_decrypt_with` and
`read_legacy_keystore_entry` take: it is called with the ciphertext, the IV, the tag, an optional
salt and an optional key size. -/
abbrev DecryptFn (F : Type) : Type :=
  FnOnceTrait F DecryptArgs (core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error)

/-- The view of a `ZVec` as a slice (the extracted `deref` of `ZVec`). -/
noncomputable abbrev zvecSlice : keystore2_crypto.zvec.ZVec → Result (Slice Std.U8) :=
  keystore2_crypto.zvec.ZVec.Insts.CoreOpsDerefDerefSliceU8.deref

/-- The outcome `out` of a decryption step whose call returned `r`, with the classifiers `root`
and `detail` and the observation `walks`: a plaintext `z` whose slice view is `s` gives `Ok` of
(`wrap` of) a blob with the flags `flags` and a value `v` for which `mk z s v` holds; an error `x`
whose cause chain can be walked (`walks x`, the premise of `AnyDetailCtxSpec`) gives an error with
the root cause of `x` (and the same `detail`) whose cause chain can be walked too (`context` adds
one link in front of the chain of `x`); a panic of the call is passed on. -/
def DecryptOutcome {Err T : Type} (root : Err → ErrRoot) (detail : Err → ExternalsMore.ErrDetail)
    (walks : Err → Prop)
    (r : Result (core.result.Result keystore2_crypto.zvec.ZVec Err)) (flags : Std.U8)
    (mk : keystore2_crypto.zvec.ZVec → Slice Std.U8 → legacy_blob.BlobValue → Prop)
    (wrap : legacy_blob.Blob → T) (out : Result (core.result.Result T Err)) : Prop :=
  (∀ z s, r = ok (.Ok z) → zvecSlice z = ok s →
    ∃ v, mk z s v ∧ out = ok (.Ok (wrap { flags := flags, value := v }))) ∧
  (∀ x, r = ok (.Err x) → walks x →
    ∃ e, out = ok (.Err e) ∧ root e = root x ∧ detail e = detail x ∧ walks e) ∧
  (∀ er, r = fail er → out = fail er)

/-- The value `Generic` of the bytes of the slice `s`. -/
def GenericOf (s : Slice Std.U8) (v : legacy_blob.BlobValue) : Prop :=
  ∃ d, v = .Generic d ∧ d.val = s.val

/-- The arguments `a` with which `new_from_stream_decrypt_with` calls the decryption closure for the
blob value `v` (legacy_blob.rs:491-506): for `Encrypted` and `EncryptedGeneric` the ciphertext, the
IV, the tag, no salt and no key size; for `PwEncrypted` the ciphertext, the IV, the tag, the salt
and the key size of the file (16 for type 2, 32 for type 7). The closure is not called for the
other values. -/
def CallbackArgs (v : legacy_blob.BlobValue) (a : DecryptArgs) : Prop :=
  match v with
  | .Encrypted iv tag d | .EncryptedGeneric iv tag d =>
    a = (alloc.vec.Vec.deref d, alloc.vec.Vec.deref iv, alloc.vec.Vec.deref tag, none, none)
  | .PwEncrypted iv tag d salt n =>
    a = (alloc.vec.Vec.deref d, alloc.vec.Vec.deref iv, alloc.vec.Vec.deref tag,
      some (alloc.vec.Vec.deref salt), some n)
  | _ => False

open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode in
/-- Unproved assumption about keystore2 code: `LegacyBlobLoader::read_generic_blob_decrypt_with`
(legacy_blob.rs:790-803, with `new_from_stream_decrypt_with`, 485-511), over the closure instance
`inst`, the observations `pview` and `file` (as in `ReadGenericBlobAssumption`), the classifiers
`root` and `detail`, the observations `walks` and `drops`, and the function `rgbd`. `drops f`
observes that dropping the closure value `f` returns: the translation runs no destructor
(idealisation I1), and a closure that owns a value whose drop panics (a `KeyIdGuard` when the key
id lock is poisoned, database.rs:629-635) panics when it is dropped. `file` observes the outcome of
the final `File::open`, after the retries that `with_retry_interrupted` makes on `Interrupted`
(legacy_blob.rs:1084-1096; idealisation I4). Conversely, `read_generic_blob_decrypt_with` opens
and reads `p` before returning (legacy_blob.rs:790-803), so a path whose opening or reading has no
outcome (`file` gives `none`, idealisation I7) never returns: every returning call `rgbd p f = ok y`
has `file (pview p) = some fr` for some `fr`. For a path `p` and a closure `f`:
* when the closure is not called (the file is absent or unreadable, its header is bad, or its
  value is `Generic`, `Characteristics`, `EncryptedCharacteristics` or `CharacteristicsCache`,
  which are returned as they are read), it is dropped unused, which is stated only for a closure
  whose drop returns (`drops f`): the outcome is that of `read_generic_blob`, and each error has a
  cause chain that can be walked;
* when the value is `EncryptedGeneric`, `Encrypted` or `PwEncrypted`, the closure is called once,
  with the arguments of `CallbackArgs` (for `PwEncrypted` the salt and the key size of the file),
  and the outcome is `Generic` of the bytes of the plaintext for `EncryptedGeneric` (the
  temporary `ZVec` is dropped) and `Decrypted` of the plaintext for the other two, with the flags
  of the file kept; the error of the closure with its root cause when its cause chain can be
  walked; or its panic.
For a plaintext Keymaster file, `zconv` observes the payload conversion (legacy_blob.rs:457-460).
The callback stays unused. Success gives `Decrypted` and conversion failure gives a walkable
error of class `other`. For every observed file outcome, `called p f` records whether the reader
invoked its closure, even when dropping the unused closure fails.
Intent: the doc comment of `new_from_stream_decrypt_with` (legacy_blob.rs:473-484: "The callback
is only called if the to-be-read blob is encrypted", and the arguments of the callback), its code
(485-511), and the tests `read_golden_key_blob_test` (legacy_blob/tests.rs:80-102: a callback that
must not be called) and `read_aes_gcm_encrypted_key_blob_test` (105-135: the arguments of the
callback for an `Encrypted` blob, and its plaintext as `Decrypted`).
Domain: the 64-bit AArch64 extraction target, paths whose opening and reading return and runs that
return, closures
whose drop returns (`drops`) where the closure is dropped unused, closure errors whose cause chain
can be walked, the final outcome of `File::open`; call sites: legacy_blob.rs:820
(`read_legacy_keystore_entry`, through `ReadGenericBlobDecryptWithContract`). -/
def ReadGenericBlobDecryptWithAssumption {F Err : Type} (_h64 : System.Platform.numBits = 64)
    (inst : FnOnceTrait F ((Slice Std.U8) × (Slice Std.U8) × (Slice Std.U8) ×
      (Option (Slice Std.U8)) × (Option Std.Usize))
      (core.result.Result keystore2_crypto.zvec.ZVec Err))
    (pview : std.path.Path → List Std.U8) (file : List Std.U8 → Option FileRead)
    (root : Err → ErrRoot) (detail : Err → ExternalsMore.ErrDetail) (walks : Err → Prop)
    (drops : F → Prop) (zconv : ZVecConv) (called : std.path.Path → F → Bool)
    (rgbd : std.path.Path → F → Result (core.result.Result (Option legacy_blob.Blob) Err)) :
    Prop :=
  (∀ p f,
    (∀ observed, file (pview p) = some observed → (called p f = true ↔
      match observed with
      | .bytes bs => BlobHeaderOk bs ∧ ∃ v a, BlobValueOf bs v ∧ CallbackArgs v a
      | .absent | .failed => False)) ∧
    (drops f →
      (file (pview p) = some .absent → rgbd p f = ok (.Ok none)) ∧
      (file (pview p) = some .failed →
        ∃ e, rgbd p f = ok (.Err e) ∧ root e = ErrRoot.other ∧ walks e) ∧
      (∀ bs, file (pview p) = some (.bytes bs) →
        (BlobBadLen bs → ∃ e, rgbd p f = ok (.Err e) ∧ root e = ErrRoot.other ∧ walks e) ∧
        (BlobCorrupted bs → ∀ rc, VALUE_CORRUPTED = ok rc →
          ∃ e, rgbd p f = ok (.Err e) ∧ root e = ErrRoot.ks (error.Error.Rc rc) ∧ walks e) ∧
        (BlobHeaderOk bs → ∀ v, BlobValueOf bs v →
          (blobValueIndex v = 0 ∨ blobValueIndex v = 1 ∨ blobValueIndex v = 2 ∨
            blobValueIndex v = 3) →
          rgbd p f = ok (.Ok (some { flags := bs.getD 2 0#u8, value := v }))) ∧
        (BlobKmPlain bs → called p f = false ∧
          (∀ z, zconv (blobPayload bs) = .Ok z →
            rgbd p f = ok (.Ok (some { flags := bs.getD 2 0#u8, value := .Decrypted z }))) ∧
          (∀ x, zconv (blobPayload bs) = .Err x →
            ∃ e, rgbd p f = ok (.Err e) ∧ root e = ErrRoot.other ∧ walks e)))) ∧
    (∀ bs iv tag d, file (pview p) = some (.bytes bs) → BlobHeaderOk bs →
      BlobValueOf bs (.EncryptedGeneric iv tag d) →
      called p f = true ∧ DecryptOutcome root detail walks
        (inst.call_once f (alloc.vec.Vec.deref d, alloc.vec.Vec.deref iv, alloc.vec.Vec.deref tag,
          none, none))
        (bs.getD 2 0#u8) (fun _ s v => GenericOf s v) some (rgbd p f)) ∧
    (∀ bs iv tag d, file (pview p) = some (.bytes bs) → BlobHeaderOk bs →
      BlobValueOf bs (.Encrypted iv tag d) →
      called p f = true ∧ DecryptOutcome root detail walks
        (inst.call_once f (alloc.vec.Vec.deref d, alloc.vec.Vec.deref iv, alloc.vec.Vec.deref tag,
          none, none))
        (bs.getD 2 0#u8) (fun z _ v => v = .Decrypted z) some (rgbd p f)) ∧
    (∀ bs iv tag d salt n, file (pview p) = some (.bytes bs) → BlobHeaderOk bs →
      BlobValueOf bs (.PwEncrypted iv tag d salt n) →
      called p f = true ∧ DecryptOutcome root detail walks
        (inst.call_once f (alloc.vec.Vec.deref d, alloc.vec.Vec.deref iv, alloc.vec.Vec.deref tag,
          some (alloc.vec.Vec.deref salt), some n))
        (bs.getD 2 0#u8) (fun z _ v => v = .Decrypted z) some (rgbd p f))) ∧
  (∀ p f y, rgbd p f = ok y → ∃ fr, file (pview p) = some fr)

/-- The error `x` is the one that the decryption closure of `import_one_legacy_entry` returns when
the user has no super key: `Err(Error::sys()).context("No key found for user. Device may be
locked.")` (legacykeystore/lib.rs:523-524). `Error` there is the error type of the legacy keystore
crate (legacykeystore/lib.rs:182-198), not keystore2's `error::Error`: `Error::sys()` is
`Error::Error(ERROR_SYSTEM_ERROR)`, and `ERROR_SYSTEM_ERROR` is 4
(aidl/android/security/legacykeystore/ILegacyKeystore.aidl:45). That crate is not translated, so the
error is given by its observations: the class `other` (`ErrRoot` names no type of that crate, so it
differs from the class `ks (Rc SYSTEM_ERROR)` of keystore2's `Error::sys()`), the finer observation
`legacyKeystore (some 4)`, and a cause chain that can be walked (the context error, then the
`Error`, which has no source). -/
def NoSuperKeyError {Err : Type} (root : Err → ErrRoot) (detail : Err → ExternalsMore.ErrDetail)
    (walks : Err → Prop) (x : Err) : Prop :=
  root x = ErrRoot.other ∧ detail x = .legacyKeystore (some 4#i32) ∧ walks x

/-- The shape of the premise `EntryDecryptClosure`, over the type `K` of the super keys, the
decryption `dec` with a super key, the classifiers `root` and `detail`, the observation `walks` and
the closure instance `inst`, whose state is the captured uid. For the uid `u`, every call returns
the decryption by one key `k` of the ciphertext, the IV and the tag (the salt and the key size are
ignored), or every call returns an error `NoSuperKeyError`, or every call panics.
Domain: closures of the type `AppUid`; call sites: legacykeystore/lib.rs:516 (through
`EntryDecryptClosure`). -/
def EntryDecryptClosureShape {K Err : Type}
    (dec : K → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result keystore2_crypto.zvec.ZVec Err))
    (root : Err → ErrRoot) (detail : Err → ExternalsMore.ErrDetail) (walks : Err → Prop)
    (inst : FnOnceTrait utils.AppUid ((Slice Std.U8) × (Slice Std.U8) × (Slice Std.U8) ×
      (Option (Slice Std.U8)) × (Option Std.Usize))
      (core.result.Result keystore2_crypto.zvec.ZVec Err)) : Prop :=
  ∀ u, (∃ k, ∀ data iv tag salt n, inst.call_once u (data, iv, tag, salt, n) = dec k data iv tag) ∨
    (∀ a, ∃ x, inst.call_once u a = ok (.Err x) ∧ NoSuperKeyError root detail walks x) ∨
    (∀ a, ∃ er, inst.call_once u a = fail er)

/-- The decryption closure that keystore2 passes to `read_legacy_keystore_entry`, over its
instance `inst`, the classifiers `root` and `detail` and the observation `walks`: the closure of
`import_one_legacy_entry` (legacykeystore/lib.rs:516-525), the one call that reaches
`read_generic_blob_decrypt_with` (legacy_blob.rs:820). It captures `&uid`, so the translation gives
it the type `AppUid` of its capture. It is in a crate that the translation does not extract, so
this premise states its body (`EntryDecryptClosureShape` with the decryption of `SuperKey`). For the
uid `u` that it captures, it looks up the credential encrypted super key of the user of `u` in the
global `SUPER_KEY` (`get_credential_encrypted_key_by_user_id`, super_key.rs:417-430, an
`Arc<SuperKey>`):
* with a key `s`, it returns `s.decrypt(ciphertext, iv, tag)`, the decryption of `SuperKey`
  (super_key.rs:181-188), which reads only the bytes of the three slices;
* without a key, it returns the error of the legacy keystore crate, `NoSuperKeyError`;
* when the lock of `SUPER_KEY` is poisoned, `unwrap` panics.
The global is read once per statement (idealisation I3), so for one uid every call takes the same
branch. A closure that ignores the uid and returns another result, whose result depends on the
addresses of the slices, or that takes another branch from one call to the next, is outside the
domain.
Intent: the closure body legacykeystore/lib.rs:516-525 and the error type of its crate
(legacykeystore/lib.rs:182-198).
Domain: the one closure of keystore2; call sites: legacykeystore/lib.rs:516 (through
`read_legacy_keystore_entry`, legacy_blob.rs:820). -/
def EntryDecryptClosure (root : anyhow.Error → ErrRoot)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (inst : DecryptFn utils.AppUid) : Prop :=
  EntryDecryptClosureShape (fun (s : super_key.SuperKey) =>
    super_key.SuperKey.Insts.Keystore2UtilsAesGcm.decrypt s) root detail walks inst

/-- Unproved assumption about keystore2 code: `LegacyBlobLoader::read_generic_blob_decrypt_with`
(record `ks2-ext-legacy-blob-legacyblobloader-read-generic-blob-decrypt-with`), the contract
`ReadGenericBlobDecryptWithAssumption` at the opaque function, for the one closure that keystore2
passes (`EntryDecryptClosure`, of type `AppUid`). Where the closure is dropped unused, the premise
is on the closure value (`drops`), not on its type: keystore2's closure captures `&uid`, a shared
reference, and its drop does nothing (legacykeystore/lib.rs:516-525), so `drops` holds of it; but
a closure that owns a `KeyIdGuard`, whose drop panics when the key id lock is poisoned, has the same
Lean type, as `AppUid` and `KeyIdGuard` are both `i64` in the translation.
Intent: legacy_blob.rs:473-511, 790-803 and the tests `read_golden_key_blob_test`,
`read_aes_gcm_encrypted_key_blob_test` (legacy_blob/tests.rs:80-135).
Domain: the 64-bit AArch64 extraction target, the closure of legacykeystore/lib.rs:516-525
(`EntryDecryptClosure`), paths whose opening
and reading return, closures whose drop returns where the closure is dropped unused, closure errors
whose cause chain can be walked, the final outcome of `File::open`; call sites:
legacy_blob.rs:820. -/
def ReadGenericBlobDecryptWithContract (h64 : System.Platform.numBits = 64)
    (pview : std.path.Path → List Std.U8)
    (file : List Std.U8 → Option FileRead) (root : anyhow.Error → ErrRoot)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (drops : utils.AppUid → Prop) (zconv : ZVecConv)
    (called : DecryptFn utils.AppUid → std.path.Path → utils.AppUid → Bool) : Prop :=
  ∀ inst : DecryptFn utils.AppUid, EntryDecryptClosure root detail walks inst →
    ReadGenericBlobDecryptWithAssumption h64 inst pview file root detail walks drops zconv
      (called inst)
      (legacy_blob.LegacyBlobLoader.read_generic_blob_decrypt_with inst)

/-! ## Decryption with the super key -/

/-- The value `Characteristics` of the bytes of the slice `s`. -/
def CharacteristicsOf (s : Slice Std.U8) (v : legacy_blob.BlobValue) : Prop :=
  ∃ d, v = .Characteristics d ∧ d.val = s.val

/-- The decryption with the super key `k` that `decrypt_if_required` makes (legacy_blob.rs:644-647,
659-662, 673-676): the `Arc` is dereferenced to the `dyn AesGcm` object, whose `decrypt` is called
with the ciphertext, the IV and the tag, in that order. -/
noncomputable def superKeyDecrypt
    (k : alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn)))
    (data iv tag : Slice Std.U8) :
    Result (core.result.Result keystore2_crypto.zvec.ZVec anyhow.Error) := do
  let d ← alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global k
  d.inst.decrypt d.value data iv tag

/-- The super key `k` is keystore2's `SuperKey` behind the `Arc`: dereferencing it gives the
trait object of a `SuperKey` value `s` with the `AesGcm` implementation of super_key.rs:181-197, so
`superKeyDecrypt k` is `s.decrypt`, which reads only the bytes of the ciphertext, the IV and the
tag. Every key that keystore2 passes to `decrypt_if_required` is of this kind: it comes from
`get_credential_encrypted_key_by_user_id` (super_key.rs:417-423, an `Arc<SuperKey>` converted to
`Arc<dyn AesGcm>`), through `with_try_import` (legacy_importer.rs:297, 335). -/
def SuperKeyArc (k : alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))) : Prop :=
  ∃ s : super_key.SuperKey, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global k =
    ok ⟨super_key.SuperKey, super_key.SuperKey.Insts.Keystore2UtilsAesGcm, s⟩

/-- Unproved assumption about keystore2 code: `LegacyBlobLoader::decrypt_if_required`
(legacy_blob.rs:625-688), over the keys `isKey` that it is stated for, the decryption `dec` with a
super key, the classifiers `root` and `detail`, the observation `walks` and the function `dir`.
By the variant of the value of the blob `b`:
* `Generic`, `Characteristics`, `CharacteristicsCache` and `Decrypted` (plaintext) are returned
  unchanged, with or without a key;
* `EncryptedCharacteristics`, `Encrypted` and `EncryptedGeneric` without a key, and `PwEncrypted`
  with or without one, give an error whose root cause is `Error::LockedComponent` (class `other`,
  `detail` `LockedComponent`) and whose cause chain can be walked (`walks`: the chain ends at
  `LockedComponent`, which has no source);
* with a key `k` in `isKey`, the three variants call `dec k` once on the ciphertext, the IV and the
  tag of the blob (`DecryptOutcome`): a plaintext gives `Characteristics` of its bytes, `Decrypted`
  of it, or `Generic` of its bytes, with the flags of the blob kept; an error whose cause chain can
  be walked is returned with its root cause, and its cause chain can be walked; a panic is passed
  on.
The plaintext `ZVec` of `EncryptedCharacteristics` and `EncryptedGeneric` is a temporary: its
bytes are copied into a `Vec` and it is dropped (legacy_blob.rs:644-652, 669-679), which zeroes its
buffer and unlocks it (`munlock`, crypto/zvec.rs:74-89); the model runs no destructor, so this
dropped effect is not represented (idealisation I1).
Intent: the doc comment legacy_blob.rs:625-632 (the mapping of the variants; "If no super key is
given or BlobValue::PwEncrypted is encountered, Err(Error::LockedComponent) is returned"), the test
`test_with_encrypted_characteristics` (legacy_blob/tests.rs:314-400: `LockedComponent` at the root
cause without the key, the decrypted parameters with it) and the caller legacy_importer.rs:606-624,
which downcasts the root cause to `LockedComponent`.
Domain: every blob; decryption with keys in `isKey`, errors whose cause chain can be walked;
call sites: legacy_blob.rs:706 (`read_characteristics_file`, through
`DecryptIfRequiredContract`). -/
def DecryptIfRequiredAssumption {K Err : Type} (isKey : K → Prop)
    (dec : K → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result keystore2_crypto.zvec.ZVec Err))
    (root : Err → ErrRoot) (detail : Err → ExternalsMore.ErrDetail) (walks : Err → Prop)
    (dir : Option K → legacy_blob.Blob → Result (core.result.Result legacy_blob.Blob Err)) :
    Prop :=
  (∀ sk b, (blobValueIndex b.value = 0 ∨ blobValueIndex b.value = 1 ∨
      blobValueIndex b.value = 3 ∨ blobValueIndex b.value = 7) → dir sk b = ok (.Ok b)) ∧
  (∀ sk b, ((sk = none ∧ (blobValueIndex b.value = 2 ∨ blobValueIndex b.value = 5 ∨
      blobValueIndex b.value = 6)) ∨ blobValueIndex b.value = 4) →
    ∃ e, dir sk b = ok (.Err e) ∧ root e = ErrRoot.other ∧
      detail e = .legacy legacy_blob.Error.LockedComponent ∧ walks e) ∧
  (∀ k flags iv tag d, isKey k → DecryptOutcome root detail walks
    (dec k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv) (alloc.vec.Vec.deref tag)) flags
    (fun _ s v => CharacteristicsOf s v) id
    (dir (some k) { flags := flags, value := .EncryptedCharacteristics iv tag d })) ∧
  (∀ k flags iv tag d, isKey k → DecryptOutcome root detail walks
    (dec k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv) (alloc.vec.Vec.deref tag)) flags
    (fun z _ v => v = .Decrypted z) id
    (dir (some k) { flags := flags, value := .Encrypted iv tag d })) ∧
  (∀ k flags iv tag d, isKey k → DecryptOutcome root detail walks
    (dec k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv) (alloc.vec.Vec.deref tag)) flags
    (fun _ s v => GenericOf s v) id
    (dir (some k) { flags := flags, value := .EncryptedGeneric iv tag d }))

/-- Unproved assumption about keystore2 code: `LegacyBlobLoader::decrypt_if_required` (record
`ks2-ext-legacy-blob-legacyblobloader-decrypt-if-required`), the contract
`DecryptIfRequiredAssumption` at the opaque function, with the decryption `superKeyDecrypt` of the
`dyn AesGcm` super key, stated for keystore2's `SuperKey` (`SuperKeyArc`).
Intent: legacy_blob.rs:625-632, the test `test_with_encrypted_characteristics`
(legacy_blob/tests.rs:314-400) and legacy_importer.rs:606-624.
The other calls of keystore2 (in `load_by_uid_alias`, which the translation keeps opaque) are not
covered.
Domain: every blob; decryption with keystore2's `SuperKey` (`SuperKeyArc`), errors whose cause
chain can be walked; call sites: legacy_blob.rs:706. -/
def DecryptIfRequiredContract (root : anyhow.Error → ErrRoot)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop) : Prop :=
  DecryptIfRequiredAssumption SuperKeyArc superKeyDecrypt root detail walks
    legacy_blob.LegacyBlobLoader.decrypt_if_required

/-! ## Key parameter lists

`read_key_parameters` reads one list from the start of a slice (doc comment
legacy_blob.rs:517-546): a native-endian `u32` size of the indirect section and that section, a
native-endian `u32` count and `u32` size of the elements and the elements; it leaves the slice
after the list. Android runs on little-endian processors, so a native-endian `u32` is
little-endian. -/

/-- The little-endian `u32` at the start of `bs`. -/
def le32 (bs : List Std.U8) : Nat :=
  blobByte bs 0 + 256 * blobByte bs 1 + 65536 * blobByte bs 2 + 16777216 * blobByte bs 3

/-- The sections of a key parameter list: the indirect section, the number of elements, the
section of the elements, and the bytes after the list. -/
structure ParamSections where
  /-- the indirect section (the data of blob and bignum parameters) -/
  indirect : List Std.U8
  /-- the number of elements -/
  count : Nat
  /-- the section of the elements -/
  elements : List Std.U8
  /-- the bytes after the list -/
  rest : List Std.U8

/-- The framing of a key parameter list at the start of some bytes. -/
inductive ParamFraming where
  /-- the list is complete -/
  | ok (f : ParamSections)
  /-- a size field is cut off: `read_exact` fails with an `io::Error` (`UnexpectedEof`) -/
  | short
  /-- a section is longer than the bytes left: `Rc VALUE_CORRUPTED` -/
  | corrupted (consumed : Nat)

/-- The framing of the key parameter list at the start of `bs`, as `read_key_parameters` reads it
(legacy_blob.rs:548-567). -/
def frameParams (bs : List Std.U8) : ParamFraming :=
  if bs.length < 4 then .short else
  if (bs.drop 4).length < le32 bs then .corrupted 4 else
  if (bs.drop (4 + le32 bs)).length < 8 then .short else
  if (bs.drop (12 + le32 bs)).length < le32 (bs.drop (8 + le32 bs)) then
    .corrupted (12 + le32 bs) else
  .ok { indirect := (bs.drop 4).take (le32 bs), count := le32 (bs.drop (4 + le32 bs)),
        elements := (bs.drop (12 + le32 bs)).take (le32 (bs.drop (8 + le32 bs))),
        rest := (bs.drop (12 + le32 bs)).drop (le32 (bs.drop (8 + le32 bs))) }

/-! ### The elements of a key parameter list

`read_key_parameters` reads `count` elements from the section of the elements
(legacy_blob.rs:569-620). Each element starts with a native-endian `i32` tag, whose type `tag_type`
takes with the mask `0xFF000000` (legacy_blob.rs:513-515): the last of the four little-endian bytes
of the tag decides how the payload is read. The values of the tag types are those of TagType.aidl
(fvs-harness/aidl-src/android.hardware.security.keymint-V5/android/hardware/security/keymint/
TagType.aidl:37-49). -/

/-- The little-endian `u64` at the start of `bs`. -/
def le64 (bs : List Std.U8) : Nat := le32 bs + 4294967296 * le32 (bs.drop 4)

/-- The `i32` whose bits are the little-endian `u32` at the start of `bs` (`i32::from_ne_bytes`). -/
def leI32 (bs : List Std.U8) : Std.I32 := ⟨BitVec.ofNat 32 (le32 bs)⟩

/-- The `i64` whose bits are the little-endian `u64` at the start of `bs` (`i64::from_ne_bytes`). -/
def leI64 (bs : List Std.U8) : Std.I64 := ⟨BitVec.ofNat 64 (le64 bs)⟩

/-- The primitive that `read_key_parameters` passes to `new_from_tag_primitive_pair`
(`key_parameter::Primitive`, key_parameter.rs:193-204): an `i32`, an `i64`, or bytes. -/
inductive ParamPrim where
  /-- `Primitive::I32` -/
  | i32 (x : Std.I32)
  /-- `Primitive::I64` -/
  | i64 (x : Std.I64)
  /-- `Primitive::Vec`, by its bytes -/
  | bytes (b : List Std.U8)

/-- The variants of `KeyParameterValue` whose payload is an AIDL enum, which wraps an `i32`
(`implement_associate_primitive_for_aidl_enum!`, key_parameter.rs:145-187). -/
def IsAidlEnumCtor (c : Std.I32 → key_parameter.KeyParameterValue) : Prop :=
  c = key_parameter.KeyParameterValue.KeyPurpose ∨ c = key_parameter.KeyParameterValue.Algorithm ∨
  c = key_parameter.KeyParameterValue.BlockMode ∨ c = key_parameter.KeyParameterValue.Digest ∨
  c = key_parameter.KeyParameterValue.RsaOaepMgfDigest ∨
  c = key_parameter.KeyParameterValue.PaddingMode ∨ c = key_parameter.KeyParameterValue.EcCurve ∨
  c = key_parameter.KeyParameterValue.MlDsaVariant ∨
  c = key_parameter.KeyParameterValue.HardwareAuthenticatorType ∨
  c = key_parameter.KeyParameterValue.KeyOrigin

/-- `KeyParameterValue::new_from_tag_primitive_pair(t, p)` returns `Ok v` (key_parameter.rs:284-321,
the macro over the variants of the enum, 822-1050): `v` is the variant whose tag is `t`
(`KeyParameter.tagNum`), and it holds the payload of `p` (`I32` for an integer or an AIDL enum,
`I64` for a long or a date, `Vec` for bytes, by `try_into`); a variant without payload takes any
primitive. -/
def FromTagPrimitive (t : Std.I32) (p : ParamPrim) (v : key_parameter.KeyParameterValue) :
    Prop :=
  KeyParameter.tagNum v = t ∧
    (KeyParameter.IsUnitValue v ∨
      (∃ c x, (KeyParameter.IsI32Ctor c ∨ IsAidlEnumCtor c) ∧ v = c x ∧ p = .i32 x) ∨
      (∃ c x, KeyParameter.IsI64Ctor c ∧ v = c x ∧ p = .i64 x) ∨
      (∃ c x, KeyParameter.IsVecCtor c ∧ v = c x ∧ p = .bytes x.val))

open Classical in
/-- The value that `new_from_tag_primitive_pair` builds from the tag `t` and the primitive `p`, or
`none` when it returns an error (`UnknownTag` for a tag of no variant, `TypeMismatch` for a
primitive of another kind). The tags of the variants are pairwise different, so at most one value
fits. -/
noncomputable def elemValue (t : Std.I32) (p : ParamPrim) :
    Option key_parameter.KeyParameterValue :=
  if h : ∃ v, FromTagPrimitive t p v then some (Classical.choose h) else none

/-- What reading one element gives: an error (`corrupted` for the root cause `Rc VALUE_CORRUPTED`,
otherwise of class `other`), the value it adds (`none` when it adds none) and the number of payload
bytes after the tag, or an end of a byte range that does not fit in `usize`. -/
inductive ElemStep where
  /-- an error that ends the list -/
  | err (corrupted : Bool)
  /-- the element adds `o`; its payload has `w` bytes -/
  | val (o : Option key_parameter.KeyParameterValue) (w : Nat)
  /-- the sum `indirect_offset + blob_size` of a byte range is larger than `usize::MAX`, which
  only a 32-bit target allows: the addition panics with overflow checks and wraps without them -/
  | overflow

/-- One element at the start of `el`, with the indirect section `ind` (legacy_blob.rs:570-616).
After the tag `t` (4 bytes), by the last byte of the tag:
* `0x10` to `0x40` (`ENUM`, `ENUM_REP`, `UINT`, `UINT_REP`): an `i32`;
* `0x50`, `0x60`, `0xA0` (`ULONG`, `DATE`, `ULONG_REP`): an `i64`;
* `0x70` (`BOOL`): one byte; zero gives no value (`"Invalid."`), any other byte the primitive 1;
* `0x80`, `0x90` (`BIGNUM`, `BYTES`): a `u32` size and a `u32` offset of the bytes in `ind`; a
  range that does not fit in `ind` is an error ("While reading blob value."), and a range whose end
  is larger than `usize::MAX` is `overflow`;
* `0x00` (`INVALID`): no payload and no value;
* any other byte: the error `Rc VALUE_CORRUPTED` ("Encountered bogus tag type.").
A field that is cut off is an error (`read_exact` fails with `UnexpectedEof`). The value is
`elemValue` of the tag and the primitive. -/
noncomputable def elemStep (ind el : List Std.U8) : ElemStep :=
  let t := leI32 el
  let rest := el.drop 4
  let k := blobByte el 3
  if el.length < 4 then .err false
  else if k = 0 then .val none 0
  else if k = 16 ∨ k = 32 ∨ k = 48 ∨ k = 64 then
    if rest.length < 4 then .err false else .val (elemValue t (.i32 (leI32 rest))) 4
  else if k = 80 ∨ k = 96 ∨ k = 160 then
    if rest.length < 8 then .err false else .val (elemValue t (.i64 (leI64 rest))) 8
  else if k = 112 then
    if rest.length < 1 then .err false
    else .val (if blobByte rest 0 = 0 then none else elemValue t (.i32 1#i32)) 1
  else if k = 128 ∨ k = 144 then
    if rest.length < 8 then .err false
    else if Std.Usize.max < le32 (rest.drop 4) + le32 rest then .overflow
    else if ind.length < le32 (rest.drop 4) + le32 rest then .err false
    else .val (elemValue t (.bytes ((ind.drop (le32 (rest.drop 4))).take (le32 rest)))) 8
  else .err true

/-- What reading the elements of a key parameter list gives: the values, an error of class
`other`, an error with the root cause `Rc VALUE_CORRUPTED`, or a byte range whose end does not fit
in `usize`. -/
inductive ElemsOutcome where
  /-- the values, in the order of the elements -/
  | ok (vals : List key_parameter.KeyParameterValue)
  /-- an error of class `other` -/
  | other
  /-- an error with the root cause `Rc VALUE_CORRUPTED` -/
  | corrupted
  /-- an element whose byte range ends past `usize::MAX` (`ElemStep.overflow`) -/
  | overflow

/-- The `n` elements at the start of `el`, with the indirect section `ind`, as the loop
`for _ in 0..element_count` of `read_key_parameters` reads them (legacy_blob.rs:569-620): each
element in turn (`elemStep`); the first error ends the loop and is the outcome; otherwise the
values of the elements that add one, in order (an element whose value is not built is skipped,
legacy_blob.rs:617-619). Bytes after the `n` elements are ignored. -/
noncomputable def decodeElems (ind : List Std.U8) : Nat → List Std.U8 → ElemsOutcome
  | 0, _ => .ok []
  | n + 1, el =>
    match elemStep ind el with
    | .err true => .corrupted
    | .err false => .other
    | .overflow => .overflow
    | .val o w =>
      match decodeElems ind n (el.drop (4 + w)) with
      | .ok vs => .ok (o.toList ++ vs)
      | e => e

open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode in
/-- Unproved assumption about keystore2 code: `LegacyBlobLoader::read_key_parameters`
(legacy_blob.rs:547-623, with `KeyParameterValue::new_from_tag_primitive_pair`,
key_parameter.rs:284-321, which the translation also keeps opaque), over the classifier `root`, the
observation `walks` and the function `rkp`. On a slice `s`:
* when the list is complete (`frameParams` gives `ok f`) and no element has a byte range whose end
  is larger than `usize::MAX`, the call does not panic: it returns the slice of the bytes after
  the list, and the outcome `decodeElems` of the elements: the values, in order, as a vector; an
  error of class `other` (a field cut off, or a range outside the indirect section); or an error
  with the root cause `Rc VALUE_CORRUPTED` (a bogus tag type). Nothing is stated when a range ends
  past `usize::MAX` (`overflow`, only on a 32-bit target: `indirect_offset + blob_size` at
  legacy_blob.rs:605 panics with overflow checks);
* when a size field is cut off, the result is an error of class `other` (an `io::Error` of kind
  `UnexpectedEof`, from `read_exact`, with contexts);
* when a section is longer than the bytes left, the result is an error with the root cause
  `Rc VALUE_CORRUPTED`. The cursor remains at the first byte of that section. A short
  fixed-width read consumes every remaining byte (Rust alloc/src/io/impls.rs:304-311).
Each error is a chain of `context` errors over an error without a source, so its cause chain can be
walked (`walks`). Two calls on the same bytes return different `anyhow::Error` values (for
example with different backtraces), so the error itself is not stated.
Intent: the doc comment legacy_blob.rs:517-546 (the layout of the list and of the elements), the
comments "update the stream position" (555, 566), the code of the loop (569-620), the expansion of
`new_from_tag_primitive_pair` documented at key_parameter.rs:284-305, and the tests
`test_legacy_blobs` and `test_with_encrypted_characteristics` (legacy_blob/tests.rs:177-297,
314-400), which read the vectors `KEY_PARAMETERS` and `KEY_PARAMETERS_CACHE` of the test vectors
file.
Domain: little-endian targets, every slice, lists whose byte ranges end at most at `usize::MAX`
(`decodeElems` is not `overflow`); call sites: legacy_blob.rs:722, 730 (through
`ReadKeyParametersContract`). -/
def ReadKeyParametersAssumption {Err : Type} (root : Err → ErrRoot) (walks : Err → Prop)
    (rkp : Slice Std.U8 →
      Result (core.result.Result (alloc.vec.Vec key_parameter.KeyParameterValue) Err ×
        Slice Std.U8)) : Prop :=
  (∀ s f, frameParams s.val = .ok f → decodeElems f.indirect f.count f.elements ≠ .overflow →
    ∃ r rest, rkp s = ok (r, rest) ∧ rest.val = f.rest ∧
    (∀ vals, decodeElems f.indirect f.count f.elements = .ok vals →
      ∃ v, r = .Ok v ∧ v.val = vals) ∧
    (decodeElems f.indirect f.count f.elements = .other →
      ∃ e, r = .Err e ∧ root e = ErrRoot.other ∧ walks e) ∧
    (decodeElems f.indirect f.count f.elements = .corrupted → ∀ rc, VALUE_CORRUPTED = ok rc →
      ∃ e, r = .Err e ∧ root e = ErrRoot.ks (error.Error.Rc rc) ∧ walks e)) ∧
  (∀ s, frameParams s.val = .short →
    ∃ e rest, rkp s = ok (.Err e, rest) ∧ rest.val = [] ∧ root e = ErrRoot.other ∧ walks e) ∧
  (∀ s consumed, frameParams s.val = .corrupted consumed → ∀ rc, VALUE_CORRUPTED = ok rc →
    ∃ e rest, rkp s = ok (.Err e, rest) ∧ rest.val = s.val.drop consumed ∧
      root e = ErrRoot.ks (error.Error.Rc rc) ∧ walks e)

/-- Unproved assumption about keystore2 code: `LegacyBlobLoader::read_key_parameters` (record
`ks2-ext-legacy-blob-legacyblobloader-read-key-parameters`), the contract
`ReadKeyParametersAssumption` at the opaque function.
Intent: legacy_blob.rs:517-546, 555, 566, 569-620; key_parameter.rs:284-305; the tests
`test_legacy_blobs`, `test_with_encrypted_characteristics` (legacy_blob/tests.rs:177-297, 314-400).
Domain: little-endian targets, every slice, lists whose byte ranges end at most at `usize::MAX`;
call sites: legacy_blob.rs:722, 730. -/
def ReadKeyParametersContract (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop) :
    Prop :=
  ReadKeyParametersAssumption root walks legacy_blob.LegacyBlobLoader.read_key_parameters

open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode in
/-- The bytes `d` hold a key parameter list whose reading fails with the class `c`: a size field is
cut off or the elements give an error of class `other` (`other`), or a section is too long or an
element has a bogus tag type (`Rc VALUE_CORRUPTED`). -/
def ParamsFail (d : List Std.U8) (c : ErrRoot) : Prop :=
  ((frameParams d = .short ∨
      ∃ f, frameParams d = .ok f ∧ decodeElems f.indirect f.count f.elements = .other) ∧
    c = ErrRoot.other) ∨
  (((∃ consumed, frameParams d = .corrupted consumed) ∨
      ∃ f, frameParams d = .ok f ∧ decodeElems f.indirect f.count f.elements = .corrupted) ∧
    ∃ rc, VALUE_CORRUPTED = ok rc ∧ c = ErrRoot.ks (error.Error.Rc rc))

/-! ## Crypto calls of `load_super_key` -/

/-- The bytes `b` of a password, as `Password::get_key` gives them (crypto/lib.rs:196-201): the
borrowed slice, or the slice view of the owned `ZVec`. -/
def PasswordBytes (pw : keystore2_crypto.Password) (b : List Std.U8) : Prop :=
  (∃ s, pw = .Ref s ∧ s.val = b) ∨ (∃ z s, pw = .Owned z ∧ zvecSlice z = ok s ∧ s.val = b)

/-- Assumption about an external function, over the key derivation `derive`, the view `slice` of a
`ZVec`, the observation `pwBytes` of the bytes of a password and the function `kdf` (the bytes of
the password, the salt and the length give the derived bytes): when the call returns `Ok z`, the
slice view of `z` has exactly the requested number of bytes, and they are `kdf` of the bytes of the
password, the salt and the length. The function checks the salt first and the key length second,
returning `InvalidSaltLength` or `InvalidKeyLength` at the first failed check. For a salt of 16
bytes and a length of 16 or 32, an error is a `ZVec` error (the `mlock` of the new key fails).
Nothing is said when the call panics.
`kdf` stands for PBKDF2 with HMAC-SHA1 for a 16-byte key and HMAC-SHA256 otherwise, and 8192
iterations; the model does not compute it.
Domain: every password, salt and size; call sites: legacy_blob.rs:1323 (through
`DeriveKeyPbkdf2Spec`). -/
def DeriveKeyPbkdf2Assumption {P Z : Type} (slice : Z → Result (Slice Std.U8))
    (pwBytes : P → List Std.U8 → Prop) (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8)
    (derive : P → Slice Std.U8 → Std.Usize →
      Result (core.result.Result Z keystore2_crypto.error.Error)) : Prop :=
  (∀ pw salt n z, derive pw salt n = ok (.Ok z) → ∃ s, slice z = ok s ∧ s.val.length = n.val ∧
    ∀ b, pwBytes pw b → s.val = kdf b salt.val n.val) ∧
  (∀ pw salt n e, salt.length = 16 → (n.val = 16 ∨ n.val = 32) →
    derive pw salt n = ok (.Err e) → ∃ ze, e = .ZVec ze) ∧
  (∀ pw salt n, salt.length ≠ 16 → derive pw salt n = ok (.Err .InvalidSaltLength)) ∧
  (∀ pw salt n, salt.length = 16 → n.val ≠ 16 → n.val ≠ 32 →
    derive pw salt n = ok (.Err .InvalidKeyLength))

/-- Assumption about an external function: `Password::derive_key_pbkdf2` (record
`ks2-ext-keystore2-crypto-password-derive-key-pbkdf2`), with the function `kdf`. It is
`DeriveKeyPbkdf2Assumption` at the extracted symbol, with the slice view of a `ZVec` and the bytes
of a password (`PasswordBytes`). Source: keystore2/src/crypto/lib.rs:203-234 (a salt of another
length than 16 or a size other than 16 or 32 gives an error; the key is `ZVec::new(out_len)?`,
filled by `PBKDF2` over `get_key()` and the salt), crypto/crypto.cpp:195-204 (`PBKDF2`:
`PKCS5_PBKDF2_HMAC` with 8192 iterations, SHA-1 for a 16-byte key and SHA-256 otherwise), and
zvec.rs:46-54, 92-97 (`new(size)` has the length `size`, `deref` is `elems[0..len]`).
Domain: every password, salt and size; call sites: legacy_blob.rs:1323. -/
def DeriveKeyPbkdf2Spec (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8) : Prop :=
  DeriveKeyPbkdf2Assumption zvecSlice PasswordBytes kdf keystore2_crypto.Password.derive_key_pbkdf2

/-- Assumption about an external function, over the decryption `dec`, the view `slice` of a `ZVec`
and the function `gcmOpen` (authenticated AES-GCM decryption: the key, the 12-byte IV, the
ciphertext and the tag give the plaintext, or `none` when the tag does not authenticate them). For
an IV of 12 or 16 bytes, a tag of 16 bytes and a key of 16 or 32 bytes: when the call returns
`Ok p`, the slice view of `p` is `gcmOpen` of the key, the first 12 bytes of the IV, the ciphertext
and the tag; when it returns an error for a ciphertext of fewer than 2^31 bytes, the error is
`DecryptionFailed` and the tag does not authenticate (`gcmOpen` gives `none`), or a `ZVec` error
(the `mlock` of the plaintext buffer fails). Nothing is said when the call panics. `gcmOpen` stands
for AES-128-GCM or AES-256-GCM decryption with a 16-byte tag and no additional data; the model does
not compute it. The error is stated for a ciphertext of fewer than 2^31 bytes, which the helper
decrypts in one `EVP_DecryptUpdate` call (crypto/crypto.cpp:136-153).
Domain: IVs of 12 or 16 bytes, tags of 16 bytes, keys of 16 or 32 bytes; for an error, ciphertexts
of fewer than 2^31 bytes; call sites: legacy_blob.rs:1325 (through `AesGcmOpenSpec`). -/
def AesGcmOpenAssumption {Z : Type} (slice : Z → Result (Slice Std.U8))
    (gcmOpen : List Std.U8 → List Std.U8 → List Std.U8 → List Std.U8 → Option (List Std.U8))
    (dec : Slice Std.U8 → Slice Std.U8 → Slice Std.U8 → Slice Std.U8 →
      Result (core.result.Result Z keystore2_crypto.error.Error)) : Prop :=
  ∀ data iv tag key, (iv.length = 12 ∨ iv.length = 16) → tag.length = 16 →
    (key.length = 16 ∨ key.length = 32) →
    (∀ p, dec data iv tag key = ok (.Ok p) →
      ∃ s, slice p = ok s ∧ gcmOpen key.val (iv.val.take 12) data.val tag.val = some s.val) ∧
    (∀ e, dec data iv tag key = ok (.Err e) → data.length < 2 ^ 31 →
      (e = .DecryptionFailed ∧ gcmOpen key.val (iv.val.take 12) data.val tag.val = none) ∨
        ∃ ze, e = .ZVec ze)

/-- Assumption about an external function: `keystore2_crypto::aes_gcm_decrypt` (record
`ks2-ext-keystore2-crypto-aes-gcm-decrypt`), with the function `gcmOpen`. It is
`AesGcmOpenAssumption` at the extracted symbol, with the slice view of a `ZVec`. It adds the bytes
of the plaintext and the kinds of error to the length of the plaintext that
`EcCrypto.AesGcmDecryptSpec` gives. Source: keystore2/src/crypto/lib.rs:98-141 (an IV of 16 bytes is
cut to its first 12, `LEGACY_IV_LENGTH`; the lengths are checked; the plaintext buffer is
`ZVec::new(data.len())?`; `AES_gcm_decrypt` returning false gives `DecryptionFailed`), and
crypto/crypto.cpp:124-158 (`AES_gcm_decrypt`: BoringSSL's AES-GCM with the 12-byte IV and the
16-byte tag, false when the tag does not authenticate; the error is stated for a ciphertext of
fewer than 2^31 bytes, which it decrypts in one `EVP_DecryptUpdate` call, 136-153).
Domain: IVs of 12 or 16 bytes, tags of 16 bytes, keys of 16 or 32 bytes; for an error, ciphertexts
of fewer than 2^31 bytes; call sites: legacy_blob.rs:1325. -/
def AesGcmOpenSpec
    (gcmOpen : List Std.U8 → List Std.U8 → List Std.U8 → List Std.U8 → Option (List Std.U8)) :
    Prop :=
  AesGcmOpenAssumption zvecSlice gcmOpen keystore2_crypto.aes_gcm_decrypt

/-- Assumption about an external function, over the conversion `tryFrom` of a `Vec<u8>` into a
`ZVec` and the view `slice` of a `ZVec`: when the call returns `Ok z`, the slice view of `z` holds
exactly the bytes of the vector. Nothing is said when it returns an error (`mlock` fails).
Domain: every `Vec<u8>`; call sites: all translated uses (not restricted). -/
def ZVecTryFromVecAssumption {Z E : Type} (slice : Z → Result (Slice Std.U8))
    (tryFrom : alloc.vec.Vec Std.U8 → Result (core.result.Result Z E)) : Prop :=
  ∀ v z, tryFrom v = ok (.Ok z) → ∃ s, slice z = ok s ∧ s.val = v.val

/-- Assumption about an external function: `TryFrom<Vec<u8>> for ZVec` (record
`ks2-ext-keystore2-crypto-zvec-zvec-insts-coreconverttryfromvecu8error-try-from`). It is
`ZVecTryFromVecAssumption` at the extracted symbol, with the slice view of a `ZVec`. Source:
keystore2/src/crypto/zvec.rs:131-142 (`len` is the length of the vector; the buffer is the vector
padded to its capacity) and 92-97 (`deref` is `elems[0..len]`). The translated call is the
`try_into` of `load_super_key`.
Domain: every `Vec<u8>`; call sites: all translated uses (not restricted). -/
def ZVecTryFromVecSpec : Prop :=
  ZVecTryFromVecAssumption zvecSlice
    keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error.try_from

/-! ## Constants of the AIDL interfaces

The translation declares the constants of the AIDL enums as `Result` values. The generated stand-in
code defines each one as a fixed number; the assumptions below give it. -/

open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode in
/-- Assumption about an external constant: `ResponseCode::VALUE_CORRUPTED` of the
`android.system.keystore2` AIDL enum is 8. It is `ExternalsMore.AidlConstAssumption` at the
extracted constant. Source:
fvs-harness/aidl-src/android.system.keystore2-V6/android/system/keystore2/ResponseCode.aidl:43 and
the stand-in fvs-harness/aidl/android_system_keystore2/src/lib.rs:307.
Domain: the one constant; call sites: all translated uses (not restricted). -/
def ValueCorruptedSpec : Prop :=
  ExternalsMore.AidlConstAssumption VALUE_CORRUPTED 8#i32

open android_hardware_security_keymint.aidl.android.hardware.security.keymint.SecurityLevel in
/-- Assumption about an external constant: `SecurityLevel::KEYSTORE` of the KeyMint AIDL enum is
100. It is `ExternalsMore.AidlConstAssumption` at the extracted constant. Source:
`SecurityLevel.aidl:41` under `fvs-harness/aidl-src/android.hardware.security.keymint-V5/`
and the stand-in fvs-harness/aidl/android_hardware_security_keymint/src/lib.rs:486.
Domain: the one constant; call sites: all translated uses (not restricted). -/
def KeystoreSecurityLevelSpec : Prop :=
  ExternalsMore.AidlConstAssumption SecurityLevel.KEYSTORE 100#i32

/-- The filesystem observation at the final native rename of `src` to `dest` that returned
error `e`. The observation records whether the source entry existed at name resolution. The caller
binds its value for the same attempt as its `renameCall` observation (I3). -/
noncomputable opaque sourcePresentAtRename : std.path.PathBuf → std.path.PathBuf → IoError → Bool :=
  Classical.choice inferInstance

/-- `result` is an error whose root cause, seen through `root`, is `c`. -/
def ErrWithRoot {T : Type} (root : anyhow.Error → ErrRoot)
    (result : core.result.Result T anyhow.Error) (c : ErrRoot) : Prop :=
  ∃ e', result = .Err e' ∧ root e' = c

/-- The blob read fails: the file cannot be read, is short, or its plain payload is no `ZVec`. -/
def LegacyBlobReadFailed (zconv : ZVecConv) (fr : FileRead) : Prop :=
  fr = .failed ∨ ∃ bs, fr = .bytes bs ∧
    (BlobBadLen bs ∨ BlobKmPlain bs ∧ ∃ x, zconv (blobPayload bs) = .Err x)

/-- The entry path of `al` for `uid` can be built, and `user` is the owner of `uid`. -/
def LegacyEntryPathContract (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (self : legacy_blob.LegacyBlobLoader)
    (uid : utils.AppUid) (al : Str) (user : utils.AndroidUserId) : Prop :=
  PathSpecs pview view ∧ EncodeAliasContract ∧ utils.AppUid.owning_user uid = ok user ∧
    2 * (entryFileBytes (view self.path) user uid al.val).length ≤ Std.Isize.max

/-- The key parameter list at the start of `b` is corrupted (`Rc VALUE_CORRUPTED`). -/
def ParamsCorrupted (b : List Std.U8) : Prop :=
  (∃ n, frameParams b = .corrupted n) ∨
    ∃ f, frameParams b = .ok f ∧ decodeElems f.indirect f.count f.elements = .corrupted

/-- The adapters that build the parameters of the software list `sw` return; `n` of them fit. -/
def KeyParamsBuildContract (viewHw : HwMap → List key_parameter.KeyParameter)
    (viewSw : SwMap → List key_parameter.KeyParameter) (viewOpt : HwOpt → List HwMap)
    (viewFlat : HwFlat → List key_parameter.KeyParameter)
    (viewChain : ParamChain → List key_parameter.KeyParameter) (sz : Std.Usize)
    (sw : List key_parameter.KeyParameterValue) (n : Nat) : Prop :=
  MapSwSpec viewSw ∧ OptionIntoIterSpec viewOpt ∧ FlattenSpec viewOpt viewHw viewFlat ∧
  ChainSpec viewFlat viewSw viewChain ∧ ChainNextSpec viewChain ∧
  (sw ≠ [] → KeystoreSecurityLevelSpec) ∧
  (sw = [] → ∀ it : KpvIntoIter, it.val = [] →
    ∃ m, keystore2.core.iter.traits.iterator.Iterator.map.default kpvIterInst swFnMut it () =
      ok m ∧ viewSw m = []) ∧
  core.mem.size_of key_parameter.KeyParameter = ok sz ∧
  0 < sz.val ∧ max 4 (2 * n) * sz.val ≤ Std.Isize.max

open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode in
/-- `read_key_parameters` on `b` and the build of a `File` from its one list return. -/
def CharacteristicsDecodeContract (root : anyhow.Error → ErrRoot) (walks : anyhow.Error → Prop)
    (viewHw : HwMap → List key_parameter.KeyParameter)
    (viewSw : SwMap → List key_parameter.KeyParameter) (viewOpt : HwOpt → List HwMap)
    (viewFlat : HwFlat → List key_parameter.KeyParameter)
    (viewChain : ParamChain → List key_parameter.KeyParameter) (sz : Std.Usize)
    (b : List Std.U8) : Prop :=
  ReadKeyParametersContract root walks ∧
  ExternalsMore.AnyWalkedCtxSpec walks root (alloc.vec.Vec key_parameter.KeyParameterValue) ∧
  (ParamsCorrupted b → ∃ rc, VALUE_CORRUPTED = ok rc) ∧
  ∀ f, frameParams b = .ok f →
    decodeElems f.indirect f.count f.elements ≠ .overflow ∧
    ∀ vals, decodeElems f.indirect f.count f.elements = .ok vals →
      KeyParamsBuildContract viewHw viewSw viewOpt viewFlat viewChain sz vals vals.length

open android_system_keystore2.aidl.android.system.keystore2.ResponseCode.ResponseCode in
/-- The two `read_key_parameters` calls on `b` and the build of a `Cache` return. -/
def CharacteristicsCacheDecodeContract (root : anyhow.Error → ErrRoot)
    (walks : anyhow.Error → Prop) (viewHw : HwMap → List key_parameter.KeyParameter)
    (viewSw : SwMap → List key_parameter.KeyParameter) (viewOpt : HwOpt → List HwMap)
    (viewFlat : HwFlat → List key_parameter.KeyParameter)
    (viewChain : ParamChain → List key_parameter.KeyParameter) (sz : Std.Usize)
    (b : List Std.U8) : Prop :=
  ReadKeyParametersContract root walks ∧
  ExternalsMore.AnyWalkedCtxSpec walks root (alloc.vec.Vec key_parameter.KeyParameterValue) ∧
  (ParamsCorrupted b → ∃ rc, VALUE_CORRUPTED = ok rc) ∧
  ∀ f1, frameParams b = .ok f1 →
    decodeElems f1.indirect f1.count f1.elements ≠ .overflow ∧
    ∀ hwl, decodeElems f1.indirect f1.count f1.elements = .ok hwl →
      MapHwSpec viewHw ∧
      (ParamsCorrupted f1.rest → ∃ rc, VALUE_CORRUPTED = ok rc) ∧
      ∀ f2, frameParams f1.rest = .ok f2 →
        decodeElems f2.indirect f2.count f2.elements ≠ .overflow ∧
        ∀ swl, decodeElems f2.indirect f2.count f2.elements = .ok swl →
          KeyParamsBuildContract viewHw viewSw viewOpt viewFlat viewChain sz swl
            (hwl.length + swl.length)

/-- `decrypt_if_required` refuses `v`: encrypted with no super key, or password-encrypted. -/
def LegacyValueLocked
    (super_key : Option (alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))))
    (v : legacy_blob.BlobValue) : Prop :=
  super_key = none ∧ (blobValueIndex v = 2 ∨ blobValueIndex v = 5 ∨ blobValueIndex v = 6) ∨
    blobValueIndex v = 4

/-- `v` is encrypted with the super key, with the IV `iv`, the tag `tag` and the data `d`. -/
def EncryptedBlobValue (v : legacy_blob.BlobValue) (iv tag d : alloc.vec.Vec Std.U8) : Prop :=
  v = .EncryptedCharacteristics iv tag d ∨ v = .Encrypted iv tag d ∨ v = .EncryptedGeneric iv tag d

/-- `result` is the `File` of the key parameters read from `b`, or the error of that read. -/
def CharacteristicsFileDecoded (root : anyhow.Error → ErrRoot) (b : List Std.U8)
    (result : core.result.Result legacy_blob.LegacyKeyCharacteristics anyhow.Error) : Prop :=
  (∀ f, frameParams b = .ok f → ∀ vals,
    decodeElems f.indirect f.count f.elements = .ok vals →
    ∃ params, result = .Ok (.File params) ∧
      params.val = vals.map fun x => mkKeyParameter x 100#i32) ∧
  ∀ c, ParamsFail b c → ErrWithRoot root result c

/-- `result` is the `Cache` of the two key parameter lists read from `b`, or the read error. -/
def CharacteristicsCacheDecoded (root : anyhow.Error → ErrRoot) (hw_sec_level : SecLevel)
    (b : List Std.U8)
    (result : core.result.Result legacy_blob.LegacyKeyCharacteristics anyhow.Error) : Prop :=
  (∀ f1, frameParams b = .ok f1 → ∀ hwl,
    decodeElems f1.indirect f1.count f1.elements = .ok hwl →
    (∀ f2, frameParams f1.rest = .ok f2 → ∀ swl,
      decodeElems f2.indirect f2.count f2.elements = .ok swl →
      ∃ params, result = .Ok (.Cache params) ∧
        params.val = (hwl.map fun x => mkKeyParameter x hw_sec_level) ++
          (swl.map fun x => mkKeyParameter x 100#i32)) ∧
    ∀ c, ParamsFail f1.rest c → ErrWithRoot root result c) ∧
  ∀ c, ParamsFail b c → ErrWithRoot root result c

/-- With the super key `k`: the decryption error, or the plaintext read as characteristics. -/
def EncryptedCharacteristicsOutcome (root : anyhow.Error → ErrRoot)
    (k : alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))) (v : legacy_blob.BlobValue)
    (iv tag d : alloc.vec.Vec Std.U8)
    (result : core.result.Result legacy_blob.LegacyKeyCharacteristics anyhow.Error) : Prop :=
  (∀ x, superKeyDecrypt k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv)
      (alloc.vec.Vec.deref tag) = ok (.Err x) →
    ErrWithRoot root result (root x)) ∧
  ∀ z, superKeyDecrypt k (alloc.vec.Vec.deref d) (alloc.vec.Vec.deref iv)
      (alloc.vec.Vec.deref tag) = ok (.Ok z) →
    (∀ s, zvecSlice z = ok s → v = .EncryptedCharacteristics iv tag d →
      CharacteristicsFileDecoded root s.val result) ∧
    (v ≠ .EncryptedCharacteristics iv tag d →
      ErrWithRoot root result (ErrRoot.ks (error.Error.Rc 8#i32)))

/-- For a file with the value `v`: the locked, `Generic`, characteristics and encrypted results. -/
def CharacteristicsBlobOutcome (root : anyhow.Error → ErrRoot)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (hw_sec_level : SecLevel)
    (super_key : Option (alloc.sync.Arc (Dyn (fun (_dyn : Type) => utils.AesGcm _dyn))))
    (v : legacy_blob.BlobValue)
    (result : core.result.Result legacy_blob.LegacyKeyCharacteristics anyhow.Error) : Prop :=
  (LegacyValueLocked super_key v →
    ∃ e', result = .Err e' ∧ root e' = ErrRoot.other ∧
      detail e' = .legacy legacy_blob.Error.LockedComponent) ∧
  (∀ d, v = .Generic d → ErrWithRoot root result (ErrRoot.ks (error.Error.Rc 8#i32))) ∧
  (∀ d, v = .Characteristics d → CharacteristicsFileDecoded root d.val result) ∧
  (∀ d, v = .CharacteristicsCache d → CharacteristicsCacheDecoded root hw_sec_level d.val result) ∧
  ∀ k, super_key = some k → ∀ iv tag d, EncryptedBlobValue v iv tag d →
    EncryptedCharacteristicsOutcome root k v iv tag d result

/-- The reader `read_generic_blob_decrypt_with`, its contexts and its `VALUE_CORRUPTED` return. -/
def LegacyEntryReadContract {F : Type} (inst : DecryptFn F) (pview : std.path.Path → List Std.U8)
    (file : List Std.U8 → Option FileRead) (root : anyhow.Error → ErrRoot)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (walks : anyhow.Error → Prop)
    (drops : F → Prop) (zconv : ZVecConv) (called : std.path.Path → F → Bool) (fr : FileRead) :
    Prop :=
  MessageSpecs ∧ ExternalsMore.AnyWalkedCtxSpec walks root (Option legacy_blob.Blob) ∧
  (∃ h64 : System.Platform.numBits = 64,
    ReadGenericBlobDecryptWithAssumption h64 inst pview file root detail walks drops zconv
      called (legacy_blob.LegacyBlobLoader.read_generic_blob_decrypt_with inst)) ∧
  ∀ bs, fr = .bytes bs → BlobCorrupted bs → ValueCorruptedSpec

/-- The reader returns a blob that the entry reader ignores and logs (legacy_blob.rs:823-829). -/
def LegacyEntryIgnored {F : Type} (inst : DecryptFn F) (decrypt : F) (zconv : ZVecConv)
    (fr : FileRead) (v : legacy_blob.BlobValue) (a : DecryptArgs) : Prop :=
  ∃ bs, fr = .bytes bs ∧
    ((BlobHeaderOk bs ∧ BlobValueOf bs v ∧ (blobValueIndex v = 1 ∨ blobValueIndex v = 2 ∨
        blobValueIndex v = 3 ∨ ((blobValueIndex v = 4 ∨ blobValueIndex v = 5) ∧
          CallbackArgs v a ∧ ∃ z, inst.call_once decrypt a = ok (.Ok z)))) ∨
      (BlobKmPlain bs ∧ ∃ z, zconv (blobPayload bs) = .Ok z))

/-- The reader returns `Ok`: no file, or a blob whose callback, if called, returns plaintext. -/
def LegacyEntryReadOk {F : Type} (inst : DecryptFn F) (decrypt : F) (zconv : ZVecConv)
    (fr : FileRead) (v : legacy_blob.BlobValue) (a : DecryptArgs) : Prop :=
  fr = .absent ∨ ∃ bs, fr = .bytes bs ∧
    ((BlobHeaderOk bs ∧ BlobValueOf bs v ∧
        (¬ CallbackArgs v a ∨ ∃ z, inst.call_once decrypt a = ok (.Ok z))) ∨
      (BlobKmPlain bs ∧ ∃ z, zconv (blobPayload bs) = .Ok z))

/-- The callback on `a` returns; its plaintext is read as the blob at `path`, its error walks. -/
def LegacyEntryDecryptContract {F : Type} (inst : DecryptFn F) (decrypt : F)
    (pview : std.path.Path → List Std.U8) (path : List Std.U8) (walks : anyhow.Error → Prop)
    (detail : anyhow.Error → ExternalsMore.ErrDetail) (v : legacy_blob.BlobValue)
    (a : DecryptArgs) (bs : List Std.U8) : Prop :=
  (∃ r, inst.call_once decrypt a = ok r ∧
    ∀ z, r = .Ok z → (blobValueIndex v = 6 → ∃ s, zvecSlice z = ok s) ∧
      (blobValueIndex v = 4 ∨ blobValueIndex v = 5 →
        ∀ p, pview p = path →
          legacy_blob.LegacyBlobLoader.read_generic_blob_decrypt_with inst p decrypt =
            ok (.Ok (some { flags := bs.getD 2 0#u8, value := .Decrypted z })))) ∧
  ∀ x, inst.call_once decrypt a = ok (.Err x) →
    walks x ∧ AnyDetailCtxSpec walks detail (Option legacy_blob.Blob)

/-- After the callback: `EncryptedGeneric` gives the plaintext, a super key file gives `None`. -/
def LegacyEntryDecryptOutcome {F : Type} (inst : DecryptFn F) (decrypt : F)
    (root : anyhow.Error → ErrRoot) (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (v : legacy_blob.BlobValue) (a : DecryptArgs)
    (result : core.result.Result (Option (alloc.vec.Vec Std.U8)) anyhow.Error) : Prop :=
  (∀ z, inst.call_once decrypt a = ok (.Ok z) →
    (∀ s, zvecSlice z = ok s → blobValueIndex v = 6 →
      ∃ w, result = .Ok (some w) ∧ w.val = s.val) ∧
    (blobValueIndex v = 4 ∨ blobValueIndex v = 5 → result = .Ok none)) ∧
  ∀ x, inst.call_once decrypt a = ok (.Err x) →
    ∃ e', result = .Err e' ∧ root e' = root x ∧ detail e' = detail x

/-- For the value `v`: `Generic` gives its bytes, ignored types `None`, else the callback. -/
def LegacyEntryBlobOutcome {F : Type} (inst : DecryptFn F) (decrypt : F)
    (root : anyhow.Error → ErrRoot) (detail : anyhow.Error → ExternalsMore.ErrDetail)
    (v : legacy_blob.BlobValue) (a : DecryptArgs)
    (result : core.result.Result (Option (alloc.vec.Vec Std.U8)) anyhow.Error) : Prop :=
  (∀ d, v = .Generic d → result = .Ok (some d)) ∧
  (blobValueIndex v = 1 ∨ blobValueIndex v = 2 ∨ blobValueIndex v = 3 → result = .Ok none) ∧
  (CallbackArgs v a → LegacyEntryDecryptOutcome inst decrypt root detail v a result)

/-- The blob `bs` is not a super key blob: another type, or a plain Keymaster payload. -/
def LegacySuperKeyWrongBlob (zconv : ZVecConv) (bs : List Std.U8) : Prop :=
  (∃ v, BlobValueOf bs v ∧ blobValueIndex v ≠ 4) ∨
    (BlobKmPlain bs ∧ ∃ z, zconv (blobPayload bs) = .Ok z)

/-- For a super key blob `bs`, the calls of the encrypted or of the plain path return. -/
def LegacySuperKeyLoadContract (root : anyhow.Error → ErrRoot)
    (kdf : List Std.U8 → List Std.U8 → Nat → List Std.U8) (pw : keystore2_crypto.Password)
    (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize) (bs : List Std.U8) : Prop :=
  (Nat.testBit (blobByte bs 2) 0 = true →
    CryptoCtxSpec root keystore2_crypto.zvec.ZVec ∧ DeriveKeyPbkdf2Spec kdf ∧
      ∃ r_der, keystore2_crypto.Password.derive_key_pbkdf2 pw
          (Aeneas.Std.alloc.vec.Vec.deref salt) n = ok r_der ∧
        ∀ key, r_der = .Ok key → ∀ ks, zvecSlice key = ok ks →
          ∃ r_dec, keystore2_crypto.aes_gcm_decrypt (Aeneas.Std.alloc.vec.Vec.deref data)
            (Aeneas.Std.alloc.vec.Vec.deref iv) (Aeneas.Std.alloc.vec.Vec.deref tag) ks =
            ok r_dec) ∧
  (Nat.testBit (blobByte bs 2) 0 = false →
    ZVecErrCtxSpec root keystore2_crypto.zvec.ZVec ∧
      ∃ r, keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error.try_from data = ok r ∧
        ∀ z, r = .Ok z → ZVecTryFromVecSpec)

/-- On the encrypted path, `result` matches either the `ZVec` error of derivation, the decrypted
plaintext `Ok (some plain)`, or the `crypto` root error of `aes_gcm_decrypt`. -/
def EncryptedLegacySuperKeyOutcome (root : anyhow.Error → ErrRoot)
    (pw : keystore2_crypto.Password) (iv tag data salt : alloc.vec.Vec Std.U8) (n : Std.Usize)
    (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) : Prop :=
  (∀ e, keystore2_crypto.Password.derive_key_pbkdf2 pw
      (Aeneas.Std.alloc.vec.Vec.deref salt) n = ok (.Err e) →
    ∃ e', result = .Err e' ∧ root e' = ErrRoot.crypto e ∧ ∃ ze, e = .ZVec ze) ∧
  (∀ key ks, keystore2_crypto.Password.derive_key_pbkdf2 pw
      (Aeneas.Std.alloc.vec.Vec.deref salt) n = ok (.Ok key) →
    zvecSlice key = ok ks →
    (∀ plain, keystore2_crypto.aes_gcm_decrypt (Aeneas.Std.alloc.vec.Vec.deref data)
        (Aeneas.Std.alloc.vec.Vec.deref iv) (Aeneas.Std.alloc.vec.Vec.deref tag) ks =
        ok (.Ok plain) →
      result = .Ok (some plain)) ∧
    (∀ e, keystore2_crypto.aes_gcm_decrypt (Aeneas.Std.alloc.vec.Vec.deref data)
        (Aeneas.Std.alloc.vec.Vec.deref iv) (Aeneas.Std.alloc.vec.Vec.deref tag) ks =
        ok (.Err e) →
      ∃ e', result = .Err e' ∧ root e' = ErrRoot.crypto e))

/-- On the plain path, `result` is the `ZVec` of the payload, or an error of class `other`. -/
def PlainLegacySuperKeyOutcome (root : anyhow.Error → ErrRoot) (data : alloc.vec.Vec Std.U8)
    (bs : List Std.U8)
    (result : core.result.Result (Option keystore2_crypto.zvec.ZVec) anyhow.Error) : Prop :=
  (∀ z, keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error.try_from data = ok (.Ok z) →
    result = .Ok (some z) ∧ ∃ s, zvecSlice z = ok s ∧ s.val = blobPayload bs) ∧
  (∀ e, keystore2_crypto.zvec.ZVec.Insts.CoreConvertTryFromVecU8Error.try_from data = ok (.Err e) →
    ErrWithRoot root result ErrRoot.other)

/-- `read_dir` on the path `<root>/user_<user>` returns `rd`. -/
def ReadsUserDirectory (pview : std.path.Path → List Std.U8)
    (view : std.path.PathBuf → List Std.U8) (self : legacy_blob.LegacyBlobLoader)
    (user : utils.AndroidUserId) (rd : core.result.Result std.fs.ReadDir IoError) : Prop :=
  ∀ q, pview q = userDirBytes (view self.path) user → readDirCall q = ok rd

/-- After `read_dir` gives `rd`, the error checks, or the walk over the entries, return. -/
def UserDirListingContract (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot)
    (osBytes : std.ffi.os_str.OsStr → List Std.U8) (dropsDir : std.fs.ReadDir → Prop)
    (nm : std.fs.DirEntry → Option Str) (sz : Std.Usize)
    (rd : core.result.Result std.fs.ReadDir IoError) : Prop :=
  (∀ e, rd = .Err e → ∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted ∧
    (k = ioNotFound → VecStringDefaultSpec) ∧
    (k ≠ ioNotFound → AllocFmtFormatSpec ∧
      IoErrCtxSpec rootIo root (alloc.vec.Vec String) ∧ ExternalsMore.IoRootSpec rootIo)) ∧
  (∀ dir, rd = .Ok dir → ∃ (pre : List std.fs.DirEntry) (dirLast : std.fs.ReadDir)
      (last : Option (core.result.Result std.fs.DirEntry IoError)) (dirEnd : std.fs.ReadDir),
      NextPrefix std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next dir
        (pre.map okEntry) dirLast ∧
      std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next dirLast =
        ok (last, dirEnd) ∧ dropsDir dirEnd ∧
      (last = none ∨ ∃ e, last = some (.Err e) ∧ ExternalsMore.IoRootSpec rootIo) ∧
      (pre ≠ [] ∨ last ≠ none → MessageSpecs ∧ IoErrCtxSpec rootIo root std.fs.DirEntry) ∧
      (pre ≠ [] → OsStrToStrSpec osBytes) ∧ (∀ d ∈ pre, FileNameIs d (nm d)) ∧
      (pre.filterMap nm ≠ [] → core.mem.size_of String = ok sz ∧ 0 < sz.val ∧
        max 4 (2 * (pre.filterMap nm).length) * sz.val ≤ Std.Isize.max))

/-- `next` on `dir` yields the entries `pre`, then `last`, which is not an entry. -/
def UserDirTerminalStep (dir : std.fs.ReadDir) (pre : List std.fs.DirEntry)
    (dirLast : std.fs.ReadDir) (last : Option (core.result.Result std.fs.DirEntry IoError))
    (dirEnd : std.fs.ReadDir) : Prop :=
  NextPrefix std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next dir
    (pre.map okEntry) dirLast ∧
  std.fs.ReadDir.Insts.CoreIterTraitsIteratorIteratorResultDirEntryError.next dirLast =
    ok (last, dirEnd) ∧
  ∀ d, last ≠ some (.Ok d)

/-- `v` is the empty list for a missing directory, or the names of all its entries. -/
def UserDirListed (nm : std.fs.DirEntry → Option Str)
    (rd : core.result.Result std.fs.ReadDir IoError) (v : alloc.vec.Vec String) : Prop :=
  (∃ e, rd = .Err e ∧ ioErrorKind e = ok ioNotFound ∧ v.val = []) ∨
  ∃ dir, rd = .Ok dir ∧ ∀ pre dirLast last dirEnd, UserDirTerminalStep dir pre dirLast last dirEnd →
    last = none ∧ v.val.map utf8Bytes = (pre.filterMap nm).map (·.val)

/-- `read_dir` fails with a kind other than `NotFound`, or `next` gives an error. -/
def UserDirListingFailed (rd : core.result.Result std.fs.ReadDir IoError) : Prop :=
  (∃ e k, rd = .Err e ∧ ioErrorKind e = ok k ∧ k ≠ ioNotFound) ∨
  ∃ dir, rd = .Ok dir ∧ ∀ pre dirLast last dirEnd, UserDirTerminalStep dir pre dirLast last dirEnd →
    ∃ e, last = some (.Err e)

/-- After `remove_file` gives `rm`: its error checks, or the clean-up giving `rdir`, return. -/
def LegacyEntryRemovalContract (self : legacy_blob.LegacyBlobLoader) (user : utils.AndroidUserId)
    (root : anyhow.Error → ErrRoot) (rootIo : IoError → ErrRoot) (walks : anyhow.Error → Prop)
    (rm : core.result.Result Unit IoError) (rdir : core.result.Result Unit anyhow.Error) : Prop :=
  (∀ e, rm = .Err e → ∃ k, ioErrorKind e = ok k ∧ k ≠ ioInterrupted ∧
    (k ≠ ioNotFound → MessageSpecs ∧ IoErrCtxSpec rootIo root Bool ∧
      ExternalsMore.IoRootSpec rootIo)) ∧
  (rm = .Ok () → legacy_blob.LegacyBlobLoader.remove_user_dir_if_empty self user = ok rdir ∧
    AllocFmtFormatSpec ∧ ExternalsMore.AnyWalkedCtxSpec walks root Unit ∧
    ∀ e, rdir = .Err e → walks e)

end Keystore2Verify.LegacyBlob
