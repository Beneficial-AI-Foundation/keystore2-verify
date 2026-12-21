/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore

/-!
# Definitions for the statements about `boot_level_keys`

The cache of boot level keys keeps its keys in a `VecDeque`, which the translation leaves opaque.
The statements below look at it through the `List` view of the shared assumptions in `Externals`.
-/

namespace Keystore2Verify.BootLevelKeys
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals

/-- The `List` view of a cache queue, front first (the shared observation of `VecDeque`). -/
abbrev View := ZVecQueue → List keystore2_crypto.zvec.ZVec

/-- The bytes `b` spell the ASCII text `text`. -/
def BytesAre (b : List Std.U8) (text : String) : Prop :=
  b.map (fun x => x.val) = text.toList.map Char.toNat

/-- The walked-context assumption `AnyWalkedCtxSpec` for the call `Result::context` that the cache
uses on the result of `get_hkdf_key` and of `expand_key`: an `Ok (Option ZVec)` of `anyhow::Error`
stays `Ok` for any `String` context, and an `Err e` with a stable returning cause walk (`walks e`)
keeps its root cause. The message type is `String`. -/
def ContextKeySpec (walks : anyhow.Error → Prop) (root : anyhow.Error → ErrRoot) : Prop :=
  ExternalsMore.AnyWalkedCtxSpec walks root (Option keystore2_crypto.zvec.ZVec)

/-- The shared assumption `ResultContextAssumption` for the call `Result::context` that `expand_key`
uses on the result of `hkdf_expand`: an `Ok` stays `Ok`, and an `Err x` of
`keystore2_crypto::error::Error` becomes an error whose root cause is `x`. The message type is
`String`. -/
def ContextCryptoSpec (root : anyhow.Error → ErrRoot) : Prop :=
  CryptoCtxSpec root (Option keystore2_crypto.zvec.ZVec)

end Keystore2Verify.BootLevelKeys
