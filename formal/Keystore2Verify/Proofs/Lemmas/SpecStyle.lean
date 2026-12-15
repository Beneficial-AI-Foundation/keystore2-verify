/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-APACHE.
Authors: Keystore2 Verify Contributors
-/
import Keystore2Verify.Specs.Defs.Externals
import Keystore2Verify.Specs.Defs.ExternalsMore

/-!
# Helper lemmas for statements written as Hoare triples

The specifications state each function as one triple `m ⦃ p ⦄`. This file gives the lemmas that
move between a triple and an equation `m = ok v`, so that a statement written as an equation can be
proved from a triple and the other way round, and the pointwise pre-conditions that a triple puts
on a `.context(..)` call after a read that returns `Result<T, anyhow::Error>`.

1. Triples and equations: `spec_iff_ok` and the forms of it for an equation, a conjunction, an
   existential and a pair as post-condition; `spec_congr` and `returns_imp_iff`.
2. `context` with any message type: `CtxKeeps ctx root r` says that the context call `ctx` keeps
   the result `r` of one read (an `Ok` stays the same, an `Err` keeps its root cause), and
   `WithContext ctx x e` says that `e` is `x` with a context added. Its constructors take an
   `ExternalsMore.WalkedContextAssumption` on `ctx` whose observation projects to the root cause.
3. `context` with a `&str` message (`strCtx`): `StrCtxKeeps` and `WithStrContext` are `CtxKeeps`
   and `WithContext` at `strCtx`. Their constructors take the assumptions
   `ExternalsMore.AnyStrCtxPreservesOkSpec`, `ExternalsMore.AnyWalkedStrCtxSpec` or any
   `ExternalsMore.WalkedContextAssumption` on `strCtx` whose observation projects to the root
   cause, such as `DatabaseKeystoreDb.BlobErrorContextSpec`.
4. `context` with a `String` message (`stringCtx`): `StringCtxKeeps` and `WithStringContext`, the
   same from `ExternalsMore.AnyWalkedCtxSpec`.

The file imports only `Externals` and `ExternalsMore`, so that every file under `Proofs/` can
import it.
-/

namespace Keystore2Verify.SpecStyle
open Aeneas Aeneas.Std Result keystore2 Keystore2Verify.Externals

/-! ## Triples and equations -/

/-- A triple holds exactly when the computation returns a value that meets the post-condition. -/
theorem spec_iff_ok {α : Type} {m : Result α} {p : α → Prop} :
    m ⦃ p ⦄ ↔ ∃ v, m = ok v ∧ p v := by
  cases m with
  | ret r => simp only [WP.spec_ok, Result.ok.injEq, exists_eq_left']
  | vis i k => simp only [WP.spec_vis, vis_not_ok, false_and, exists_false]
  | div => simp only [WP.spec_div, div_not_ok, false_and, exists_false]

/-- A triple whose post-condition is `result = v` is the equation `m = ok v`. -/
theorem spec_eq_iff_ok {α : Type} {m : Result α} {v : α} :
    m ⦃ (result : α) => result = v ⦄ ↔ m = ok v :=
  spec_iff_ok.trans ⟨fun ⟨_, h, hw⟩ => hw ▸ h, fun h => ⟨v, h, rfl⟩⟩

/-- A computation that returns `v` meets every post-condition that `v` meets. -/
theorem spec_of_ok {α : Type} {m : Result α} {p : α → Prop} {v : α} (h : m = ok v) (hv : p v) :
    m ⦃ p ⦄ :=
  spec_iff_ok.mpr ⟨v, h, hv⟩

/-- A triple whose post-condition is `result = v ∧ Q` is the equation `m = ok v` and `Q`. -/
theorem spec_ok_and_iff {α : Type} {m : Result α} {v : α} {Q : Prop} :
    m ⦃ (result : α) => result = v ∧ Q ⦄ ↔ m = ok v ∧ Q :=
  spec_iff_ok.trans
    ⟨fun ⟨_, h, hw, hq⟩ => ⟨hw ▸ h, hq⟩, fun ⟨h, hq⟩ => ⟨v, h, rfl, hq⟩⟩

/-- A triple whose post-condition says that the result is `f x` for an `x` with `P x` is the
existence of such an `x` with `m = ok (f x)`. -/
theorem spec_exists_eq_iff {α β : Type} {m : Result α} {f : β → α} {P : β → Prop} :
    m ⦃ (result : α) => ∃ x, result = f x ∧ P x ⦄ ↔ ∃ x, m = ok (f x) ∧ P x :=
  spec_iff_ok.trans
    ⟨fun ⟨_, h, x, hw, hp⟩ => ⟨x, hw ▸ h, hp⟩, fun ⟨x, h, hp⟩ => ⟨f x, h, x, rfl, hp⟩⟩

/-- `spec_exists_eq_iff` with two witnesses. -/
theorem spec_exists2_eq_iff {α β γ : Type} {m : Result α} {f : β → γ → α}
    {P : β → γ → Prop} :
    m ⦃ (result : α) => ∃ x y, result = f x y ∧ P x y ⦄ ↔ ∃ x y, m = ok (f x y) ∧ P x y :=
  spec_iff_ok.trans
    ⟨fun ⟨_, h, x, y, hw, hp⟩ => ⟨x, y, hw ▸ h, hp⟩,
      fun ⟨x, y, h, hp⟩ => ⟨f x y, h, x, y, rfl, hp⟩⟩

/-- `spec_iff_ok` for a computation that returns a pair, with a post-condition on its parts. -/
theorem spec_pair_iff {α β : Type} {m : Result (α × β)} {p : α → β → Prop} :
    m ⦃ (a, b) => p a b ⦄ ↔ ∃ a b, m = ok (a, b) ∧ p a b :=
  spec_iff_ok.trans ⟨fun ⟨(a, b), h, hp⟩ => ⟨a, b, h, hp⟩, fun ⟨a, b, h, hp⟩ => ⟨(a, b), h, hp⟩⟩

/-- A triple whose post-condition fixes both parts of a pair is the equation `m = ok (a, b)`. -/
theorem spec_pair_eq_iff {α β : Type} {m : Result (α × β)} {a : α} {b : β} :
    m ⦃ (r, s) => r = a ∧ s = b ⦄ ↔ m = ok (a, b) :=
  spec_pair_iff.trans
    ⟨fun ⟨_, _, h, hr, hs⟩ => hr ▸ hs ▸ h, fun h => ⟨a, b, h, rfl, rfl⟩⟩

/-- Triples with equivalent post-conditions are equivalent. -/
theorem spec_congr {α : Type} {m : Result α} {p q : α → Prop} (hpq : ∀ x, p x ↔ q x) :
    m ⦃ p ⦄ ↔ m ⦃ q ⦄ :=
  ⟨fun h => WP.spec_mono h fun x => (hpq x).mp, fun h => WP.spec_mono h fun x => (hpq x).mpr⟩

/-- A statement conditional on the function's own return, `∀ v, m = ok v → p v`, is a triple
whose pre-condition is that `m` returns. Such statements stay separate from the function's main
triple, whose guarded pre-conditions cannot be recovered from `m = ok v` alone. -/
theorem returns_imp_iff {α : Type} {m : Result α} {p : α → Prop} :
    (∀ v, m = ok v → p v) ↔ (m ⦃ fun _ => True ⦄ → m ⦃ p ⦄) := by
  constructor
  · intro h hret
    obtain ⟨v, hv, -⟩ := spec_iff_ok.mp hret
    exact spec_of_ok hv (h v hv)
  · intro h v hv
    obtain ⟨w, hw, hp⟩ := spec_iff_ok.mp (h (spec_of_ok hv trivial))
    rw [hv] at hw
    obtain rfl := Result.ok_injective hw
    exact hp

/-- The equation `m = ok v` as a triple. -/
theorem of_eq_ok {α : Type} {m : Result α} {v : α} (h : m = ok v) :
    m ⦃ (result : α) => result = v ⦄ :=
  spec_eq_iff_ok.mpr h

/-! ## `context` on a result that holds an `anyhow::Error` -/

/-- What a `.context(..)` call `ctx` with a message of type `C` does to the result `r` of one read:
it keeps an `Ok` value, and it turns an `Err x` into an `Err` with the root cause of `x`. It is the
pre-condition of the read at one call site, for this result only. -/
def CtxKeeps {T C : Type}
    (ctx : core.result.Result T anyhow.Error → C → Result (core.result.Result T anyhow.Error))
    (root : anyhow.Error → ErrRoot) : core.result.Result T anyhow.Error → Prop
  | .Ok v => ∀ c : C, ctx (.Ok v) c = ok (.Ok v)
  | .Err x => ∀ c : C, ∃ e, ctx (.Err x) c = ok (.Err e) ∧ root e = root x

/-- `e` is the error `x` with a context added by the call `ctx` (the message text is not specified,
idealisation I6). -/
def WithContext {T C : Type}
    (ctx : core.result.Result T anyhow.Error → C → Result (core.result.Result T anyhow.Error))
    (x e : anyhow.Error) : Prop :=
  ∃ c : C, ctx (.Err x) c = ok (.Err e)

/-- On an `Ok`, a `WalkedContextAssumption` on `ctx` with a `String` or `&str` message gives
`CtxKeeps`. -/
theorem CtxKeeps.of_walked_ok {T C O : Type} {walks : anyhow.Error → Prop}
    {obs : anyhow.Error → O}
    {ctx : core.result.Result T anyhow.Error → C → Result (core.result.Result T anyhow.Error)}
    {root : anyhow.Error → ErrRoot} {v : T}
    (h : ExternalsMore.WalkedContextAssumption walks obs obs ctx) (hC : C = String ∨ C = Str) :
    CtxKeeps ctx root (.Ok v) :=
  fun c => h.1 hC v c

/-- On an error whose cause chain can be walked, a `WalkedContextAssumption` on `ctx` with an
observation `obs` that `proj` maps to the root cause gives `CtxKeeps`. -/
theorem CtxKeeps.of_walked_err {T C O : Type} {walks : anyhow.Error → Prop}
    {obs : anyhow.Error → O}
    {ctx : core.result.Result T anyhow.Error → C → Result (core.result.Result T anyhow.Error)}
    {root : anyhow.Error → ErrRoot} {x : anyhow.Error}
    (proj : O → ErrRoot) (hproj : ∀ e, proj (obs e) = root e)
    (h : ExternalsMore.WalkedContextAssumption walks obs obs ctx) (hw : walks x) :
    CtxKeeps ctx root (.Err x) := fun c => by
  obtain ⟨e, he, ho⟩ := h.2 x c hw
  exact ⟨e, he, by rw [← hproj e, ← hproj x, ho]⟩

/-! ## `context` with a `&str` message -/

/-- `Result::context` with a `&str` message on a result that holds an `anyhow::Error`. -/
noncomputable abbrev strCtx {T : Type} :=
  core.result.Result.Insts.AnyhowContext.context (T := T)
    anyhow.Error.Insts.AnyhowContextExtStdError
    (Shared0T.Insts.CoreFmtDisplay Str.Insts.CoreFmtDisplay)

/-- `CtxKeeps` for a `&str` message. It follows from `AnyStrCtxPreservesOkSpec` on an `Ok`, and
from `AnyWalkedStrCtxSpec` and `walks x` on an `Err x`. -/
abbrev StrCtxKeeps {T : Type} (root : anyhow.Error → ErrRoot) :
    core.result.Result T anyhow.Error → Prop :=
  CtxKeeps strCtx root

/-- `WithContext` for a `&str` message at the type `T`. -/
abbrev WithStrContext (T : Type) (x e : anyhow.Error) : Prop :=
  WithContext (strCtx (T := T)) x e

/-- On an `Ok`, `AnyStrCtxPreservesOkSpec` gives `StrCtxKeeps`. -/
theorem StrCtxKeeps.of_ok {T : Type} {root : anyhow.Error → ErrRoot} {v : T}
    (h : ExternalsMore.AnyStrCtxPreservesOkSpec T) :
    StrCtxKeeps root (.Ok v : core.result.Result T anyhow.Error) :=
  fun c => h v c

/-- On an `Ok`, `AnyWalkedStrCtxSpec` gives `StrCtxKeeps`. -/
theorem StrCtxKeeps.of_walked_ok {T : Type} {walks : anyhow.Error → Prop}
    {root : anyhow.Error → ErrRoot} {v : T} (h : ExternalsMore.AnyWalkedStrCtxSpec walks root T) :
    StrCtxKeeps root (.Ok v : core.result.Result T anyhow.Error) :=
  CtxKeeps.of_walked_ok h (Or.inr rfl)

/-- On an error whose cause chain can be walked, `AnyWalkedStrCtxSpec` gives `StrCtxKeeps`. -/
theorem StrCtxKeeps.of_walked_err {T : Type} {walks : anyhow.Error → Prop}
    {root : anyhow.Error → ErrRoot} {x : anyhow.Error}
    (h : ExternalsMore.AnyWalkedStrCtxSpec walks root T) (hw : walks x) :
    StrCtxKeeps root (.Err x : core.result.Result T anyhow.Error) :=
  CtxKeeps.of_walked_err id (fun _ => rfl) h hw

/-- `CtxKeeps.of_walked_err` for a `&str` message. With `proj := Prod.fst` it takes
`DatabaseKeystoreDb.BlobErrorContextSpec walks root cause`, whose observation is
`fun e => (root e, cause e)`: `StrCtxKeeps.of_walked_detail_err Prod.fst (fun _ => rfl) h hw`. -/
theorem StrCtxKeeps.of_walked_detail_err {T O : Type} {walks : anyhow.Error → Prop}
    {obs : anyhow.Error → O} {root : anyhow.Error → ErrRoot} {x : anyhow.Error}
    (proj : O → ErrRoot) (hproj : ∀ e, proj (obs e) = root e)
    (h : ExternalsMore.WalkedContextAssumption walks obs obs (strCtx (T := T))) (hw : walks x) :
    StrCtxKeeps root (.Err x : core.result.Result T anyhow.Error) :=
  CtxKeeps.of_walked_err proj hproj h hw

/-! ## `context` with a `String` message -/

/-- `Result::context` with a `String` message on a result that holds an `anyhow::Error`. -/
noncomputable abbrev stringCtx {T : Type} :=
  core.result.Result.Insts.AnyhowContext.context (T := T)
    anyhow.Error.Insts.AnyhowContextExtStdError alloc.string.String.Insts.CoreFmtDisplay

/-- `CtxKeeps` for a `String` message: the pre-condition that `AnyWalkedCtxSpec` gives. -/
abbrev StringCtxKeeps {T : Type} (root : anyhow.Error → ErrRoot) :
    core.result.Result T anyhow.Error → Prop :=
  CtxKeeps stringCtx root

/-- `WithContext` for a `String` message at the type `T`. -/
abbrev WithStringContext (T : Type) (x e : anyhow.Error) : Prop :=
  WithContext (stringCtx (T := T)) x e

/-- On an `Ok`, `AnyWalkedCtxSpec` gives `StringCtxKeeps`. -/
theorem StringCtxKeeps.of_walked_ok {T : Type} {walks : anyhow.Error → Prop}
    {root : anyhow.Error → ErrRoot} {v : T} (h : ExternalsMore.AnyWalkedCtxSpec walks root T) :
    StringCtxKeeps root (.Ok v : core.result.Result T anyhow.Error) :=
  CtxKeeps.of_walked_ok h (Or.inl rfl)

/-- On an error whose cause chain can be walked, `AnyWalkedCtxSpec` gives `StringCtxKeeps`. -/
theorem StringCtxKeeps.of_walked_err {T : Type} {walks : anyhow.Error → Prop}
    {root : anyhow.Error → ErrRoot} {x : anyhow.Error}
    (h : ExternalsMore.AnyWalkedCtxSpec walks root T) (hw : walks x) :
    StringCtxKeeps root (.Err x : core.result.Result T anyhow.Error) :=
  CtxKeeps.of_walked_err id (fun _ => rfl) h hw

end Keystore2Verify.SpecStyle
