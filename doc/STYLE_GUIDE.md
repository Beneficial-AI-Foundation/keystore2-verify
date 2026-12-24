# Style Guide

This guide covers all hand-written Lean files under `formal/Keystore2Verify/` (`Specs/Defs/`,
`Specs/Statements/`, and `Proofs/`). The generated Aeneas translation in
`formal/Keystore2Verify/Extraction/` is never hand-edited.

We follow the [Mathlib style guide][mathlib-style] with additions for Aeneas verification and
the conventions of `keystore2-verify`.

## General Style Guidelines

### Header and Imports

Every hand-written Lean file starts with a copyright header of the form:

```lean
/-
Copyright (c) 2026 The Beneficial AI Foundation. All rights reserved.
Released under Apache 2.0 license as described in the file NOTICE.
Authors: <Author Name>
-/
```

The repository root contains `NOTICE` (the full Apache License 2.0 text) and
`MODULE_LICENSE_APACHE2` (the AOSP license marker), with no separate `LICENSE` or
`LICENSE-APACHE` file; the license line therefore points to `NOTICE`.

The copyright holder should be the author or their employer. Any human contributor who has made
significant contributions to a file should be added to the `Authors:` line in chronological
order. AI tools cannot be listed as authors.

List `import` statements immediately after the closing `-/` of the file header, with **no blank
lines** between the header and the imports.

### Formatting

- Limit all lines to **100 characters**.
- Wrap multi-line comments and docstrings cleanly, using as much of the 100-character width as
  possible before breaking.
- List imports immediately after the file header without empty lines.
- Follow standard Mathlib syntax conventions checked by the linters (`·` rather than `.` for
  focusing bullets, `<|` rather than `$`, `fun` rather than `λ`, matching `end` for every
  `namespace` and `section`, and no trailing whitespace).
- For helper definitions and lemmas (outside function spec theorems), follow the
  [Mathlib naming guidelines][mathlib-naming].

### Linters

The `Keystore2Verify` library in `lakefile.toml` enables the Mathlib standard linter set,
checks the file license header, and disables relaxed auto-implicits (alongside package-wide
`autoImplicit = false`):

- `weak.linter.mathlibStandardSet = true`
- `weak.linter.style.header.license = "Released under Apache 2.0 license as described in the file NOTICE."`
- `relaxedAutoImplicit = false`

These options apply to the hand-written `Keystore2Verify` library only, not to
`Keystore2Verify.Extraction`.

Run `formal/scripts/check-lint.sh` to verify both:

1. A clean `lake build` with no errors and no warnings outside the script's documented allowlists:
   no `sorry` at all (the allowlist of kept `sorry` statements is empty), 4 frozen-signature
   `(result : Unit)` `linter.unusedVariables` warnings, and 7 unbreakable >100-character
   Aeneas-identifier `linter.style.longLine` warnings.
2. `lake exe runLinter` over `Keystore2Verify`.

Linter warnings should be **resolved, not suppressed**. Remove `#check`/`#eval` leftovers and
avoid `set_option linter.* false` unless there is a clear justification documented in a
comment. Any justified exception to an environment linter goes in
`formal/scripts/nolints.json`, with a one-line reason documented for each exception.

### Tactics and Disallowed Constructs

Flexible (non-terminal) tactics make proofs fragile and harder to maintain. Avoid them whenever
possible:

- **`simp`**: Use `simp?` interactively to collect the used lemmas, then replace with
  `simp only [...]`.
- **`simp_all`**: Use `simp_all?` interactively and replace with `simp_all only [...]`.
- **`grind`**: Prefer targeted alternatives (`scalar_tac`, `omega`, `ring`,
  `linear_combination`, `decide`, `bv_decide`, `bv_tac`) where feasible.
- **`exact?` / `apply?`**: Use interactively to discover lemmas, then replace with explicit
  `exact` or `apply` calls.

When a flexible closing tactic is genuinely the best option (for example, a terminal `simp`
whose explicit lemma list would be impractically long), explain why in a short comment.

Additional tactic and declaration rules:

- **`bv_decide`** is allowed for bitvector goals with concrete literal bit widths (such as
  32-bit or 64-bit masks and shifts).
- Never use `admit` or `native_decide`.
- Never introduce `axiom`, `opaque`, `unsafe`, `extern`, `implemented_by`, custom
  `macro`/`syntax`/`elab`/`notation`, or debug `set_option` directives in hand-written Lean
  files.

### Heartbeats

Keep `set_option maxHeartbeats` increases to the bare minimum needed:

- Always scope the option to the single declaration with `set_option maxHeartbeats N in` (never
  file-wide).
- Use multiples of **200000** (for example, `400000` or `800000`).
- Add a brief comment justifying why the higher budget is needed.
- If a proof needs a large heartbeat budget, consider factoring helper lemmas to bring the cost
  down.

Avoid `set_option` overrides other than scoped `maxHeartbeats` or `maxRecDepth`.

## Repository Layout and Spec File Guidelines

Hand-written Lean code under `formal/Keystore2Verify/` is organized into three trees:

- `Specs/Defs/<Module>.lean`: pure helper definitions and named assumptions about external
  functions. Nothing here is an axiom and nothing is proved.
- `Proofs/<Module>/<Function>.lean`: specification theorems and proofs for one extracted Rust
  function, together with helper lemmas specific to that proof. Shared helper lemmas live in
  `Proofs/Lemmas/`.
- `Specs/Statements/<Module>.lean`: `recall` restatements of every exported theorem in
  `Proofs/<Module>/`, each followed by an axiom guard.

Rules for spec files under `formal/Keystore2Verify/Proofs/`:

- Each extracted Rust function gets its own file named in UpperCamelCase matching the function
  name (for example, `compute_block_mode_bitmap` lives in `ComputeBlockModeBitmap.lean`).
- Place the file in a folder matching the Rust source file (for example, `MetricsStore/` for
  `keystore2/src/metrics_store.rs`, `DatabaseKeystoreDb/` for
  `keystore2/src/database/keystore_db.rs`). If two functions in the same Rust file share a
  name, add a distinguishing prefix (such as the enclosing type name).
- Immediately after the imports, include a module docstring that concisely describes the
  function and gives the Rust source file path in a `Source:` line:

```lean
/-!
# Spec theorem for `keystore2::module::function_name`

Brief description of what the function does and its purpose.

Source: "keystore2/src/module.rs"
-/
```

## Spec Theorem Style

Provide one primary `@[step]` Hoare-triple theorem per extracted Rust function, using Aeneas
weakest-precondition syntax `⦃ ... ⦄`. The canonical layout is:

```lean
/-- **Spec theorem for `keystore2::module::function_name`**

Concise natural-language description of what the function guarantees and under which
preconditions or external-function assumptions it holds.
Intent: module.rs:123-145. -/
@[step]
theorem function_name_spec (a : ArgType) (b : ArgType)
    (h_pre : pre_condition_1)
    (h_ext : ExternalCallSpec) :
    function_name a b ⦃ (result : ResultType) =>
      post_condition_1 ∧
      post_condition_2 ⦄ := by
  unfold function_name
  step*
```

- Tag the primary function spec with `@[step]` on its own line immediately above `theorem`.
- Name the theorem `<function_name>_spec` inside the matching `namespace keystore2.<mod>...` so
  that its fully qualified identifier is the extracted function's full name with `_spec`
  appended. Open `namespace ...` above the declarations and close it with `end ...` at the end
  of the file.
- Start the theorem docstring with `**Spec theorem for \`<full::rust::name>\`**` and include an
  `Intent:` line citing the Rust `file:line` (or line range) for the intended behaviour. Put
  `Intent:` lines in the theorem docstring, **not** in proof comments.
- Name function arguments exactly as in the extracted function definition, and state
  preconditions and external contracts as named hypotheses `(h_... : ...)`.
- Immediately after the main `:`, start a new line for the function application and WP binder:
  `function_name a b ⦃ (result : ResultType) =>`.
- Always annotate the WP result binder explicitly in parentheses — `(result : ResultType)` (or
  a tuple pattern `(a, b)` for pair results) — never an untyped bare binder `⦃ r =>`.
- Write postconditions as a conjunction `post_condition_1 ∧ post_condition_2 ∧ ...` inside
  `⦃ ... ⦄`.
- Indentation structure:
  - `@[step]` attribute and `theorem <fn>_spec`: **0 spaces**
  - Arguments, preconditions, and the function-application line: **4 spaces**
  - Postcondition conjuncts: **6 spaces**
  - Proof body: **2 spaces**
- Supplementary case theorems (for example, specific error or overflow paths not folded into
  the main triple) may live in the same file without `@[step]`. They still carry the
  `**Spec theorem for ...**` header and an `Intent:` line in their docstring.

## External Behaviour, Honest Specs, and Satisfiability Witnesses

### Named Contract Hypotheses in `Specs/Defs/`

Hand-written files add no axioms. The generated translation in `formal/Keystore2Verify/Extraction/`
declares opaque Rust items as axioms (`formal/EXTRACTION.md`), while external behaviour enters
specifications **only** as named `Prop`-valued contract hypotheses defined in
`formal/Keystore2Verify/Specs/Defs/` and passed explicitly as hypotheses to the theorems that
use them.

- Every assumption or contract definition in `Specs/Defs/` must include a `Domain:` line with
  `call sites:` in its docstring, stating the inputs and regimes covered and the Rust
  `file:line` sites where it applies (for example,
  `Domain: positive increments; call sites: metrics_store.rs:783.`).
- Any unproved assumption about opaque `keystore2` code begins its docstring with
  `Unproved assumption about keystore2 code` and includes an `Intent:` line with the Rust
  `file:line`.
- Where a translation idealisation documented in `formal/EXTRACTION.md` restricts what a
  statement can assert, mark the theorem docstring with the matching disclosure tag
  (`boundary(...)`, `dropped write:`, `dropped effect:`, `termination only`, or
  `open: verification of this intended behaviour is incomplete`).

### Honest Specifications

Every specification theorem must be meaningful and transparent:

- **No body restatement**: a postcondition must state what the Rust function guarantees at the
  specification level, not merely restate the extracted Lean body or reduce to a tautology.
- **No hidden conclusion forwarding**: no hypothesis may carry the conclusion silently. When a
  function's result genuinely comes from an opaque callee's contract, the theorem docstring
  must disclose explicitly which opaque callee and which contract the result comes from.
- **No vacuous hypotheses**: preconditions must be jointly satisfiable. Every new or changed
  specification must have a concrete satisfying witness showing that all of its hypotheses can
  hold simultaneously.

### Non-Trivial `*_satisfiable` Witnesses

Model-consistency lemmas (`*_satisfiable`, such as those in
`formal/Keystore2Verify/Proofs/Externals/Satisfiable.lean`) check that contract hypotheses can
be realised together without contradiction.

- Every `*_satisfiable` lemma must prove that its constructed witness actually **returns**
  (`ok ...`) on the inputs and paths that the contract covers.
- Never leave a `*_satisfiable` lemma weak enough to be satisfied vacuously by an
  always-failing witness (such as `fun _ => fail .panic`).

## Proof Style (`step` Tactics and Shared Adapters)

### Shared `@[step]` Adapters

- Shared `@[step]` adapters — including `spec_with_eq` and adapters for logging, `core::fmt`
  formatting, `Deref`, `format`, and `must_use` — live in
  `formal/Keystore2Verify/Proofs/Lemmas/StepAdapters.lean`.
- General helper lemmas for moving between triples `m ⦃ p ⦄` and equations `m = ok v` live in
  `formal/Keystore2Verify/Proofs/Lemmas/SpecStyle.lean`.

### Acyclic Callee Imports

- Each proof file imports the proof files of the extracted `keystore2` callees it calls, so
  those callees' `@[step]` specs are visible to `step`.
- The import graph under `formal/Keystore2Verify/Proofs/` must remain strictly acyclic.

### Writing `step`-Style Proofs

Prove triple goals (`f args ⦃ ... ⦄`) in Aeneas `step` style so proofs stay concise and
resilient across toolchain updates:

1. Start with `unfold f`. Never run `step*` before `unfold`: otherwise `step` applies the
   theorem to itself and the declaration fails termination checking.
2. `split` on the `match` or `if` branches that the postcondition depends on.
3. Advance through monadic calls with `step*` or `step with ...`.
4. Close remaining leaf goals with targeted tactics (`scalar_tac`, `omega`, `decide`,
   `bv_decide`, `bv_tac`, `simp only [...]`, `simp_all only [...]`).

Where `step` does not fit directly (for example, SQL `QueryRowSpec` equations or case analysis
on raw file bytes or SQL cells), still use `step` for the monadic plumbing between case splits.

## Recalls and Axiom Guards

Every exported theorem in `formal/Keystore2Verify/Proofs/<Module>/` is restated with `recall`
in `formal/Keystore2Verify/Specs/Statements/<Module>.lean`.

Immediately after **every** `recall`, add an axiom guard recording only the dependencies that
`#print axioms` prints for that declaration (omitting any optional group not reached):

```lean
/-- info: '<Full.Qualified.Name>' depends on axioms: [<reached standard axioms: propext,
 Classical.choice, Quot.sound>, <generated bv_decide axioms if reached>,
 <extraction axioms if reached>] -/
#guard_msgs (whitespace := lax) in
#print axioms <name>
```

- Hand-written files add no manually declared `axiom` declarations. A guard for a proved statement
  lists only the dependencies that `#print axioms` prints for it: the subset of Lean's standard
  axioms (`propext`, `Classical.choice`, `Quot.sound`) it reaches, any generated `bv_decide` axioms
  (`_native.bv_decide.ax_*`) where `bv_decide` is used, and the extraction axioms (opaque Rust
  items declared in `Keystore2Verify.Extraction`) that the proof reaches; external behaviour enters
  only as named contract hypotheses.
- The 11 open statements have no proof. Each is a `def <name>_intent : Prop` in
  `formal/Keystore2Verify/Specs/OpenIntent/`, and its entry in `Specs/Statements/` is
  `example : <name>_intent = (…) := rfl` followed by an axiom guard (which does not show
  `sorryAx`). That makes 748 recalled theorems, all proved, and 11 open intents. No theorem,
  lemma or definition outside `Specs/OpenIntent/` mentions an `*_intent`, and no `sorry` or new
  `axiom` is allowed in hand-written files; `formal/scripts/check-lint.sh` checks all three.

## Terminology

In docstrings, comments, documentation, commit messages, and pull-request descriptions, refer
to a contract hypothesis for an external or opaque function as an **assumption about an
external function** (or simply an **assumption** or **contract**), matching the terminology in
`formal/EXTRACTION.md`.

[mathlib-style]: https://leanprover-community.github.io/contribute/style.html
[mathlib-naming]: https://leanprover-community.github.io/contribute/naming.html
