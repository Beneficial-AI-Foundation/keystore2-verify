#!/usr/bin/env bash
# Lean build-warning, axiom-based sorry gate, and Batteries environment-linter
# check for keystore2-verify.
#
# Usage:
#   formal/scripts/check-lint.sh [--no-build] [--build-log <path>] [--check-log <path>]
#   formal/scripts/check-lint.sh --self-test
#
# What this script checks:
#   1. Runs `lake build` (unless `--no-build` or `--check-log` is passed) with
#      `LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}` and verifies exit code 0.
#   2. Parses the `lake build` log (Layer 2) and fails on ANY error or ANY
#      warning outside the documented allowlist:
#        - no `sorry` at all (the kept-sorry list is empty),
#        -  4 frozen-signature `(result : Unit)` `linter.unusedVariables` warnings,
#        -  7 unbreakable >100-char Aeneas-identifier `linter.style.longLine` warnings.
#   3. Scans every hand-written `Keystore2Verify` Lean file (comments and string
#      literals stripped) and fails if any file sets `warn.sorry` or uses an `*_intent`
#      outside `Specs/OpenIntent/` (printing file and line); then walks the compiled
#      Lean environment of all hand-written `Keystore2Verify` modules (Layer 1,
#      deciding gate) and fails unless: no declaration (public, private or generated)
#      depends on `sorryAx`; every axiom lives in `Extraction/Keystore2.lean` and is a
#      type or a function or constant whose type ends in `Result _` (the two pinned
#      `bv_decide` axioms excepted), so the project has no other Prop axiom; every
#      declaration depends only on the standard axioms and these; and no declaration
#      mentions an `*_intent` definition of `Specs/OpenIntent/`.
#   4. Runs Batteries' `runLinter --no-build` from `formal/` (so its CWD-relative
#      `scripts/nolints.json` resolves to `formal/scripts/nolints.json`) over all
#      `Keystore2Verify.Specs.Statements.*` root modules.
#
# Justifications for `formal/scripts/nolints.json` (Batteries parses that file as
# strict JSON `Array (Name × Name)` without comments):
#   - `Keystore2Verify.Extraction.Keystore2` (`defsWithUnderscore`, `docBlame`,
#     `unusedArguments`, `simpNF`): generated Aeneas translation of the Rust
#     crate; never hand-edited.
#   - `Keystore2Verify.AuditLog.AuditInvocation.calling_app` in
#     `formal/Keystore2Verify/Specs/Defs/AuditLog.lean` (`defsWithUnderscore`):
#     Rust field name preserved in the frozen specification definitions.
#   - The 11 `*_intent` definitions in `formal/Keystore2Verify/Specs/OpenIntent/`
#     (`defsWithUnderscore`): migrated from the 11 kept-sorry statements, sharing
#     their snake_case naming with the `_intent` suffix.

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
REPO_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"

NO_BUILD=0
BUILD_LOG=""
CHECK_LOG=""
SELF_TEST=0

usage() {
  sed -n '2,35p' "$0" | sed 's/^# \{0,1\}//'
  exit 2
}

while [[ $# -gt 0 ]]; do
  case "$1" in
    --no-build)
      NO_BUILD=1
      shift
      ;;
    --build-log)
      BUILD_LOG="${2:?missing path for --build-log}"
      shift 2
      ;;
    --check-log)
      CHECK_LOG="${2:?missing path for --check-log}"
      shift 2
      ;;
    --self-test)
      SELF_TEST=1
      shift
      ;;
    -h|--help)
      usage
      ;;
    *)
      echo "Unknown argument: $1" >&2
      usage
      ;;
  esac
done

TMP_LOG=""
cleanup() {
  if [[ -n "$TMP_LOG" && -f "$TMP_LOG" ]]; then
    rm -f "$TMP_LOG"
  fi
}
trap cleanup EXIT

run_python_gate() {
  local mode="$1"
  local arg2="${2:-}"
  python3 - "$REPO_ROOT" "$mode" "$arg2" <<'PY'
import os
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

repo_root = Path(sys.argv[1])
mode = sys.argv[2]
log_path = Path(sys.argv[3]) if sys.argv[3] else None

DIAG_RE = re.compile(r"^(warning|error): (\S+?):(\d+):(\d+): (.*)$")
BARE_DIAG_RE = re.compile(r"^(warning|error): (.*)$")
SORRY_MSG_RE = re.compile(r"^declaration uses [`']sorry[`']$")
UNUSED_RESULT_RE = re.compile(r"^Variable name [`']result[`'] is not explicitly referenced\.")
LONG_LINE_RE = re.compile(r"^This line exceeds the 100 character limit, please shorten it!$")

DECL_START_RE = re.compile(
    r"^[ \t]*(?:@\[(?:[^\[\]]|\[[^\[\]]*\])*\][ \t]+)*"
    r"(?:(?:private|protected|public|meta|noncomputable|unsafe|partial|scoped|local|nonrec)[ \t]+)*"
    r"(?:theorem|lemma|def|abbrev|instance|example|structure|inductive|class|opaque|axiom)"
    r"\b[ \t]*([^\s(:{\[\n]*)"
)
NAMESPACE_RE = re.compile(r"^[ \t]*namespace[ \t]+([^\s]+)")
SECTION_RE = re.compile(r"^[ \t]*section(?:[ \t]+([^\s]+))?[ \t]*$")
END_RE = re.compile(r"^[ \t]*end(?:[ \t]+([^\s]+))?[ \t]*$")

# No kept-sorry statements: the gate demands zero `sorry`. The 11 open statements are
# `def <name>_intent : Prop` in `Keystore2Verify.Specs.OpenIntent` and have no proof.
KEPT_SORRY_ALLOWLIST = frozenset()

KEPT_SORRY_NAMES = sorted(decl for _, decl in KEPT_SORRY_ALLOWLIST)

# Exact checked-in list of compiler-generated auxiliary declaration names that a kept
# declaration depends on. Empty, like the kept list.
KEPT_SORRY_AUX_NAMES = []

KEPT_SORRY_RAW_NAMES = sorted(KEPT_SORRY_NAMES + KEPT_SORRY_AUX_NAMES)

# Matches any non-comment, non-string reference to the `warn.sorry` option
# (including whitespace/newline around `.` or guillemet-escaped components).
WARN_SORRY_RE = re.compile(
    r"(?:(?<![\w«])«?warn»?\s*\.\s*«?sorry»?(?![\w»])|«warn\.sorry»)"
)

# 4 frozen-signature `(result : Unit)` `linter.unusedVariables` warnings.
FROZEN_UNUSED_RESULT_ALLOWLIST = frozenset({
    (
        "formal/Keystore2Verify/Proofs/AsyncTask/Queue.lean",
        "keystore2.async_task.AsyncTask.queue_spec",
    ),
    (
        "formal/Keystore2Verify/Proofs/AsyncTask/QueueHi.lean",
        "keystore2.async_task.AsyncTask.queue_hi_spec",
    ),
    (
        "formal/Keystore2Verify/Proofs/AsyncTask/QueueLo.lean",
        "keystore2.async_task.AsyncTask.queue_lo_spec",
    ),
    (
        "formal/Keystore2Verify/Proofs/DatabasePerboot/PerbootDB.lean",
        "keystore2.database.perboot.PerbootDB.insert_auth_token_entry_spec",
    ),
})

# 7 unbreakable >100-char Aeneas-identifier `linter.style.longLine` warnings:
# maps file -> (expected_max_count, required_unbreakable_identifier_substring).
LONG_LINE_ALLOWLIST = {
    "formal/Keystore2Verify/Specs/Defs/MetricsStore.lean": (
        1,
        "CoreOpsFunctionFnOnceTupleShared0HashMapKeystoreAtomPayloadI32RandomStateGlobalResultVecKeystoreAtomError",
    ),
    "formal/Keystore2Verify/Proofs/MetricsStore/GetAtoms.lean": (
        2,
        "CoreOpsFunctionFnOnceTupleShared0HashMapKeystoreAtomPayloadI32RandomStateGlobalResultVecKeystoreAtomError",
    ),
    "formal/Keystore2Verify/Specs/Statements/MetricsStore.lean": (
        2,
        "CoreOpsFunctionFnOnceTupleShared0HashMapKeystoreAtomPayloadI32RandomStateGlobalResultVecKeystoreAtomError",
    ),
    "formal/Keystore2Verify/Proofs/Operation/OperationDbGet.lean": (
        1,
        "CoreOpsFunctionFnOnceTupleShared0WeakOperationGlobalOptionArcOperation.call_once",
    ),
    "formal/Keystore2Verify/Specs/Statements/Operation.lean": (
        1,
        "CoreOpsFunctionFnOnceTupleShared0WeakOperationGlobalOptionArcOperation.call_once",
    ),
}


def strip_lean_comments_keep_lines(text: str) -> str:
    """Strip Lean comments and string interiors while preserving line numbers
    and replacing block comments with whitespace so adjacent tokens never merge."""
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if text.startswith("/-", i):
            if depth == 0:
                out.append(" ")
            depth += 1
            i += 2
            continue
        if depth and text.startswith("-/", i):
            depth -= 1
            i += 2
            continue
        if depth:
            if text[i] == "\n":
                out.append("\n")
            i += 1
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if text[i] == '"':
            if i > 0 and text[i - 1] == '!':
                out.append(text[i])
                i += 1
                continue
            j = i + 1
            while j < n and text[j] != '"':
                if text[j] == "\\":
                    if j + 1 < n and text[j + 1] == "\n":
                        out.append("\n")
                    j += 2
                else:
                    if text[j] == "\n":
                        out.append("\n")
                    j += 1
            out.append('""')
            i = j + 1 if j < n else n
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def lookup_decl_at_line(lean_file: Path, line_no: int, *, exact_header_line: bool = False):
    """Resolve the declaration name at `line_no`.
    When `exact_header_line=True`, returns the declaration name ONLY if `line_no`
    itself starts a recognized declaration header (otherwise returns `None`), so an
    unrecognized header can never inherit the previous declaration's name."""
    if not lean_file.is_file():
        return None
    clean = strip_lean_comments_keep_lines(lean_file.read_text(encoding="utf-8"))
    scopes = []
    current_decl = None
    for idx, line in enumerate(clean.splitlines(), start=1):
        line_decl = None
        m_ns = NAMESPACE_RE.match(line)
        if m_ns:
            scopes.append(("ns", m_ns.group(1)))
        else:
            m_sec = SECTION_RE.match(line)
            if m_sec:
                scopes.append(("sec", m_sec.group(1)))
            else:
                m_end = END_RE.match(line)
                if m_end and scopes:
                    scopes.pop()
                else:
                    m_decl = DECL_START_RE.match(line)
                    if m_decl:
                        raw = m_decl.group(1).strip("«»")
                        ns_parts = [name for kind, name in scopes if kind == "ns" and name]
                        line_decl = (
                            ".".join(ns_parts + [raw]) if (raw and ns_parts)
                            else (raw or "<anonymous>")
                        )
                        current_decl = line_decl
        if idx == line_no:
            return line_decl if exact_header_line else current_decl
    return None if exact_header_line else current_decl


def get_source_line(lean_file: Path, line_no: int) -> str:
    if not lean_file.is_file() or line_no < 1:
        return ""
    lines = lean_file.read_text(encoding="utf-8").splitlines()
    return lines[line_no - 1] if line_no <= len(lines) else ""


def check_log_text(root: Path, log_text: str):
    errors = []
    sorry_count = 0
    sorry_hits = {}
    unused_count = 0
    long_line_counts = {}

    for line in log_text.splitlines():
        m = DIAG_RE.match(line)
        if m:
            kind, rel_path, lineno_s, _col, msg = m.groups()
            lineno = int(lineno_s)
            msg_s = msg.strip()
            if kind == "error":
                errors.append(f"build error: {line}")
                continue
            if SORRY_MSG_RE.match(msg_s):
                sorry_count += 1
                decl = lookup_decl_at_line(root / rel_path, lineno, exact_header_line=True)
                key = (rel_path, decl)
                if decl is not None and key in KEPT_SORRY_ALLOWLIST:
                    sorry_hits[key] = sorry_hits.get(key, 0) + 1
                    if sorry_hits[key] > 1:
                        errors.append(
                            f"duplicate kept sorry warning at {rel_path}:{lineno} (decl={decl})"
                        )
                else:
                    errors.append(
                        f"unlisted sorry warning at {rel_path}:{lineno} (decl={decl or '<unresolved>'})"
                    )
            elif UNUSED_RESULT_RE.match(msg_s):
                decl = lookup_decl_at_line(root / rel_path, lineno, exact_header_line=False)
                if (rel_path, decl) in FROZEN_UNUSED_RESULT_ALLOWLIST:
                    unused_count += 1
                else:
                    errors.append(f"unlisted unused-variable warning: {line}")
            elif LONG_LINE_RE.match(msg_s):
                spec = LONG_LINE_ALLOWLIST.get(rel_path)
                src_line = get_source_line(root / rel_path, lineno)
                if spec is not None and spec[1] in src_line:
                    long_line_counts[rel_path] = long_line_counts.get(rel_path, 0) + 1
                    if long_line_counts[rel_path] > spec[0]:
                        errors.append(
                            f"too many allowlisted longLine warnings in {rel_path}: {line}"
                        )
                else:
                    errors.append(f"unlisted longLine warning: {line}")
            else:
                errors.append(f"disallowed warning: {line}")
            continue
        m2 = BARE_DIAG_RE.match(line)
        if m2:
            kind, _msg = m2.groups()
            errors.append(f"build {kind}: {line}")

    expected_sorries = len(KEPT_SORRY_ALLOWLIST)
    for entry in sorted(KEPT_SORRY_ALLOWLIST):
        hits = sorry_hits.get(entry, 0)
        if hits != 1:
            errors.append(
                f"kept sorry allowlist entry hit {hits} time(s) (expected 1): "
                f"{entry[0]}::{entry[1]}"
            )
    if sorry_count != expected_sorries:
        errors.append(
            f"sorry warning count is {sorry_count}, expected {expected_sorries}"
        )

    return errors, sorry_count, unused_count, sum(long_line_counts.values())


# ---------------------------------------------------------------------------
# Layer 1 (Deciding Authority): `warn.sorry` source ban + raw-name `sorryAx` walk
# ---------------------------------------------------------------------------

def discover_handwritten_files(root: Path):
    formal_dir = root / "formal"
    files = []
    for p in sorted((formal_dir / "Keystore2Verify").rglob("*.lean")):
        rel = p.relative_to(formal_dir)
        if rel.parts[:2] == ("Keystore2Verify", "Extraction"):
            continue
        files.append(p)
    return files


def discover_handwritten_modules(root: Path):
    formal_dir = root / "formal"
    mods = []
    for p in discover_handwritten_files(root):
        rel = p.relative_to(formal_dir)
        mods.append(".".join(rel.with_suffix("").parts))
    return mods


def check_warn_sorry_text(rel_path: str, text: str):
    """Return a list of violation messages if stripped Lean source sets `warn.sorry`."""
    clean = strip_lean_comments_keep_lines(text)
    hits = []
    for m in WARN_SORRY_RE.finditer(clean):
        line_no = clean.count("\n", 0, m.start()) + 1
        hits.append(f"{rel_path}:{line_no}: forbidden `warn.sorry` option in hand-written Lean file")
    return hits


def check_warn_sorry_in_files(root: Path, files=None):
    """Scan all hand-written `Keystore2Verify` Lean files (or `files`) for `warn.sorry`."""
    if files is None:
        files = discover_handwritten_files(root)
    violations = []
    for p in files:
        try:
            rel = str(p.relative_to(root))
        except ValueError:
            rel = str(p)
        violations.extend(check_warn_sorry_text(rel, p.read_text(encoding="utf-8")))
    return violations, len(files)


INTENT_TOKEN_RE = re.compile(r"[\w.'«»]*_intent\b")
INTENT_EXAMPLE_RE = re.compile(r"^example : [\w.«»]+_intent =(?:\s|$)")
INTENT_PRINT_RE = re.compile(r"^#print axioms [\w.«»]+_intent\s*$")


def check_intent_text(rel_path: str, text: str):
    """Source-level open-intent lint (comments and strings stripped).

    `Specs/OpenIntent/` may mention intents freely. In `Specs/Statements/` an `*_intent`
    appears only as the one name of an `example : <name>_intent = (...) := rfl` recall or of
    its `#print axioms <name>_intent` guard. No other file may mention one, so no theorem,
    recall, lemma or definition can take an intent as a hypothesis."""
    parts = Path(rel_path).parts
    if "OpenIntent" in parts:
        return []
    clean = strip_lean_comments_keep_lines(text)
    hits = []
    in_statements = "Statements" in parts
    for line_no, line in enumerate(clean.splitlines(), start=1):
        tokens = INTENT_TOKEN_RE.findall(line)
        if not tokens:
            continue
        allowed = (
            in_statements
            and len(tokens) == 1
            and (INTENT_EXAMPLE_RE.match(line) or INTENT_PRINT_RE.match(line))
        )
        if not allowed:
            hits.append(
                f"{rel_path}:{line_no}: `{tokens[0]}` is used outside Specs/OpenIntent/ "
                f"(only `example : <name>_intent = ...` and `#print axioms <name>_intent` "
                f"are allowed in Specs/Statements/)"
            )
    return hits


def check_intent_in_files(root: Path, files=None):
    if files is None:
        files = discover_handwritten_files(root)
    violations = []
    for p in files:
        try:
            rel = str(p.relative_to(root))
        except ValueError:
            rel = str(p)
        violations.extend(check_intent_text(rel, p.read_text(encoding="utf-8")))
    return violations, len(files)


# Trust base of the compiled environment: every axiom that a Keystore2Verify module declares.
EXTRACTION_MODULE = "Keystore2Verify.Extraction.Keystore2"
EXTRACTION_AXIOM_COUNT = 932  # 93 types and 839 functions or constants that end in `Result _`
BV_DECIDE_MODULE = "Keystore2Verify.Proofs.AuditLog.KeyOwner"
# The two reflection axioms that `bv_decide` generated in `key_owner_spec`, pinned by full name.
BV_DECIDE_AXIOMS = (
    "keystore2.audit_log.key_owner_spec._native.bv_decide.ax_1_13",
    "keystore2.audit_log.key_owner_spec._native.bv_decide.ax_1_18",
)
OPEN_INTENT_MODULE = "Keystore2Verify.Specs.OpenIntent"


def real_trust():
    return dict(
        ext_mod=EXTRACTION_MODULE,
        ext_count=EXTRACTION_AXIOM_COUNT,
        bv_mod=BV_DECIDE_MODULE,
        bv_names=list(BV_DECIDE_AXIOMS),
        intent_root=OPEN_INTENT_MODULE,
    )


GATE_LEAN_TEMPLATE = r"""
open Lean Elab Command Term Meta

run_cmd liftTermElabM do
  let env ← getEnv
  let keptList : List String := [@@KEPT@@]
  let extMod : Name := `@@EXTMOD@@
  let extExpected : Int := @@EXTCOUNT@@
  let bvMod : Name := `@@BVMOD@@
  let bvNames : List String := [@@BVNAMES@@]
  let intentRoot : Name := `@@INTENTROOT@@
  let resultName : Name := `Aeneas.Std.Result
  let standard : List Name := [`propext, `Classical.choice, `Quot.sound, `sorryAx]
  let mut errs : Array String := #[]
  -- Every constant of every project module (read from the module data, not by a scan of the
  -- whole environment).
  let mut proj : Array (Name × ConstantInfo × Name) := #[]
  for i in [0:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`Keystore2Verify).isPrefixOf mod do continue
    let md := env.header.moduleData[i]!
    for j in [0:md.constNames.size] do
      proj := proj.push (md.constNames[j]!, md.constants[j]!, mod)
  -- Walk 1: every axiom that a project module declares, and every open intent.
  let mut projAxioms : NameSet := {}
  let mut intentSet : NameSet := {}
  let mut extTotal : Nat := 0
  let mut extTypes : Nat := 0
  let mut extFuns : Nat := 0
  let mut bvSeen : List String := []
  for (n, ci, mod) in proj do
    if intentRoot.isPrefixOf mod then
      intentSet := intentSet.insert n
      -- An intent is a safe `def` of type `Prop` named `*_intent`. The only other declarations
      -- allowed are the theorems `<intent>._proof_<k>` that Lean extracts from a proof term
      -- inside the statement of an intent.
      let isAux := match n with
        | .str p s => s.startsWith "_proof_" && (match p with
            | .str _ s' => s'.endsWith "_intent"
            | _ => false)
        | _ => false
      let okShape := match ci with
        | .defnInfo d => d.safety == DefinitionSafety.safe && d.type == mkSort Level.zero
        | .thmInfo _ => isAux
        | _ => false
      let okName := isAux || (match n with
        | .str _ s => s.endsWith "_intent"
        | _ => false)
      unless okShape && okName do
        errs := errs.push s!"[FAIL] open-intent walk: `{n}` (module {mod}) must be a safe `def` of type `Prop` named `*_intent` (or a `_proof_<k>` theorem of one)"
    if let .axiomInfo ai := ci then
      projAxioms := projAxioms.insert n
      if bvNames.contains n.toString then
        bvSeen := n.toString :: bvSeen
        if mod != bvMod then
          errs := errs.push s!"[FAIL] axiom walk: pinned bv_decide axiom `{n}` is declared in {mod}, expected {bvMod}"
      else if mod != extMod then
        errs := errs.push s!"[FAIL] axiom walk: axiom `{n}` is declared in {mod}; every axiom must be declared in {extMod}"
      else
        extTotal := extTotal + 1
        let isP ← isProp ai.type
        let kind ← forallTelescope ai.type fun _ body => do
          match body.getAppFn with
          | .const c _ => pure (if c == resultName then (1 : Nat) else 0)
          | .sort l => pure (if l.normalize != Level.zero then (2 : Nat) else 0)
          | _ => pure 0
        if isP then
          errs := errs.push s!"[FAIL] axiom walk: `{n}` is a Prop axiom (its type is a proposition)"
        else if kind == 1 then
          extFuns := extFuns + 1
        else if kind == 2 then
          extTypes := extTypes + 1
        else
          errs := errs.push s!"[FAIL] axiom walk: axiom `{n}` is neither a type (`Sort u`, not `Prop`) nor a function or constant whose type ends in `Result _`"
  if extExpected ≥ 0 && extTotal != extExpected.toNat then
    errs := errs.push s!"[FAIL] axiom walk: found {extTotal} axioms in {extMod}, expected {extExpected}"
  let bvSorted := bvSeen.mergeSort (· < ·)
  let bvWanted := bvNames.mergeSort (· < ·)
  if bvSorted != bvWanted then
    errs := errs.push s!"[FAIL] axiom walk: pinned bv_decide axioms found [{String.intercalate ", " bvSorted}], expected [{String.intercalate ", " bvWanted}]"
  -- Walk 2: every hand-written declaration (public, private and generated auxiliary):
  -- `sorryAx`, axioms outside the standard three and the project axioms, and mentions of intents.
  let mut checkedCount : Nat := 0
  let mut foundList : List String := []
  let mut badAx : NameSet := {}
  let mut badAxUsers : List String := []
  for (n, ci, mod) in proj do
    if (`Keystore2Verify.Extraction).isPrefixOf mod then continue
    checkedCount := checkedCount + 1
    unless intentRoot.isPrefixOf mod do
      match n with
      | .str _ s =>
        if s.endsWith "_intent" then
          errs := errs.push s!"[FAIL] open-intent walk: `{n}` (module {mod}) is named `*_intent` but is not in {intentRoot}"
      | _ => pure ()
      let used := ci.getUsedConstantsAsSet
      for c in intentSet.toList do
        if used.contains c then
          errs := errs.push s!"[FAIL] open-intent walk: `{n}` (module {mod}) mentions the open intent `{c}`"
    let axs ← collectAxioms n
    if axs.contains ``sorryAx then
      foundList := n.toString :: foundList
    for a in axs do
      unless standard.contains a || projAxioms.contains a || badAx.contains a do
        badAx := badAx.insert a
        badAxUsers := s!"`{a}` (used by `{n}`)" :: badAxUsers
  unless badAxUsers.isEmpty do
    errs := errs.push s!"[FAIL] axiom walk: declarations depend on axioms that are neither standard nor declared in the project: {String.intercalate ", " badAxUsers.reverse}"
  let foundSorted := foundList.mergeSort (· < ·)
  let extra := foundSorted.filter (fun s => !keptList.contains s)
  let missing := keptList.filter (fun s => !foundSorted.contains s)
  if !extra.isEmpty || !missing.isEmpty then
    let extraStr := if extra.isEmpty then "(none)" else String.intercalate ", " extra
    let missingStr := if missing.isEmpty then "(none)" else String.intercalate ", " missing
    errs := errs.push s!"[FAIL] sorryAx axiom gate mismatch (checked {checkedCount} declarations, found {foundSorted.length} raw sorry-dependent, expected {keptList.length})\n  extra (in env, not in kept list): {extraStr}\n  missing (in kept list, not in env): {missingStr}"
  unless errs.isEmpty do
    throwError "{String.intercalate "\n" errs.toList}"
  logInfo m!"[OK] sorryAx axiom gate passed (checked {checkedCount} declarations across hand-written Keystore2Verify modules; exact raw-name match on {foundSorted.length} allowed declarations)"
  logInfo m!"[OK] axiom walk passed ({extTotal} axioms in {extMod}: {extTypes} types, {extFuns} functions or constants ending in `Result _`; {bvSorted.length} pinned bv_decide axioms; 0 other project axioms; 0 Prop axioms outside the pinned bv_decide ones; every declaration depends only on the standard axioms and these)"
  logInfo m!"[OK] open-intent walk passed ({intentSet.size} declarations in {intentRoot}: the safe `*_intent` defs of type `Prop` and the `_proof_<k>` theorems of their statements; none mentioned by any other declaration)"
"""


def build_sorry_axiom_checker_lean(modules, kept_raw_names, trust=None):
    """Generate the Lean source that walks every declaration in the hand-written
    `Keystore2Verify` modules (public, private, and generated auxiliaries) and every
    axiom of the compiled environment.  It computes `Lean.collectAxioms`, compares raw
    declaration names directly against `kept_raw_names` (no reduction by name spelling),
    checks the axioms against `trust`, and checks that no declaration mentions an
    `*_intent` of `Specs/OpenIntent/`."""
    trust = real_trust() if trust is None else trust
    lines = ["import Lean"]
    for mod in modules:
        lines.append(f"import {mod}")
    kept_lit = ", ".join(f'"{name}"' for name in sorted(kept_raw_names))
    bv_lit = ", ".join(f'"{name}"' for name in sorted(trust["bv_names"]))
    body = (
        GATE_LEAN_TEMPLATE
        .replace("@@KEPT@@", kept_lit)
        .replace("@@EXTMOD@@", trust["ext_mod"])
        .replace("@@EXTCOUNT@@", str(trust["ext_count"]))
        .replace("@@BVMOD@@", trust["bv_mod"])
        .replace("@@BVNAMES@@", bv_lit)
        .replace("@@INTENTROOT@@", trust["intent_root"])
    )
    return "\n".join(lines) + "\n" + body


def run_axiom_sorry_check(root: Path, modules, kept_names, extra_lean_path=None, trust=None):
    t0 = time.monotonic()
    lean_src = build_sorry_axiom_checker_lean(modules, kept_names, trust)
    with tempfile.TemporaryDirectory(prefix="k2-sorry-ax-") as td:
        driver = Path(td) / "CheckSorryAxioms.lean"
        driver.write_text(lean_src, encoding="utf-8")
        if extra_lean_path is not None:
            cmd = [
                "lake", "--quiet", "env", "bash", "-c",
                'LEAN_PATH="$1:$LEAN_PATH" exec lean "$2"',
                "_", str(extra_lean_path), str(driver),
            ]
        else:
            cmd = ["lake", "--quiet", "env", "lean", str(driver)]
        proc = subprocess.run(
            cmd,
            cwd=str(root),
            capture_output=True,
            text=True,
        )
    elapsed = time.monotonic() - t0
    output = (proc.stdout + proc.stderr).strip()
    return proc.returncode, output, elapsed


def run_log_self_tests() -> tuple:
    """Layer-2 self-test: with an empty kept list the log gate demands zero `sorry`
    warnings. Covers DECL_START_RE, comment stripping, exact header-line matching, a single
    leak, and a leak right after a proved declaration."""
    failures = []
    cases = []

    def case(label, ok, detail=""):
        cases.append(label)
        if not ok:
            failures.append(f"log/{label}: {detail}")

    case("allowlist_is_empty", not KEPT_SORRY_ALLOWLIST and not KEPT_SORRY_RAW_NAMES,
         f"kept sorry list must be empty, got {sorted(KEPT_SORRY_ALLOWLIST)}")

    with tempfile.TemporaryDirectory(prefix="k2-check-lint-selftest-") as td:
        root = Path(td)
        rel = "formal/Keystore2Verify/Proofs/Database/BootTime.lean"
        ns = "Keystore2Verify.Database"
        head = [f"namespace {ns}", "theorem boot_time_now_clock : True := trivial"]
        tail = [f"end {ns}"]
        (root / rel).parent.mkdir(parents=True, exist_ok=True)

        def write(extra_lines):
            lines = head + extra_lines + tail
            (root / rel).write_text("\n".join(lines) + "\n", encoding="utf-8")
            return len(head) + 1  # 1-based line of the first extra line

        def warn(lineno):
            return f"warning: {rel}:{lineno}:8: declaration uses `sorry`"

        # 1. Empty baseline: no warning at all -> must pass.
        write([])
        errs, sc, _, _ = check_log_text(root, "")
        case("empty_baseline", not errs and sc == 0, f"expected pass, got errs={errs}, sc={sc}")

        # 2. A leak of every declaration kind -> must fail naming the leaking declaration
        #    and not the proved declaration right before it.
        for label, extra_decl, expected_name in [
            ("single_leak", "theorem extra_after_proved : True := by sorry",
             f"{ns}.extra_after_proved"),
            ("attributed_leak", "@[local step] private theorem extra_after_proved : True := by sorry",
             f"{ns}.extra_after_proved"),
            ("multi_attr_leak", "@[simp] @[local step] theorem multi_attr_extra : True := by sorry",
             f"{ns}.multi_attr_extra"),
            ("public_leak", "public theorem public_extra : True := by sorry", f"{ns}.public_extra"),
            ("meta_leak", "meta def meta_extra : Nat := sorry", f"{ns}.meta_extra"),
            ("comment_split_leak", "theorem/- auxiliary -/extra_after_proved : True := by sorry",
             f"{ns}.extra_after_proved"),
            ("nonrec_leak", "nonrec theorem nonrec_extra : True := by sorry", f"{ns}.nonrec_extra"),
            ("structure_leak", "structure ExtraStruct where x : Nat := sorry", f"{ns}.ExtraStruct"),
            ("class_leak", "class ExtraClass where p : Prop := sorry", f"{ns}.ExtraClass"),
            ("opaque_leak", "opaque extraOpaque : Nat := sorry", f"{ns}.extraOpaque"),
            ("axiom_leak", "axiom extraAxiom : False", f"{ns}.extraAxiom"),
            ("unrecognized_header_leak", "unknown_decl_kw sneaky_extra : True := by sorry",
             "<unresolved>"),
        ]:
            lineno = write([extra_decl])
            errs, sc, _, _ = check_log_text(root, warn(lineno))
            case(
                label,
                bool(errs) and sc == 1
                and any("unlisted sorry warning" in e and expected_name in e for e in errs)
                and any("sorry warning count is 1, expected 0" in e for e in errs)
                and not any("boot_time_now_clock" in e for e in errs),
                f"expected failure naming `{expected_name}`, got errs={errs}, sc={sc}",
            )

        # 3. Two leaks -> one error per leak.
        lineno = write(["theorem leak_one : True := by sorry", "theorem leak_two : True := by sorry"])
        errs, sc, _, _ = check_log_text(root, "\n".join([warn(lineno), warn(lineno + 1)]))
        case("two_leaks",
             sc == 2 and any(f"{ns}.leak_one" in e for e in errs) and any(f"{ns}.leak_two" in e for e in errs),
             f"expected both leaks named, got errs={errs}, sc={sc}")

        # 4. Any other warning is still disallowed.
        lineno = write([])
        errs, _, _, _ = check_log_text(root, f"warning: {rel}:{lineno}:8: unused variable `x`")
        case("other_warning", any("disallowed warning" in e for e in errs),
             f"expected a disallowed warning, got {errs}")

        # 5. Any error is a failure.
        errs, _, _, _ = check_log_text(root, f"error: {rel}:{lineno}:8: unknown identifier")
        case("build_error", any("build error" in e for e in errs), f"expected a build error, got {errs}")

    # 6. Source-level open-intent lint.
    def hits(path, text):
        return check_intent_text(path, text)

    case("intent_hypothesis_in_proofs",
         len(hits("formal/Keystore2Verify/Proofs/A.lean",
                  "theorem t (h : foo_intent) : True := trivial\n")) == 1, "hypothesis not flagged")
    case("intent_hypothesis_in_statements_recall",
         len(hits("formal/Keystore2Verify/Specs/Statements/A.lean",
                  "recall t (h : foo_intent) : True\n")) == 1, "recall hypothesis not flagged")
    case("intent_in_defs",
         len(hits("formal/Keystore2Verify/Specs/Defs/A.lean", "def Assump := foo_intent\n")) == 1,
         "definition alias not flagged")
    case("intent_example_allowed",
         not hits("formal/Keystore2Verify/Specs/Statements/A.lean",
                  "set_option linter.unusedVariables false in\n"
                  "example : Keystore2Verify.A.foo_intent =\n    (∀ n : Nat, n = n) := rfl\n"
                  "#print axioms foo_intent\n"
                  "/-- info: 'Keystore2Verify.A.foo_intent' depends on axioms: [] -/\n"),
         "recall form flagged")
    case("intent_example_with_second_intent",
         len(hits("formal/Keystore2Verify/Specs/Statements/A.lean",
                  "example : foo_intent = (bar_intent → True) := rfl\n")) == 1,
         "second intent in a recall not flagged")
    case("intent_in_comments_and_strings_allowed",
         not hits("formal/Keystore2Verify/Proofs/A.lean",
                  "-- foo_intent\n/- foo_intent -/\ndef s := \"foo_intent\"\n"),
         "comment or string flagged")
    case("intent_open_intent_module_allowed",
         not hits("formal/Keystore2Verify/Specs/OpenIntent/A.lean",
                  "def foo_intent : Prop := bar_intent\n"), "OpenIntent file flagged")
    return failures, cases


def compile_scratch_module(root: Path, td: Path, mod_name: str, src: str):
    parts = mod_name.split(".")
    lean_file = td.joinpath(*parts[:-1], parts[-1] + ".lean")
    olean_file = td.joinpath(*parts[:-1], parts[-1] + ".olean")
    lean_file.parent.mkdir(parents=True, exist_ok=True)
    lean_file.write_text(src, encoding="utf-8")
    proc = subprocess.run(
        [
            "lake", "--quiet", "env", "bash", "-c",
            'LEAN_PATH="$1:$LEAN_PATH" exec lean -R "$1" -o "$2" "$3"',
            "_", str(td), str(olean_file), str(lean_file),
        ],
        cwd=str(root),
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"failed to compile scratch module {mod_name} (rc={proc.returncode}):\n{proc.stdout}{proc.stderr}"
        )
    return (proc.stdout + proc.stderr).strip()


def scratch_trust(ext_mod="Keystore2Verify.SelfTest.FakeExtraction", ext_count=-1,
                  bv_mod="Keystore2Verify.SelfTest.FakeBv", bv_names=()):
    """Trust-base configuration of the scratch self-test modules."""
    return dict(ext_mod=ext_mod, ext_count=ext_count, bv_mod=bv_mod,
                bv_names=list(bv_names), intent_root=OPEN_INTENT_MODULE)


RESULT_PRELUDE = (
    "universe u\n"
    "namespace Aeneas.Std\n"
    "inductive Result (α : Type u) where\n"
    "  | ok (v : α)\n"
    "  | fail\n"
    "  | div\n"
    "end Aeneas.Std\n"
    "open Aeneas.Std\n"
)

FAKE_EXTRACTION_OK = RESULT_PRELUDE + (
    "axiom ext_t : Type\n"
    "axiom ext_t2.{v} (α : Type v) : Type v\n"
    "axiom ext_sort.{v} : Sort v\n"
    "axiom ext_f1 (n : Nat) : Result Nat\n"
    "axiom ext_f2 (n : Nat) (v : Fin n → Nat) : Result (Fin (n + 1))\n"
    "axiom ext_f3 : Nat → Nat → Result Unit\n"
    "axiom ext_f4 {α : Type} [Inhabited α] (a : α) : Result α\n"
    "axiom ext_c : Result Nat\n"
)


def run_axiom_self_tests(root: Path) -> tuple:
    """Layer-1 compiled self-tests: the `sorryAx` gate with an empty kept list, the axiom walk
    and the open-intent walk."""
    failures = []
    details = []
    with tempfile.TemporaryDirectory(prefix="k2-ax-selftest-") as td_s:
        td = Path(td_s)

        def scratch(name, src):
            mod = f"Keystore2Verify.SelfTest.{name}"
            return mod, compile_scratch_module(root, td, mod, src)

        def gate(label, mods, trust=None, kept=()):
            trust = scratch_trust() if trust is None else trust
            rc, out, dt = run_axiom_sorry_check(
                root, mods, list(kept), extra_lean_path=td, trust=trust
            )
            details.append(f"  [scratch/{label}] rc={rc} ({dt:.2f}s): {out}")
            return rc, out

        def expect_pass(label, rc, out, needles=()):
            if rc != 0 or any(n not in out for n in needles):
                failures.append(f"ax/{label}: expected PASS containing {list(needles)}, got rc={rc}: {out}")

        def expect_fail(label, rc, out, needles):
            if rc == 0 or any(n not in out for n in needles):
                failures.append(f"ax/{label}: expected FAIL naming {list(needles)}, got rc={rc}: {out}")

        db = "module\nnamespace Keystore2Verify.Database\n"
        db_end = "end Keystore2Verify.Database\n"
        proved = "public theorem boot_time_now_clock : True := trivial\n"

        # Case 1: no `sorry`, empty kept list -> must PASS all three walks.
        m1, _ = scratch("Baseline", db + proved + db_end)
        rc, out = gate("baseline", [m1])
        expect_pass("baseline", rc, out,
                    ["sorryAx axiom gate passed", "axiom walk passed", "open-intent walk passed"])

        # Case 2: a single `public theorem` with `sorry` -> must FAIL naming it.
        m2, _ = scratch("SingleLeak", db + proved + "public theorem leaked : True := by sorry\n" + db_end)
        rc, out = gate("single_leak", [m2])
        expect_fail("single_leak", rc, out, ["Keystore2Verify.Database.leaked"])
        if "boot_time_now_clock" in out:
            failures.append(f"ax/single_leak: the proved declaration was reported: {out}")

        # Case 3: two leaks, one written with a comment between keyword and name -> must FAIL
        #         naming both.
        m3, _ = scratch(
            "TwoLeaks",
            db + proved + "public theorem leaked : True := by sorry\n"
            "public theorem/- auxiliary -/extra_after_proved : True := by sorry\n" + db_end,
        )
        rc, out = gate("two_leaks_comment_split", [m3])
        expect_fail("two_leaks_comment_split", rc, out,
                    ["Keystore2Verify.Database.leaked", "Keystore2Verify.Database.extra_after_proved"])

        # Case 4: suppressed sorry warning (`set_option warn.sorry false`) + private helper
        #         -> must FAIL (the compile prints no warning, the environment walk finds both).
        m4, warn_out = scratch(
            "SuppressedAndPrivate",
            db + proved + "set_option warn.sorry false in\n"
            "public theorem suppressed_sorry : True := by sorry\n"
            "private theorem priv_sorry_helper : True := by sorry\n" + db_end,
        )
        rc, out = gate("suppressed_and_private", [m4])
        details.append(f"  [scratch/suppressed_and_private] compile_warns={warn_out.count('sorry')}")
        expect_fail("suppressed_and_private", rc, out,
                    ["Keystore2Verify.Database.suppressed_sorry", "priv_sorry_helper"])

        # Case 5: a kept list that names a declaration without `sorry` -> must FAIL as missing.
        rc, out = gate("kept_name_missing", [m1], kept=["Keystore2Verify.Database.boot_time_now_clock"])
        expect_fail("kept_name_missing", rc, out,
                    ["missing (in kept list, not in env): Keystore2Verify.Database.boot_time_now_clock"])

        # Case 5b: suppressed child theorem named like a generated auxiliary of a proved
        #          declaration (`boot_time_now_clock.proof_37`) -> must FAIL in BOTH the
        #          raw-name axiom gate (printing its full name) AND the `warn.sorry` scan.
        m5b = "Keystore2Verify.SelfTest.SuppressedChildAuxName"
        warn_m5b = compile_scratch_module(
            root, td, m5b,
            db + proved + "set_option warn.sorry false in\n"
            "public theorem boot_time_now_clock.proof_37 : False := by sorry\n" + db_end,
        )
        m5b_file = td.joinpath("Keystore2Verify", "SelfTest", "SuppressedChildAuxName.lean")
        ws_m5b, _ = check_warn_sorry_in_files(td, [m5b_file])
        rc, out = gate("suppressed_child_proof_37", [m5b])
        details.append(
            f"  [scratch/suppressed_child_proof_37] compile_warns={warn_m5b.count('sorry')}, "
            f"warn_sorry_hits={ws_m5b}"
        )
        if (
            rc == 0
            or "Keystore2Verify.Database.boot_time_now_clock.proof_37" not in out
            or not ws_m5b
            or "SuppressedChildAuxName.lean:4:" not in ws_m5b[0]
        ):
            failures.append(
                f"ax/suppressed_child_proof_37: expected FAIL naming boot_time_now_clock.proof_37 "
                f"and warn.sorry at line 4, got rc={rc}, ws={ws_m5b}, out={out}"
            )

        # Case 5c: ordinary consumer of the suppressed child -> the raw-name axiom gate must
        #          FAIL reporting BOTH the child and its consumer.
        m5c, _ = scratch(
            "SuppressedChildConsumer",
            db + proved + "set_option warn.sorry false in\n"
            "public theorem boot_time_now_clock.proof_37 : False := by sorry\n"
            "public theorem consumer_of_child : False := boot_time_now_clock.proof_37\n" + db_end,
        )
        rc, out = gate("suppressed_child_consumer", [m5c])
        expect_fail("suppressed_child_consumer", rc, out,
                    ["Keystore2Verify.Database.boot_time_now_clock.proof_37",
                     "Keystore2Verify.Database.consumer_of_child"])

        # Case 5d: suppressed anonymous `example : False := by sorry` -> leaves no constant in
        #          the `.olean`, so the `warn.sorry` source gate must catch it (printing file
        #          and line) while comments/strings mentioning `warn.sorry` do NOT false-positive.
        m5d = "Keystore2Verify.SelfTest.SuppressedExample"
        warn_m5d = compile_scratch_module(
            root, td, m5d,
            db + proved + "set_option warn.sorry false in\nexample : False := by sorry\n" + db_end,
        )
        m5d_file = td.joinpath("Keystore2Verify", "SelfTest", "SuppressedExample.lean")
        ws_m5d, _ = check_warn_sorry_in_files(td, [m5d_file])
        ws_split = check_warn_sorry_text(
            "split.lean",
            "-- set_option warn.sorry false\n"
            "/- set_option warn.sorry false -/\n"
            'def s := "set_option warn.sorry false"\n'
            "set_option /- hide -/ warn.sorry false in\n"
            "example : False := by sorry\n",
        )
        ws_guil = check_warn_sorry_text(
            "guil.lean",
            "set_option «warn».«sorry» false in\nexample : False := by sorry\n",
        )
        ws_interp = check_warn_sorry_text(
            "interp.lean",
            'example : String := s!"{set_option warn.sorry false in (sorry : Nat)}"\n',
        )
        details.append(
            f"  [scratch/suppressed_example] compile_warns={warn_m5d.count('sorry')}, "
            f"warn_sorry_hits={ws_m5d}, split_hits={ws_split}, guil_hits={ws_guil}, interp_hits={ws_interp}"
        )
        if (
            not ws_m5d
            or "SuppressedExample.lean:4:" not in ws_m5d[0]
            or "warn.sorry" not in ws_m5d[0]
            or len(ws_split) != 1
            or "split.lean:4:" not in ws_split[0]
            or len(ws_guil) != 1
            or "guil.lean:1:" not in ws_guil[0]
            or len(ws_interp) != 1
            or "interp.lean:1:" not in ws_interp[0]
        ):
            failures.append(
                f"ax/suppressed_example: expected warn.sorry source failures on exact lines "
                f"(and none on comments/strings), got ws_m5d={ws_m5d}, ws_split={ws_split}, "
                f"ws_guil={ws_guil}, ws_interp={ws_interp}"
            )

        # Case 7: the axiom walk. A fake extraction module with types, universe-polymorphic
        #         types, dependent binders, an instance binder and a constant -> must PASS.
        fake_ext, _ = scratch("FakeExtraction", FAKE_EXTRACTION_OK)
        rc, out = gate("axiom_walk_ok", [fake_ext])
        expect_pass("axiom_walk_ok", rc, out,
                    ["axiom walk passed (8 axioms", "3 types, 5 functions or constants"])
        rc, out = gate("axiom_walk_count_pin", [fake_ext], scratch_trust(ext_count=9))
        expect_fail("axiom_walk_count_pin", rc, out, ["found 8 axioms", "expected 9"])
        rc, out = gate("axiom_walk_count_pin_ok", [fake_ext], scratch_trust(ext_count=8))
        expect_pass("axiom_walk_count_pin_ok", rc, out, ["axiom walk passed"])

        # A Prop axiom in the extraction module, a function that does not end in `Result _`,
        # a predicate, and a bare `Prop` -> each must FAIL naming the axiom.
        for label, ax_src, needle in [
            ("prop_axiom", "axiom bad_prop : (1 : Nat) = 2\n", "`bad_prop` is a Prop axiom"),
            ("nat_function", "axiom bad_fn (n : Nat) : Nat\n", "axiom `bad_fn` is neither"),
            ("predicate", "axiom bad_pred : Nat → Prop\n", "axiom `bad_pred` is neither"),
            ("bare_prop", "axiom bad_sort : Prop\n", "axiom `bad_sort` is neither"),
            ("dependent_nat_function", "axiom bad_dep (n : Nat) : Fin n → Nat\n",
             "axiom `bad_dep` is neither"),
        ]:
            mname = "Walk" + "".join(w.capitalize() for w in label.split("_"))
            mod, _ = scratch(mname, RESULT_PRELUDE + ax_src)
            rc, out = gate(f"axiom_walk_{label}", [mod], scratch_trust(ext_mod=mod))
            expect_fail(f"axiom_walk_{label}", rc, out, [needle])

        # An axiom (even of type `Type`) outside the extraction module -> must FAIL.
        mod_out, _ = scratch("OutsideAxiom", "axiom outside_type : Type\n")
        rc, out = gate("axiom_outside_extraction", [mod_out])
        expect_fail("axiom_outside_extraction", rc, out,
                    ["axiom `outside_type` is declared in Keystore2Verify.SelfTest.OutsideAxiom"])

        # `native_decide` adds an axiom outside the extraction module -> must FAIL.
        mod_nd, _ = scratch("NativeDecide", "theorem uses_native : (10 : Nat) + 10 = 20 := by native_decide\n")
        rc, out = gate("axiom_native_decide", [mod_nd])
        expect_fail("axiom_native_decide", rc, out, ["declared in Keystore2Verify.SelfTest.NativeDecide"])

        # The pinned `bv_decide` axioms: a pinned name in the pinned module passes; the same
        # name in another module, an unpinned sibling, and a missing pinned name all fail.
        bv_name = "pinned._native.bv_decide.ax_1_1"
        mod_bv, _ = scratch("FakeBv", f"axiom {bv_name} : (1 : Nat) = 1\n")
        rc, out = gate("bv_pinned_ok", [mod_bv], scratch_trust(bv_names=[bv_name]))
        expect_pass("bv_pinned_ok", rc, out, ["1 pinned bv_decide axioms"])
        rc, out = gate("bv_pinned_wrong_module", [mod_bv],
                       scratch_trust(bv_mod="Keystore2Verify.SelfTest.Elsewhere", bv_names=[bv_name]))
        expect_fail("bv_pinned_wrong_module", rc, out, ["is declared in Keystore2Verify.SelfTest.FakeBv, expected"])
        rc, out = gate("bv_unpinned", [mod_bv], scratch_trust())
        expect_fail("bv_unpinned", rc, out, [f"axiom `{bv_name}` is declared in Keystore2Verify.SelfTest.FakeBv"])
        rc, out = gate("bv_pinned_missing", [m1], scratch_trust(bv_names=[bv_name]))
        expect_fail("bv_pinned_missing", rc, out, ["pinned bv_decide axioms found []"])

        # Case 8: the open-intent walk.
        intent_mod = "Keystore2Verify.Specs.OpenIntent.SelfTestGood"
        compile_scratch_module(root, td, intent_mod, "def good_intent : Prop := ∀ n : Nat, n + 0 = n\n")
        mod_i, _ = scratch("UnrelatedTheorem", "theorem fine : True := trivial\n")
        rc, out = gate("intent_clean", [intent_mod, mod_i])
        expect_pass("intent_clean", rc, out, ["open-intent walk passed (1 declarations"])
        aux_mod = "Keystore2Verify.Specs.OpenIntent.SelfTestAux"
        compile_scratch_module(
            root, td, aux_mod,
            "def aux_intent : Prop := ((by decide : (2 : Nat) < 3) = (by decide : (2 : Nat) < 3))\n",
        )
        rc, out = gate("intent_aux_proof", [aux_mod])
        expect_pass("intent_aux_proof", rc, out, ["open-intent walk passed"])
        aux_bad = "Keystore2Verify.Specs.OpenIntent.SelfTestAuxBad"
        compile_scratch_module(root, td, aux_bad, "theorem sneaky._proof_1 : True := trivial\n")
        rc, out = gate("intent_aux_bad", [aux_bad])
        expect_fail("intent_aux_bad", rc, out, ["`sneaky._proof_1`", "must be a safe `def`"])
        mod_h, _ = scratch(
            "TakesIntent",
            f"import {intent_mod}\ntheorem takes_good (h : good_intent) : True := trivial\n",
        )
        rc, out = gate("intent_hypothesis", [mod_h])
        expect_fail("intent_hypothesis", rc, out,
                    ["`takes_good` (module Keystore2Verify.SelfTest.TakesIntent) mentions the open intent `good_intent`"])
        mod_a, _ = scratch(
            "AliasIntent",
            f"import {intent_mod}\nabbrev Alias : Prop := good_intent\n"
            "theorem takes_alias (h : Alias) : True := trivial\n",
        )
        rc, out = gate("intent_alias", [mod_a])
        expect_fail("intent_alias", rc, out, ["`Alias` (module Keystore2Verify.SelfTest.AliasIntent) mentions the open intent"])
        mod_s, _ = scratch("SneakyName", "def sneaky_intent : Prop := True\n")
        rc, out = gate("intent_outside_module", [mod_s])
        expect_fail("intent_outside_module", rc, out, ["`sneaky_intent`", "is named `*_intent` but is not in"])
        for label, src, needle in [
            ("theorem", "theorem proved_intent : True := trivial\n", "`proved_intent`"),
            ("not_prop", "def not_prop_intent : Nat := 0\n", "`not_prop_intent`"),
            ("bad_name", "def plain_name : Prop := True\n", "`plain_name`"),
            ("axiom", "axiom open_axiom_intent : Prop\n", "`open_axiom_intent`"),
        ]:
            mod_b = f"Keystore2Verify.Specs.OpenIntent.SelfTestBad{label.capitalize()}"
            compile_scratch_module(root, td, mod_b, src)
            rc, out = gate(f"intent_bad_{label}", [mod_b])
            expect_fail(f"intent_bad_{label}", rc, out, [needle, "must be"] if label != "axiom" else [needle])

        # Case 6: Full built package negative tests (when built `.olean`s exist).
        built_marker = root / ".lake/build/lib/lean/Keystore2Verify/Proofs/Database/BootTime.olean"
        if built_marker.is_file():
            all_mods = discover_handwritten_modules(root)

            # 6a. Real package + scratch module with an extra `public theorem` sorry -> must FAIL.
            # Link built Keystore2Verify subdirs into an overlay root so Lean resolves both
            # built Keystore2Verify.* modules and Keystore2Verify.SelfTest.* from one root.
            overlay = td / "pkg_overlay"
            overlay_k2 = overlay / "Keystore2Verify"
            overlay_k2.mkdir(parents=True, exist_ok=True)
            built_k2 = root / ".lake/build/lib/lean/Keystore2Verify"
            for child in built_k2.iterdir():
                (overlay_k2 / child.name).symlink_to(child)
            m6 = "Keystore2Verify.SelfTest.PkgExtraPublic"
            compile_scratch_module(
                root, overlay, m6,
                "module\nnamespace Keystore2Verify.SelfTest\n"
                "public theorem extra_after_kept : True := by sorry\n"
                "end Keystore2Verify.SelfTest\n",
            )
            rc, out, dt = run_axiom_sorry_check(
                root, all_mods + [m6], KEPT_SORRY_RAW_NAMES, extra_lean_path=overlay
            )
            details.append(f"  [pkg/extra_public_module] rc={rc} ({dt:.2f}s): {out}")
            if rc == 0 or "Keystore2Verify.SelfTest.extra_after_kept" not in out:
                failures.append(
                    f"ax/pkg_extra_public_module: expected FAIL naming extra_after_kept, got rc={rc}: {out}"
                )

            # 6b. Real package with the extraction count off by one and one pinned `bv_decide`
            #     axiom unpinned -> must FAIL naming both.
            bad = real_trust()
            bad["ext_count"] = EXTRACTION_AXIOM_COUNT - 1
            bad["bv_names"] = bad["bv_names"][1:]
            rc, out, dt = run_axiom_sorry_check(root, all_mods, KEPT_SORRY_RAW_NAMES, trust=bad)
            details.append(f"  [pkg/trust_pins_mutated] rc={rc} ({dt:.2f}s): {out}")
            if (
                rc == 0
                or f"expected {EXTRACTION_AXIOM_COUNT - 1}" not in out
                or f"axiom `{BV_DECIDE_AXIOMS[0]}` is declared in {BV_DECIDE_MODULE}" not in out
            ):
                failures.append(
                    f"ax/pkg_trust_pins_mutated: expected FAIL on the count and the unpinned "
                    f"bv_decide axiom, got rc={rc}: {out}"
                )

            # 6c. Real package `warn.sorry` source scan and open-intent source scan -> must
            #     PASS (0 hits).
            ws_pkg, ws_count = check_warn_sorry_in_files(root)
            details.append(f"  [pkg/warn_sorry_clean] checked={ws_count}, hits={len(ws_pkg)}")
            if ws_pkg:
                failures.append(f"ax/pkg_warn_sorry_clean: unexpected warn.sorry hits: {ws_pkg}")
            in_pkg, in_count = check_intent_in_files(root)
            details.append(f"  [pkg/intent_source_clean] checked={in_count}, hits={len(in_pkg)}")
            if in_pkg:
                failures.append(f"ax/pkg_intent_source_clean: unexpected intent uses: {in_pkg}")

    return failures, details


if mode == "self-test":
    log_failures, log_cases = run_log_self_tests()
    ax_failures, ax_details = run_axiom_self_tests(repo_root)
    print("Compiled axiom-gate self-test results:")
    for line in ax_details:
        print(line)
    all_failures = log_failures + ax_failures
    if all_failures:
        print(f"[FAIL] check-lint.sh self-test ({len(all_failures)} failure(s)):", file=sys.stderr)
        for f in all_failures:
            print(f"  - {f}", file=sys.stderr)
        sys.exit(1)
    print(
        f"[OK] check-lint.sh self-test passed "
        f"({len(log_cases)} log-gate and source-gate cases + {len(ax_details)} compiled gate cases)."
    )
    sys.exit(0)

if mode == "axiom-check":
    ws_violations, ws_checked = check_warn_sorry_in_files(repo_root)
    if ws_violations:
        print(
            f"[FAIL] warn.sorry source check found {len(ws_violations)} violation(s) "
            f"across {ws_checked} hand-written Keystore2Verify files:",
            file=sys.stderr,
        )
        for v in ws_violations:
            print(f"  - {v}", file=sys.stderr)
        sys.exit(1)
    print(
        f"[OK] warn.sorry source check passed "
        f"(checked {ws_checked} hand-written Keystore2Verify files; 0 hits)"
    )
    in_violations, in_checked = check_intent_in_files(repo_root)
    if in_violations:
        print(
            f"[FAIL] open-intent source check found {len(in_violations)} violation(s) "
            f"across {in_checked} hand-written Keystore2Verify files:",
            file=sys.stderr,
        )
        for v in in_violations:
            print(f"  - {v}", file=sys.stderr)
        sys.exit(1)
    print(
        f"[OK] open-intent source check passed "
        f"(checked {in_checked} hand-written Keystore2Verify files; no use outside Specs/OpenIntent/ "
        f"except `example : <name>_intent = ...` recalls and their guards)"
    )
    mods = discover_handwritten_modules(repo_root)
    rc, out, elapsed = run_axiom_sorry_check(repo_root, mods, KEPT_SORRY_RAW_NAMES)
    if out:
        stream = sys.stdout if rc == 0 else sys.stderr
        print(out, file=stream)
    print(f"sorryAx, axiom and open-intent walks wall time: {elapsed:.2f}s (modules={len(mods)})")
    sys.exit(rc)

log_text = log_path.read_text(encoding="utf-8", errors="replace")
errors, sorry_count, unused_count, long_line_total = check_log_text(repo_root, log_text)

if errors:
    print(
        f"[FAIL] lake build diagnostics: {len(errors)} disallowed issue(s) "
        f"(allowlisted: sorry={sorry_count}, unusedVariables={unused_count}, longLine={long_line_total})",
        file=sys.stderr,
    )
    for err in errors[:30]:
        print(f"  - {err}", file=sys.stderr)
    if len(errors) > 30:
        print(f"  ... and {len(errors) - 30} more", file=sys.stderr)
    sys.exit(1)

print(
    f"[OK] lake build diagnostics clean "
    f"(0 errors, 0 disallowed warnings; allowlisted: "
    f"sorry={sorry_count}, unusedVariables={unused_count}, longLine={long_line_total})"
)
PY
}

if [[ "$SELF_TEST" -eq 1 ]]; then
  run_python_gate self-test
  exit 0
fi

if [[ -n "$CHECK_LOG" ]]; then
  echo "=== [1/3] Checking build log ($CHECK_LOG) ==="
  run_python_gate check "$CHECK_LOG"
  echo "=== [2/3] Skipping axiom-based sorry check (--check-log) ==="
  echo "=== [3/3] Skipping runLinter (--check-log) ==="
  exit 0
fi

if [[ "$NO_BUILD" -eq 0 ]]; then
  echo "=== [1/3] Running lake build ==="
  if [[ -n "$BUILD_LOG" ]]; then
    LOG_TARGET="$BUILD_LOG"
  else
    TMP_LOG="$(mktemp "${TMPDIR:-/tmp}/k2-check-lint.XXXXXX")"
    LOG_TARGET="$TMP_LOG"
  fi
  BUILD_RC=0
  set +e
  (
    cd "$REPO_ROOT"
    LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}" lake build
  ) >"$LOG_TARGET" 2>&1
  BUILD_RC=$?
  set -e
  if [[ "$BUILD_RC" -ne 0 ]]; then
    echo "[FAIL] lake build exited with code $BUILD_RC" >&2
    tail -n 40 "$LOG_TARGET" >&2 || true
    exit "$BUILD_RC"
  fi
  run_python_gate check "$LOG_TARGET"
else
  echo "=== [1/3] Skipping lake build (--no-build) ==="
fi

echo "=== [2/3] Running axiom-based sorryAx gate over hand-written Keystore2Verify modules ==="
run_python_gate axiom-check

echo "=== [3/3] Running Batteries runLinter over Keystore2Verify.Specs.Statements.* ==="
STMT_MODS=()
while IFS= read -r f; do
  rel="${f#$REPO_ROOT/formal/}"
  mod="${rel%.lean}"
  mod="${mod//\//.}"
  STMT_MODS+=("$mod")
done < <(find "$REPO_ROOT/formal/Keystore2Verify/Specs/Statements" -maxdepth 1 -name '*.lean' -type f | sort)

if [[ "${#STMT_MODS[@]}" -eq 0 ]]; then
  echo "[FAIL] No statement modules found under formal/Keystore2Verify/Specs/Statements" >&2
  exit 1
fi

LAKE_BUILD_FLAGS=()
if [[ "$NO_BUILD" -eq 1 ]]; then
  LAKE_BUILD_FLAGS+=(--no-build)
fi

RUN_LINTER="$(cd "$REPO_ROOT" && lake --quiet "${LAKE_BUILD_FLAGS[@]}" query @batteries/runLinter)"
if [[ -z "$RUN_LINTER" || ! -x "$RUN_LINTER" ]]; then
  echo "[FAIL] Could not locate runLinter executable via lake query" >&2
  exit 1
fi

# Run one statement module per process from `formal/` so CWD-relative
# `scripts/nolints.json` resolves to `formal/scripts/nolints.json` and each
# process frees its loaded Lean environment on exit.
(
  cd "$REPO_ROOT"
  exec lake --quiet env bash -euo pipefail -c '
    run_linter="$1"
    formal_dir="$2"
    shift 2
    cd "$formal_dir"
    failures=0
    for mod in "$@"; do
      if ! "$run_linter" --no-build "$mod"; then
        failures=$((failures + 1))
      fi
    done
    if [[ "$failures" -gt 0 ]]; then
      echo "[FAIL] runLinter failed on $failures module(s)." >&2
      exit 1
    fi
  ' _ "$RUN_LINTER" "$REPO_ROOT/formal" "${STMT_MODS[@]}"
)
echo "[OK] runLinter passed across all ${#STMT_MODS[@]} statement modules."
