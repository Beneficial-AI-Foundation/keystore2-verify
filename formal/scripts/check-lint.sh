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
#        - 11 kept-sorry statements (by file and exact header declaration name;
#          every entry must be hit exactly once and total sorry count must equal 11),
#        -  4 frozen-signature `(result : Unit)` `linter.unusedVariables` warnings,
#        -  7 unbreakable >100-char Aeneas-identifier `linter.style.longLine` warnings.
#   3. Walks the compiled Lean environment of all hand-written `Keystore2Verify`
#      modules (Layer 1, deciding sorry gate), computes `Lean.collectAxioms` for
#      every declaration (public, private, and generated auxiliary declarations),
#      reduces compiler-generated internal auxiliaries to their user-written
#      declarations, and fails unless the set depending on `sorryAx` equals the
#      11 kept names exactly (printing both extra and missing differences).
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

# 11 kept-sorry statements (by file and declaration name).
KEPT_SORRY_ALLOWLIST = frozenset({
    (
        "formal/Keystore2Verify/Proofs/LegacyBlob/LoadSuperKey.lean",
        "Keystore2Verify.LegacyBlob.load_super_key_decrypt_err",
    ),
    (
        "formal/Keystore2Verify/Proofs/MetricsStore/RoundLogarithmic.lean",
        "Keystore2Verify.MetricsStore.round_logarithmic_high_bucket",
    ),
    (
        "formal/Keystore2Verify/Proofs/MetricsStore/InsertAtom.lean",
        "Keystore2Verify.MetricsStore.insert_atom_full_existing_ok",
    ),
    (
        "formal/Keystore2Verify/Proofs/MetricsStore/InsertAtom.lean",
        "Keystore2Verify.MetricsStore.insert_atom_full_existing_count_overflow",
    ),
    (
        "formal/Keystore2Verify/Proofs/MetricsStore/InsertAtom.lean",
        "Keystore2Verify.MetricsStore.insert_atom_full_overflow_existing_count_overflow",
    ),
    (
        "formal/Keystore2Verify/Proofs/DatabaseKeystoreDb/GetStorageStat.lean",
        "Keystore2Verify.DatabaseKeystoreDb.get_storage_stat_auth_token_large",
    ),
    (
        "formal/Keystore2Verify/Proofs/Enforcements/AuthInfoAfterFinish.lean",
        "Keystore2Verify.Enforcements.usage_count_commit_accounted",
    ),
    (
        "formal/Keystore2Verify/Proofs/Enforcements/AuthInfoAfterFinish.lean",
        "Keystore2Verify.Enforcements.after_finish_closure_used",
    ),
    (
        "formal/Keystore2Verify/Proofs/Database/BootTime.lean",
        "Keystore2Verify.Database.boot_time_now_clock",
    ),
    (
        "formal/Keystore2Verify/Proofs/Maintenance/GetAppUidsAffectedBySid.lean",
        "Keystore2Verify.Maintenance.get_app_uids_affected_by_sid_ok",
    ),
    (
        "formal/Keystore2Verify/Proofs/Maintenance/GetAppUidsAffectedBySid.lean",
        "Keystore2Verify.Maintenance.get_app_uids_closure_ok",
    ),
})

KEPT_SORRY_NAMES = sorted(decl for _, decl in KEPT_SORRY_ALLOWLIST)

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
            j = i + 1
            while j < n and text[j] != '"':
                if text[j] == "\\":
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
# Layer 1 (Deciding Authority): Axiom-based sorryAx environment walk in Lean
# ---------------------------------------------------------------------------

def discover_handwritten_modules(root: Path):
    formal_dir = root / "formal"
    mods = []
    for p in sorted((formal_dir / "Keystore2Verify").rglob("*.lean")):
        rel = p.relative_to(formal_dir)
        if rel.parts[:2] == ("Keystore2Verify", "Extraction"):
            continue
        mods.append(".".join(rel.with_suffix("").parts))
    return mods


def build_sorry_axiom_checker_lean(modules, kept_names):
    """Generate the Lean source that walks every declaration in the hand-written
    `Keystore2Verify` modules (public, private, and generated auxiliaries),
    computes `Lean.collectAxioms`, reduces compiler-generated internal auxiliaries
    to their user-written declarations, and fails unless the resulting set equals
    `kept_names` exactly."""
    lines = ["import Lean"]
    for mod in modules:
        lines.append(f"import {mod}")
    kept_lit = ", ".join(f'"{name}"' for name in sorted(kept_names))
    lines.append(f"""
open Lean Elab Command

private def reduceSorryDecl (env : Environment) (rawSorry : NameSet) (modIdx : ModuleIdx) (n : Name) : Name :=
  if isPrivateName n then
    let rec goPriv (cur : Name) : Name :=
      match cur with
      | .str p _ =>
        if isPrivateName p && cur.isInternalDetail && rawSorry.contains p && env.getModuleIdxFor? p == some modIdx then
          goPriv p
        else
          cur
      | _ => cur
    goPriv n
  else
    let rec goPub (cur : Name) : Name :=
      match cur with
      | .str p _ =>
        if cur.isInternalDetail && rawSorry.contains p && env.getModuleIdxFor? p == some modIdx then
          goPub p
        else
          cur
      | _ => cur
    goPub n

run_cmd do
  let env ← getEnv
  let keptList : List String := [{kept_lit}]
  let mut checkedCount : Nat := 0
  let mut rawHits : Array (Name × ModuleIdx) := #[]
  let mut rawSet : NameSet := {{}}
  for (n, _) in env.constants.map₁.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`Keystore2Verify).isPrefixOf mod do continue
    if (`Keystore2Verify.Extraction).isPrefixOf mod then continue
    checkedCount := checkedCount + 1
    let axs ← collectAxioms n
    if axs.contains ``sorryAx then
      rawHits := rawHits.push (n, idx)
      rawSet := rawSet.insert n
  let mut foundList : List String := []
  for (n, idx) in rawHits do
    let s := (reduceSorryDecl env rawSet idx n).toString
    unless foundList.contains s do
      foundList := s :: foundList
  let foundSorted := foundList.mergeSort (· < ·)
  let extra := foundSorted.filter (fun s => !keptList.contains s)
  let missing := keptList.filter (fun s => !foundSorted.contains s)
  if !extra.isEmpty || !missing.isEmpty then
    let extraStr := if extra.isEmpty then "(none)" else String.intercalate ", " extra
    let missingStr := if missing.isEmpty then "(none)" else String.intercalate ", " missing
    throwError m!"[FAIL] sorryAx axiom gate mismatch (checked {{checkedCount}} declarations, found {{foundSorted.length}} sorry-dependent, expected {{keptList.length}})\n  extra (in env, not in kept list): {{extraStr}}\n  missing (in kept list, not in env): {{missingStr}}"
  logInfo m!"[OK] sorryAx axiom gate passed (checked {{checkedCount}} declarations across hand-written Keystore2Verify modules; exact match on {{foundSorted.length}} kept declarations)"
""")
    return "\n".join(lines)


def run_axiom_sorry_check(root: Path, modules, kept_names, extra_lean_path=None):
    t0 = time.monotonic()
    lean_src = build_sorry_axiom_checker_lean(modules, kept_names)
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


def run_log_self_tests() -> list:
    """Layer-2 self-test: DECL_START_RE, comment stripping, exact header-line
    matching, and immediately-preceding kept-sorry swap checks."""
    failures = []
    with tempfile.TemporaryDirectory(prefix="k2-check-lint-selftest-") as td:
        root = Path(td)
        by_file = {}
        for rel_path, full_decl in sorted(KEPT_SORRY_ALLOWLIST):
            by_file.setdefault(rel_path, []).append(full_decl)

        base_lines = {}
        base_log_lines = []
        base_log_by_file = {}
        for rel_path, full_decls in sorted(by_file.items()):
            ns, _ = full_decls[0].rsplit(".", 1)
            lines = [f"namespace {ns}"]
            for fd in full_decls:
                short = fd.rsplit(".", 1)[1]
                decl_line = len(lines) + 1
                lines.append(f"theorem {short} : True := by sorry")
                warn_line = f"warning: {rel_path}:{decl_line}:8: declaration uses `sorry`"
                base_log_lines.append(warn_line)
                base_log_by_file.setdefault(rel_path, []).append(warn_line)
            lines.append(f"end {ns}")
            dst = root / rel_path
            dst.parent.mkdir(parents=True, exist_ok=True)
            dst.write_text("\n".join(lines) + "\n", encoding="utf-8")
            base_lines[rel_path] = (ns, lines)

        # 1. Exact baseline: all 11 kept entries hit once -> must pass.
        errs, sc, _, _ = check_log_text(root, "\n".join(base_log_lines))
        if errs or sc != len(KEPT_SORRY_ALLOWLIST):
            failures.append(f"log/baseline should pass, got errs={errs}, sc={sc}")

        # 2. Extra declarations immediately after a kept declaration -> must fail
        #    both when added (12 total) AND when swapping the immediately preceding
        #    kept declaration (boot_time_now_clock, count stays 11).
        target_file = "formal/Keystore2Verify/Proofs/Database/BootTime.lean"
        ns, orig_lines = base_lines[target_file]
        non_boot_log_lines = [l for l in base_log_lines if not l.startswith(f"warning: {target_file}:")]

        for label, extra_decl, expected_name in [
            (
                "attributed_after_kept",
                "@[local step] private theorem extra_after_kept : True := by sorry",
                f"{ns}.extra_after_kept",
            ),
            (
                "multi_attr_after_kept",
                "@[simp] @[local step] theorem multi_attr_extra : True := by sorry",
                f"{ns}.multi_attr_extra",
            ),
            (
                "public_after_kept",
                "public theorem public_after_kept : True := by sorry",
                f"{ns}.public_after_kept",
            ),
            (
                "meta_after_kept",
                "meta def meta_after_kept : Nat := sorry",
                f"{ns}.meta_after_kept",
            ),
            (
                "comment_split_after_kept",
                "theorem/- auxiliary -/extra_after_kept : True := by sorry",
                f"{ns}.extra_after_kept",
            ),
            (
                "nonrec_after_kept",
                "nonrec theorem nonrec_extra : True := by sorry",
                f"{ns}.nonrec_extra",
            ),
            (
                "structure_after_kept",
                "structure ExtraStruct where x : Nat := sorry",
                f"{ns}.ExtraStruct",
            ),
            (
                "inductive_after_kept",
                "inductive ExtraInd : Type | mk : ExtraInd",
                f"{ns}.ExtraInd",
            ),
            (
                "class_after_kept",
                "class ExtraClass where p : Prop := sorry",
                f"{ns}.ExtraClass",
            ),
            (
                "opaque_after_kept",
                "opaque extraOpaque : Nat := sorry",
                f"{ns}.extraOpaque",
            ),
            (
                "axiom_after_kept",
                "axiom extraAxiom : False",
                f"{ns}.extraAxiom",
            ),
            (
                "unrecognized_header_after_kept",
                "unknown_decl_kw sneaky_extra : True := by sorry",
                "<unresolved>",
            ),
        ]:
            # Place extra_decl right after boot_time_now_clock (proved as trivial in swap).
            mod_lines = orig_lines[:-1] + [extra_decl, orig_lines[-1]]
            extra_lineno = len(mod_lines) - 1
            (root / target_file).write_text("\n".join(mod_lines) + "\n", encoding="utf-8")

            # (a) Added (12 warnings total)
            log_with_extra = "\n".join(
                base_log_lines
                + [f"warning: {target_file}:{extra_lineno}:8: declaration uses `sorry`"]
            )
            errs_e, _, _, _ = check_log_text(root, log_with_extra)
            if not errs_e or not any(expected_name in e for e in errs_e):
                failures.append(
                    f"log/{label}: expected failure naming `{expected_name}`, got {errs_e}"
                )

            # (b) Swapped immediately preceding kept declaration (boot_time_now_clock proved,
            #     warning moved down one line; total count stays 11).
            swapped_lines = [
                orig_lines[0],
                "theorem boot_time_now_clock : True := trivial",
                extra_decl,
                orig_lines[-1],
            ]
            (root / target_file).write_text("\n".join(swapped_lines) + "\n", encoding="utf-8")
            log_swapped = "\n".join(
                non_boot_log_lines
                + [f"warning: {target_file}:{extra_lineno}:8: declaration uses `sorry`"]
            )
            errs_s, _, _, _ = check_log_text(root, log_swapped)
            if not errs_s or not any(expected_name in e for e in errs_s) or not any("boot_time_now_clock" in e for e in errs_s):
                failures.append(
                    f"log/{label}_swap_prev: expected failure naming `{expected_name}` and missing `boot_time_now_clock`, got {errs_s}"
                )

        # Restore target_file for count/duplicate checks.
        (root / target_file).write_text("\n".join(orig_lines) + "\n", encoding="utf-8")

        # 3. Missing kept sorry (10 instead of 11) -> must fail.
        errs_miss, _, _, _ = check_log_text(root, "\n".join(base_log_lines[:-1]))
        if not errs_miss:
            failures.append("log/missing_kept: expected failure when a kept entry is missing")

        # 4. Duplicate kept sorry (11 total by dropping another) -> must fail.
        errs_dup, _, _, _ = check_log_text(
            root, "\n".join([base_log_lines[0]] + base_log_lines[:-1])
        )
        if not errs_dup or not any("duplicate kept sorry" in e for e in errs_dup):
            failures.append(f"log/duplicate_kept: expected duplicate error, got {errs_dup}")

    return failures


def compile_scratch_module(root: Path, td: Path, mod_name: str, src: str):
    parts = mod_name.split(".")
    lean_file = td.joinpath(*parts[:-1], parts[-1] + ".lean")
    olean_file = td.joinpath(*parts[:-1], parts[-1] + ".olean")
    lean_file.parent.mkdir(parents=True, exist_ok=True)
    lean_file.write_text(src, encoding="utf-8")
    proc = subprocess.run(
        ["lake", "--quiet", "env", "lean", "-R", str(td), "-o", str(olean_file), str(lean_file)],
        cwd=str(root),
        capture_output=True,
        text=True,
    )
    if proc.returncode != 0:
        raise RuntimeError(
            f"failed to compile scratch module {mod_name} (rc={proc.returncode}):\n{proc.stdout}{proc.stderr}"
        )
    return (proc.stdout + proc.stderr).strip()


def run_axiom_self_tests(root: Path) -> tuple:
    """Layer-1 compiled self-tests for the axiom-based sorryAx gate."""
    failures = []
    details = []
    with tempfile.TemporaryDirectory(prefix="k2-ax-selftest-") as td_s:
        td = Path(td_s)

        # Case 1: Baseline scratch module with 1 kept declaration -> must PASS.
        m1 = "Keystore2Verify.SelfTest.Baseline"
        compile_scratch_module(
            root, td, m1,
            "module\nnamespace Keystore2Verify.Database\n"
            "public theorem boot_time_now_clock : True := by sorry\n"
            "end Keystore2Verify.Database\n",
        )
        rc, out, dt = run_axiom_sorry_check(
            root, [m1], ["Keystore2Verify.Database.boot_time_now_clock"], extra_lean_path=td
        )
        details.append(f"  [scratch/baseline] rc={rc} ({dt:.2f}s): {out}")
        if rc != 0:
            failures.append(f"ax/baseline: expected PASS (rc=0), got rc={rc}: {out}")

        # Case 2: Extra `public theorem` placed right after kept declaration -> must FAIL.
        m2 = "Keystore2Verify.SelfTest.ExtraPublic"
        compile_scratch_module(
            root, td, m2,
            "module\nnamespace Keystore2Verify.Database\n"
            "public theorem boot_time_now_clock : True := by sorry\n"
            "public theorem extra_after_kept : True := by sorry\n"
            "end Keystore2Verify.Database\n",
        )
        rc, out, dt = run_axiom_sorry_check(
            root, [m2], ["Keystore2Verify.Database.boot_time_now_clock"], extra_lean_path=td
        )
        details.append(f"  [scratch/extra_public_after_kept] rc={rc} ({dt:.2f}s): {out}")
        if rc == 0 or "Keystore2Verify.Database.extra_after_kept" not in out:
            failures.append(
                f"ax/extra_public_after_kept: expected FAIL naming extra_after_kept, got rc={rc}: {out}"
            )

        # Case 3: Swapped kept declaration (proved `trivial`) + extra `public theorem` -> must FAIL
        #         reporting BOTH extra and missing.
        m3 = "Keystore2Verify.SelfTest.SwapPrev"
        compile_scratch_module(
            root, td, m3,
            "module\nnamespace Keystore2Verify.Database\n"
            "public theorem boot_time_now_clock : True := trivial\n"
            "public theorem/- auxiliary -/extra_after_kept : True := by sorry\n"
            "end Keystore2Verify.Database\n",
        )
        rc, out, dt = run_axiom_sorry_check(
            root, [m3], ["Keystore2Verify.Database.boot_time_now_clock"], extra_lean_path=td
        )
        details.append(f"  [scratch/swap_prev_comment_split] rc={rc} ({dt:.2f}s): {out}")
        if (
            rc == 0
            or "Keystore2Verify.Database.extra_after_kept" not in out
            or "Keystore2Verify.Database.boot_time_now_clock" not in out
        ):
            failures.append(
                f"ax/swap_prev_comment_split: expected FAIL naming extra and missing, got rc={rc}: {out}"
            )

        # Case 4: Suppressed sorry warning (`set_option warn.sorry false`) + private helper -> must FAIL.
        m4 = "Keystore2Verify.SelfTest.SuppressedAndPrivate"
        warn_out = compile_scratch_module(
            root, td, m4,
            "module\nnamespace Keystore2Verify.Database\n"
            "public theorem boot_time_now_clock : True := by sorry\n"
            "set_option warn.sorry false in\n"
            "public theorem suppressed_sorry : True := by sorry\n"
            "private theorem priv_sorry_helper : True := by sorry\n"
            "end Keystore2Verify.Database\n",
        )
        rc, out, dt = run_axiom_sorry_check(
            root, [m4], ["Keystore2Verify.Database.boot_time_now_clock"], extra_lean_path=td
        )
        details.append(
            f"  [scratch/suppressed_and_private] rc={rc} ({dt:.2f}s) (compile_warns={warn_out.count('sorry')}): {out}"
        )
        if (
            rc == 0
            or "Keystore2Verify.Database.suppressed_sorry" not in out
            or "priv_sorry_helper" not in out
        ):
            failures.append(
                f"ax/suppressed_and_private: expected FAIL naming suppressed_sorry and priv_sorry_helper, got rc={rc}: {out}"
            )

        # Case 5: Kept list with one name removed -> must FAIL.
        m5 = "Keystore2Verify.SelfTest.TwoKept"
        compile_scratch_module(
            root, td, m5,
            "module\nnamespace Keystore2Verify.Database\n"
            "public theorem kept_one : True := by sorry\n"
            "public theorem kept_two : True := by sorry\n"
            "end Keystore2Verify.Database\n",
        )
        rc, out, dt = run_axiom_sorry_check(
            root, [m5], ["Keystore2Verify.Database.kept_one"], extra_lean_path=td
        )
        details.append(f"  [scratch/kept_list_minus_one] rc={rc} ({dt:.2f}s): {out}")
        if rc == 0 or "Keystore2Verify.Database.kept_two" not in out:
            failures.append(
                f"ax/kept_list_minus_one: expected FAIL naming kept_two as extra, got rc={rc}: {out}"
            )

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
                root, all_mods + [m6], KEPT_SORRY_NAMES, extra_lean_path=overlay
            )
            details.append(f"  [pkg/extra_public_module] rc={rc} ({dt:.2f}s): {out}")
            if rc == 0 or "Keystore2Verify.SelfTest.extra_after_kept" not in out:
                failures.append(
                    f"ax/pkg_extra_public_module: expected FAIL naming extra_after_kept, got rc={rc}: {out}"
                )

            # 6b. Real package with one name removed from the 11-name kept list -> must FAIL.
            removed = KEPT_SORRY_NAMES[0]
            rc, out, dt = run_axiom_sorry_check(
                root, all_mods, KEPT_SORRY_NAMES[1:]
            )
            details.append(f"  [pkg/kept_list_minus_one] rc={rc} ({dt:.2f}s): {out}")
            if rc == 0 or removed not in out:
                failures.append(
                    f"ax/pkg_kept_list_minus_one: expected FAIL naming `{removed}`, got rc={rc}: {out}"
                )

    return failures, details


if mode == "self-test":
    log_failures = run_log_self_tests()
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
        f"(27 log-gate cases + {len(ax_details)} compiled axiom-gate cases)."
    )
    sys.exit(0)

if mode == "axiom-check":
    mods = discover_handwritten_modules(repo_root)
    rc, out, elapsed = run_axiom_sorry_check(repo_root, mods, KEPT_SORRY_NAMES)
    if out:
        stream = sys.stdout if rc == 0 else sys.stderr
        print(out, file=stream)
    print(f"sorryAx axiom gate wall time: {elapsed:.2f}s (modules={len(mods)})")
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
