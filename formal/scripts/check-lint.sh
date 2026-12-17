#!/usr/bin/env bash
# Lean build-warning and Batteries environment-linter check for keystore2-verify.
#
# Usage:
#   formal/scripts/check-lint.sh [--no-build] [--build-log <path>] [--check-log <path>]
#
# What this script checks:
#   1. Runs `lake build` (unless `--no-build` or `--check-log` is passed) with
#      `LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-2}` and verifies exit code 0.
#   2. Parses the `lake build` log and fails on ANY error or ANY warning outside
#      the documented allowlist:
#        - 11 kept-sorry statements (by file and declaration name),
#        -  4 frozen-signature `(result : Unit)` `linter.unusedVariables` warnings,
#        -  7 unbreakable >100-char Aeneas-identifier `linter.style.longLine` warnings.
#   3. Runs Batteries' `runLinter --no-build` from `formal/` (so its CWD-relative
#      `scripts/nolints.json` resolves to `formal/scripts/nolints.json`) over all
#      `Keystore2Verify.Specs.Statements.*` root modules, covering all 318
#      hand-written modules.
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

usage() {
  sed -n '2,28p' "$0" | sed 's/^# \{0,1\}//'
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

check_build_log() {
  local log_path="$1"
  python3 - "$REPO_ROOT" "$log_path" <<'PY'
import re
import sys
from pathlib import Path

repo_root = Path(sys.argv[1])
log_path = Path(sys.argv[2])

DIAG_RE = re.compile(r"^(warning|error): (\S+?):(\d+):(\d+): (.*)$")
BARE_DIAG_RE = re.compile(r"^(warning|error): (.*)$")
SORRY_MSG_RE = re.compile(r"^declaration uses [`']sorry[`']$")
UNUSED_RESULT_RE = re.compile(r"^Variable name [`']result[`'] is not explicitly referenced\.")
LONG_LINE_RE = re.compile(r"^This line exceeds the 100 character limit, please shorten it!$")

DECL_START_RE = re.compile(
    r"^[ \t]*(?:(?:private|protected|noncomputable|unsafe|partial)[ \t]+)*"
    r"(?:theorem|lemma|def|abbrev|instance|example)\b[ \t]*([^\s(:{\[\n]*)"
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
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        if text.startswith("/-", i):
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


def lookup_decl_at_line(lean_file: Path, line_no: int):
    if not lean_file.is_file():
        return None
    clean = strip_lean_comments_keep_lines(lean_file.read_text(encoding="utf-8"))
    scopes = []
    current_decl = None
    for idx, line in enumerate(clean.splitlines(), start=1):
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
                        current_decl = (
                            ".".join(ns_parts + [raw]) if (raw and ns_parts)
                            else (raw or "<anonymous>")
                        )
        if idx == line_no:
            return current_decl
    return current_decl


def get_source_line(lean_file: Path, line_no: int) -> str:
    if not lean_file.is_file() or line_no < 1:
        return ""
    lines = lean_file.read_text(encoding="utf-8").splitlines()
    return lines[line_no - 1] if line_no <= len(lines) else ""


log_text = log_path.read_text(encoding="utf-8", errors="replace")
errors = []
sorry_count = 0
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
            decl = lookup_decl_at_line(repo_root / rel_path, lineno)
            if (rel_path, decl) in KEPT_SORRY_ALLOWLIST:
                sorry_count += 1
            else:
                errors.append(f"unlisted sorry warning at {rel_path}:{lineno} (decl={decl or '?'})")
        elif UNUSED_RESULT_RE.match(msg_s):
            decl = lookup_decl_at_line(repo_root / rel_path, lineno)
            if (rel_path, decl) in FROZEN_UNUSED_RESULT_ALLOWLIST:
                unused_count += 1
            else:
                errors.append(f"unlisted unused-variable warning: {line}")
        elif LONG_LINE_RE.match(msg_s):
            spec = LONG_LINE_ALLOWLIST.get(rel_path)
            src_line = get_source_line(repo_root / rel_path, lineno)
            if spec is not None and spec[1] in src_line:
                long_line_counts[rel_path] = long_line_counts.get(rel_path, 0) + 1
                if long_line_counts[rel_path] > spec[0]:
                    errors.append(f"too many allowlisted longLine warnings in {rel_path}: {line}")
            else:
                errors.append(f"unlisted longLine warning: {line}")
        else:
            errors.append(f"disallowed warning: {line}")
        continue
    m2 = BARE_DIAG_RE.match(line)
    if m2:
        kind, _msg = m2.groups()
        errors.append(f"build {kind}: {line}")

long_line_total = sum(long_line_counts.values())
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

if [[ -n "$CHECK_LOG" ]]; then
  echo "=== [1/2] Checking build log ($CHECK_LOG) ==="
  check_build_log "$CHECK_LOG"
elif [[ "$NO_BUILD" -eq 0 ]]; then
  echo "=== [1/2] Running lake build ==="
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
  check_build_log "$LOG_TARGET"
else
  echo "=== [1/2] Skipping lake build (--no-build) ==="
fi

echo "=== [2/2] Running Batteries runLinter over Keystore2Verify.Specs.Statements.* ==="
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
