#!/usr/bin/env python3
"""List and check the failure assumptions in the Lean statement files.

A failure assumption is a hypothesis of a statement in
`formal/Keystore2Verify/Specs/Statements/*.lean` that says a function fails,
for example `(h : keystore2_crypto.hkdf_extract a b = fail x)`, or an
implication inside the statement whose antecedent says so.  Each assumption is
grouped by the function assumed to fail (the callee).  Callee names are
resolved to their full Lean names, so that local `open ... renaming` aliases
and `open` namespaces give one key per function.

`failure_callees.json`, next to this script, gives each callee one class:

* `reachable`: the Rust function has a panic or overflow path for some input,
  state or trait implementation its types admit.
* `unreachable`: the Rust function only returns `Err`, or fails only on
  allocation failure, or fails only through a platform call that cannot fail.
  A statement that assumes such a callee fails is vacuous.
* `untraced`: the sources in the repository do not settle the question.

Modes:

* `--list`: print every failure assumption grouped by callee, then the
  statements that conclude a failure without assuming one (`--json` for JSON).
* `--check` (default): exit 1 if a callee has no entry in the classification
  file, if an entry is malformed, or if a statement assumes that an
  `unreachable` callee fails.

Run from anywhere: `python3 formal/scripts/check_failure_assumptions.py`.
Uses the Python 3 standard library only.
"""

import argparse
import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
STATEMENTS = ROOT / "formal" / "Keystore2Verify" / "Specs" / "Statements"
DEFS = ROOT / "formal" / "Keystore2Verify" / "Specs" / "Defs"
EXTRACTION = ROOT / "formal" / "Keystore2Verify" / "Extraction" / "Keystore2.lean"
CLASSIFICATION = Path(__file__).resolve().with_name("failure_callees.json")
CLASSES = ("reachable", "unreachable", "untraced")

OPEN_BR = "([{⦃⟨"
CLOSE_BR = ")]}⦄⟩"
IDENT = r"[^\s()\[\]{}⦃⦄⟨⟩,:]+"
DECL_KW = r"(?:def|axiom|opaque|structure|inductive|abbrev|class|theorem|lemma|instance)"
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|private|protected|partial|unsafe|nonrec)\s+)*"
    + DECL_KW + r"\s+(" + IDENT + r")")
STMT_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected)\s+)?(recall|theorem|lemma)\s+(" + IDENT + r")")
FAIL_RE = re.compile(r"=\s*fail\b")
STOP_CHARS = ",→∧∨↔¬:"


def strip_comments(text):
    """Blank out comments and string literals, keeping every newline and column."""
    out, i, n, depth = [], 0, len(text), 0
    while i < n:
        if depth == 0 and text.startswith("--", i):
            j = text.find("\n", i)
            j = n if j < 0 else j
            out.append(" " * (j - i))
            i = j
        elif text.startswith("/-", i):
            depth += 1
            out.append("  ")
            i += 2
        elif depth and text.startswith("-/", i):
            depth -= 1
            out.append("  ")
            i += 2
        elif depth:
            out.append("\n" if text[i] == "\n" else " ")
            i += 1
        elif text[i] == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            out.append('"' + " " * (j - i - 1) + '"')
            i = j + 1
        else:
            out.append(text[i])
            i += 1
    return "".join(out)


def clean(name):
    name = name.replace("«", "").replace("»", "")
    return name[len("_root_."):] if name.startswith("_root_.") else name


def known_names():
    """Full names of the declarations in the extraction and in Specs/Defs."""
    names = set()
    for path in [EXTRACTION, *sorted(DEFS.glob("*.lean"))]:
        stack = []
        for line in strip_comments(path.read_text(encoding="utf-8")).splitlines():
            m = re.match(r"^(namespace|section)\b\s*(\S*)", line)
            if m:
                stack.append(m.group(2) if m.group(1) == "namespace" else "")
                continue
            if re.match(r"^end\b", line) and stack:
                stack.pop()
                continue
            m = DECL_RE.match(line)
            if m:
                names.add(".".join([p for p in stack if p] + [clean(m.group(1))]))
    spaces = {n.rsplit(".", k)[0] for n in names for k in range(1, n.count(".") + 1)}
    return names, spaces


class Scope:
    """Lean name resolution for one file: namespaces, opens and renamings."""

    def __init__(self, names, spaces):
        self.names, self.spaces = names, spaces
        self.frames = [{"ns": "", "opens": [], "renames": {}}]

    def namespaces(self):
        parts = [f["ns"] for f in self.frames if f["ns"]]
        prefixes = [".".join(parts[:k]) for k in range(len(parts), 0, -1)]
        opens = [o for f in reversed(self.frames) for o in reversed(f["opens"])]
        return prefixes + opens

    def renamed(self, ident):
        head, _, rest = ident.partition(".")
        for f in reversed(self.frames):
            if head in f["renames"]:
                return f["renames"][head] + ("." + rest if rest else "")
        return None

    def resolve(self, ident, pool=None):
        ident = clean(ident)
        target = self.renamed(ident)
        if target is not None:
            return target
        pool = self.names if pool is None else pool
        for prefix in [""] + [p + "." for p in self.namespaces()]:
            if prefix + ident in pool:
                return prefix + ident
        return ident

    def resolve_space(self, ident):
        found = self.resolve(ident, self.spaces | self.names)
        return found

    def open_command(self, text):
        body = text.strip()[len("open"):].strip()
        if " renaming " in " " + body + " ":
            ns, _, ren = body.partition("renaming")
            ns = self.resolve_space(ns.strip())
            self.frames[-1]["opens"].append(ns)
            for pair in ren.split(","):
                if "→" in pair:
                    orig, alias = (clean(s.strip()) for s in pair.split("→"))
                    self.frames[-1]["renames"][alias] = ns + "." + orig
            return
        body = re.sub(r"\([^)]*\)|\bhiding\b.*", "", body)
        for ns in body.split():
            self.frames[-1]["opens"].append(self.resolve_space(ns))


def split_top(sig):
    """Split a declaration signature into (binders, conclusion) at the top-level colon."""
    depth, i, n = 0, 0, len(sig)
    binders, start = [], None
    while i < n:
        c = sig[i]
        if c in OPEN_BR:
            if depth == 0:
                start = i
            depth += 1
        elif c in CLOSE_BR:
            depth -= 1
            if depth == 0 and start is not None:
                binders.append((start, sig[start:i + 1]))
                start = None
        elif depth == 0 and c == ":" and not sig.startswith(":=", i):
            return binders, i + 1
        i += 1
    return binders, n


def top_level_body(sig):
    """Index of the `:=` that starts a proof body, or the length when there is none."""
    depth = 0
    for i, c in enumerate(sig):
        if c in OPEN_BR:
            depth += 1
        elif c in CLOSE_BR:
            depth -= 1
        elif depth == 0 and sig.startswith(":=", i):
            return i
    return len(sig)


def lhs_head(text, pos):
    """Head of the expression ending just before the `=` at `pos`."""
    depth, i = 0, pos - 1
    while i >= 0:
        c = text[i]
        if c in CLOSE_BR:
            depth += 1
        elif c in OPEN_BR:
            if depth == 0:
                break
            depth -= 1
        elif depth == 0 and (c in STOP_CHARS or text.startswith(":=", i)):
            break
        i -= 1
    lhs = text[i + 1:pos].strip()
    m = re.match(r"\(\s*(" + IDENT + r")[^()]*(?:\([^()]*\)[^()]*)*\)\s*(\.\S+)?", lhs)
    if m:
        return m.group(1) + (m.group(2) or "").split()[0] if m.group(2) else m.group(1)
    m = re.match(IDENT, lhs)
    return m.group(0) if m else lhs


def is_antecedent(text, pos):
    """True when an implication arrow follows `pos` inside the same bracket group."""
    depth = 0
    for c in text[pos:]:
        if c in OPEN_BR:
            depth += 1
        elif c in CLOSE_BR:
            depth -= 1
            if depth < 0:
                return False
        elif depth == 0 and c == "→":
            return True
    return False


def binder_types(binder):
    """Map each name bound by `(a b : T)` to `T`."""
    inner = binder[1:-1]
    names, sep, typ = inner.partition(":")
    if not sep:
        return {}
    return {nm: typ.strip() for nm in names.split()}


def statements(names, spaces):
    """Yield (file, line, name, signature, line offsets, scope snapshot) for each statement."""
    for path in sorted(STATEMENTS.glob("*.lean")):
        text = strip_comments(path.read_text(encoding="utf-8"))
        lines = text.splitlines()
        scope = Scope(names, spaces)
        i = 0
        while i < len(lines):
            line = lines[i]
            m = re.match(r"^(namespace|section)\b\s*(\S*)", line)
            if m:
                scope.frames.append({"ns": m.group(2) if m.group(1) == "namespace" else "",
                                     "opens": [], "renames": {}})
                i += 1
                continue
            if re.match(r"^end\b", line):
                if len(scope.frames) > 1:
                    scope.frames.pop()
                i += 1
                continue
            j = i + 1
            while j < len(lines) and (not lines[j].strip() or lines[j][0].isspace()):
                j += 1
            block = "\n".join(lines[i:j])
            if line.startswith("open "):
                scope.open_command(block.replace("\n", " "))
            m = STMT_RE.match(line)
            if m:
                sig = block[m.end():]
                sig = sig[:top_level_body(sig)]
                yield path.name, i + 1, clean(m.group(2)), sig, i + 1 + block[:m.end()].count("\n"), scope
            i = j


def display(name):
    return name[len("keystore2."):] if name.startswith("keystore2.") else name


def scan():
    names, spaces = known_names()
    assumptions, self_failures = {}, []
    for fname, line, stmt, sig, sig_line, scope in statements(names, spaces):
        binders, colon = split_top(sig)
        bound = {}
        for _, b in binders:
            bound.update(binder_types(b))

        def callee(head):
            first, _, rest = head.partition(".")
            if first in bound and rest:
                typ = re.match(IDENT, bound[first])
                base = scope.resolve(typ.group(0), names | spaces) if typ else first
                return display(base + "." + rest)
            return display(scope.resolve(head))

        found = []
        for start, b in binders:
            for m in FAIL_RE.finditer(b):
                found.append((callee(lhs_head(b, m.start())), start + m.start(), "premise"))
        concl = sig[colon:]
        concluded = None
        for m in FAIL_RE.finditer(concl):
            head = callee(lhs_head(concl, m.start()))
            if is_antecedent(concl, m.start()):
                found.append((head, colon + m.start(), "implication"))
            else:
                concluded = concluded or head
        for head, off, kind in found:
            assumptions.setdefault(head, []).append({
                "file": fname, "line": sig_line + sig[:off].count("\n"),
                "statement": stmt, "statement_line": line, "kind": kind})
        if concluded and not found:
            self_failures.append({"file": fname, "line": line, "statement": stmt,
                                  "function": concluded})
    return assumptions, self_failures


def load_classification():
    data = json.loads(CLASSIFICATION.read_text(encoding="utf-8"))
    return data.get("callees", {})


def print_list(assumptions, self_failures, classes):
    for key in sorted(assumptions):
        cls = classes.get(key, {}).get("class", "MISSING")
        print(f"{key}  [{cls}]")
        for a in assumptions[key]:
            print(f"    {a['file']}:{a['line']}  {a['statement']}  ({a['kind']})")
    print(f"\nStatements concluding a failure without assuming one ({len(self_failures)}):")
    for s in self_failures:
        print(f"    {s['file']}:{s['line']}  {s['statement']}  -> {s['function']}")
    counts = {c: sum(1 for k in assumptions if classes.get(k, {}).get("class") == c) for c in CLASSES}
    missing = sum(1 for k in assumptions if k not in classes)
    total = sum(len(v) for v in assumptions.values())
    print(f"\n{len(assumptions)} callees in {total} failure assumptions: "
          + ", ".join(f"{counts[c]} {c}" for c in CLASSES) + f", {missing} unclassified")


def check(assumptions, classes):
    errors = []
    for key in sorted(assumptions):
        if key not in classes:
            sites = ", ".join(f"{a['file']}:{a['line']}" for a in assumptions[key])
            errors.append(f"unclassified callee {key} (assumed at {sites})")
    for key, entry in sorted(classes.items()):
        if not isinstance(entry, dict) or entry.get("class") not in CLASSES:
            errors.append(f"{key}: class must be one of {', '.join(CLASSES)}")
            continue
        for field in ("reason", "citation"):
            if not str(entry.get(field, "")).strip():
                errors.append(f"{key}: missing {field}")
    for key in sorted(assumptions):
        if classes.get(key, {}).get("class") == "unreachable":
            for a in assumptions[key]:
                errors.append(f"{a['file']}:{a['line']}: {a['statement']} assumes that {key} fails, "
                              "but it is classified unreachable")
    for e in errors:
        print("error: " + e, file=sys.stderr)
    if errors:
        print(f"{len(errors)} error(s)", file=sys.stderr)
        return 1
    print(f"ok: {len(assumptions)} callees, every one classified, none unreachable")
    return 0


def self_test():
    sig = " (x : Error) (inst : core.convert.Into T U)\n    (h : inst.into o = fail x) (h2 : (g a).call b = ok c) :\n" \
          "    (∀ e, k a = fail e → e = Error.panic) ∧ f a = fail x"
    binders, colon = split_top(sig)
    assert len(binders) == 4 and sig[colon:].strip().startswith("(∀")
    b = binders[2][1]
    assert lhs_head(b, FAIL_RE.search(b).start()) == "inst.into"
    concl = sig[colon:]
    occ = [m.start() for m in FAIL_RE.finditer(concl)]
    assert lhs_head(concl, occ[0]) == "k" and is_antecedent(concl, occ[0])
    assert lhs_head(concl, occ[1]) == "f" and not is_antecedent(concl, occ[1])
    assert lhs_head("(h : (unbindFn inst).call (a, b) tx = fail x)", 37) == "unbindFn.call"
    body = "(h : f { a := b } = fail x) : g = fail x := by simp"
    assert top_level_body(body) == body.rindex(":=")
    assert strip_comments('a -- c\n/- x\n-/ "s--"') == 'a     \n    \n   "   "'
    print("self-test ok")
    return 0


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--list", action="store_true", help="print failure assumptions by callee")
    mode.add_argument("--check", action="store_true", help="check against failure_callees.json (default)")
    mode.add_argument("--self-test", action="store_true", help="run the parser self-test")
    ap.add_argument("--json", action="store_true", help="with --list, print JSON")
    args = ap.parse_args()
    if args.self_test:
        return self_test()
    assumptions, self_failures = scan()
    classes = load_classification() if CLASSIFICATION.exists() else {}
    if args.list:
        if args.json:
            json.dump({"callees": assumptions, "self_failures": self_failures}, sys.stdout, indent=2)
            print()
        else:
            print_list(assumptions, self_failures, classes)
        return 0
    if not CLASSIFICATION.exists():
        print(f"error: {CLASSIFICATION.name} not found", file=sys.stderr)
        return 1
    return check(assumptions, classes)


if __name__ == "__main__":
    sys.exit(main())
