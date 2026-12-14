#!/usr/bin/env python3
"""List and check the failure assumptions in the Lean statement files.

A failure assumption is a hypothesis of a statement in
`formal/Keystore2Verify/Specs/Statements/*.lean` that says a function fails,
for example `(h : keystore2_crypto.hkdf_extract a b = fail x)`, or an
implication inside the statement whose antecedent says so.  The failure may be
written `fail`, `.fail`, `Result.fail` or `Aeneas.Std.Result.fail`, and may be
parenthesized, as in `f x = (fail e)`.  The antecedent may be parenthesized or
sit inside a `⦃ ... ⦄` postcondition.  A
predicate in `Specs/Defs/*.lean` whose body equates a call to one of its
`Result` parameters (a wrapper, such as `ParsesTo data params r`) forwards a
failure: a statement that passes a failure for that parameter assumes that the
wrapped call fails.

A contract in `Specs/Defs/*.lean` (a `def` or `abbrev`) can also contain a
failure branch: a `call = fail e` reached through conjunctions, quantifiers and
implications, such as `cell lk = none → with_ lk f = fail .panic` in
`LocalKeyWithAssumption`.  A contract that applies another contract (as
`DbWithSpec` applies `LocalKeyWithAssumption`) is expanded with its arguments.
A statement assumes that the call of a branch fails when one hypothesis applies
the contract and the other hypotheses select the branch: each antecedent of the
branch is a hypothesis, up to the names of the quantified variables.  The
hypotheses are the premises of the statement, together with the antecedents of
its conclusion when the branch is reached through an implication there.  A
branch inside a disjunction, a negation or an equivalence is not followed: the
contract allows that failure, but no single hypothesis selects it.  An
antecedent that the hypotheses only imply (an arithmetic bound, for example)
is not matched.

Each assumption is grouped by the function assumed to fail (the callee).
Callee names are resolved to their full Lean names, so that local
`open ... renaming` aliases and `open` namespaces give one key per function.

`failure_callees.json`, next to this script, gives each callee one class:

* `reachable`: the Rust function has a panic or overflow path for some input,
  state or trait implementation its types admit.
* `unreachable`: the Rust function only returns `Err`, or fails only on
  allocation failure, or fails only through a platform call that cannot fail.
  A statement that assumes such a callee fails is vacuous.
* `untraced`: the sources in the repository do not settle the question.

Each entry has the fields `class`, `reason` and `citation`.  A callee that is
generic over a trait instance can be classified per instance: its entry adds
`instance_arg: n`, the index of the explicit argument that holds the instance,
and an entry with the key `callee[instance]` classifies the callee at one
declared instance constant (for example
`keystore2_selinux.check_permission[permission.KeyPerm.Insts.Keystore2_selinuxClassPermission]`).
An assumption that passes a declared constant at index `n` is keyed by that
constant, and the key needs its own entry; an assumption that passes a variable
or any other term is keyed by the callee alone.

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
import contextlib
import io
import itertools
import json
import re
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
STATEMENTS = ROOT / "formal" / "Keystore2Verify" / "Specs" / "Statements"
DEFS = ROOT / "formal" / "Keystore2Verify" / "Specs" / "Defs"
EXTRACTION = ROOT / "formal" / "Keystore2Verify" / "Extraction" / "Keystore2.lean"
CLASSIFICATION = Path(__file__).resolve().with_name("failure_callees.json")
CLASSES = ("reachable", "unreachable", "untraced")
FIELDS = ("class", "reason", "citation", "instance_arg")
INSTANCE_KEY_RE = re.compile(r"([^\[\]\s]+)\[([^\[\]\s]+)\]")

OPEN_BR = "([{⦃⟨"
CLOSE_BR = ")]}⦄⟩"
IDENT = r"[^\s()\[\]{}⦃⦄⟨⟩,:]+"
DECL_KW = r"(?:def|axiom|opaque|structure|inductive|abbrev|class|theorem|lemma|instance)"
DECL_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|private|protected|partial|unsafe|nonrec)\s+)*"
    + DECL_KW + r"\s+(" + IDENT + r")")
STMT_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected)\s+)?(recall|theorem|lemma)\s+(" + IDENT + r")")
FAIL_CTOR = r"(?:(?:Aeneas\.Std\.|Std\.)?Result\.|\.)?fail\b"
FAIL_RE = re.compile(r"=\s*(?:\(\s*)*" + FAIL_CTOR)
FAIL_ARG_RE = re.compile(r"\(\s*(?:\(\s*)*" + FAIL_CTOR)
RESULT_TYPE_RE = re.compile(r"(?:Aeneas\.Std\.|Std\.)?Result(?![\w.])")
DEF_RE = re.compile(r"^(?:@\[[^\]]*\]\s*)*(?:(?:noncomputable|private|protected)\s+)*(def|abbrev)\s+("
                    + IDENT + r")")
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
        parts = [p for f in self.frames if f["ns"] for p in f["ns"].split(".")]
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
    lhs = lhs_text(text, pos)
    m = re.match(r"\(\s*(" + IDENT + r")[^()]*(?:\([^()]*\)[^()]*)*\)\s*(\.\S+)?", lhs)
    if m:
        return m.group(1) + (m.group(2) or "").split()[0] if m.group(2) else m.group(1)
    m = re.match(IDENT, lhs)
    return m.group(0) if m else lhs


def lhs_text(text, pos):
    """The expression ending just before the `=` at `pos`."""
    depth, i = 0, pos - 1
    while i >= 0:
        c = text[i]
        if c in CLOSE_BR:
            depth += 1
        elif c in OPEN_BR:
            if depth == 0:
                break
            depth -= 1
        elif depth == 0 and (c in STOP_CHARS or text.startswith(":=", i) or text[i - 1:i + 1] == "=>"):
            break
        i -= 1
    return text[i + 1:pos].strip()


def is_antecedent(text, pos):
    """True when an implication arrow follows `pos` inside the same bracket group.

    A closing `)` of a parenthesized group around `pos` is crossed, so that
    `(f x = fail e) → P` counts; any other closing bracket ends the search.
    """
    depth = 0
    for c in text[pos:]:
        if c in OPEN_BR:
            depth += 1
        elif c in CLOSE_BR:
            depth -= 1
            if depth < 0:
                if c != ")":
                    return False
                depth = 0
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


def statements(names, spaces, paths=None, decl_re=STMT_RE, keep_body=False):
    """Yield (file, line, name, signature, line offsets, scope snapshot) for each statement."""
    for path in sorted(STATEMENTS.glob("*.lean")) if paths is None else paths:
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
            m = decl_re.match(line)
            if m:
                sig = block[m.end():]
                sig = sig if keep_body else sig[:top_level_body(sig)]
                yield path.name, i + 1, clean(m.group(2)), sig, i + 1 + block[:m.end()].count("\n"), scope
            i = j


def wrapper_target(sig):
    """(explicit parameter index, call head) pairs of a predicate that forwards a `Result`.

    `sig` is the text after the name of a `def` or `abbrev`, body included.  A
    pair is returned for each explicit `Result` parameter `r` whose body has a
    `call = r`.
    """
    end = top_level_body(sig)
    binders, _ = split_top(sig[:end])
    body = sig[end + 2:]
    found, idx = [], 0
    for _, b in binders:
        if not b.startswith("("):
            continue
        for name, typ in binder_types(b).items():
            if RESULT_TYPE_RE.match(typ):
                pat = r"(?<![:≠<>=])=\s*" + re.escape(name) + r"(?=\s*(?:$|[)\]}⦄⟩,∧∨→↔]))"
                found += [(idx, lhs_head(body, m.start())) for m in re.finditer(pat, body)]
            idx += 1
    return found


def app_args(text, pos):
    """Top-level arguments of the application whose head ends at `pos`."""
    args, i, n = [], pos, len(text)
    while i < n:
        while i < n and text[i].isspace():
            i += 1
        if i >= n or text[i] in CLOSE_BR or text[i] in STOP_CHARS or text[i] == "=":
            break
        if text[i] in OPEN_BR:
            depth, j = 0, i
            while j < n:
                if text[j] in OPEN_BR:
                    depth += 1
                elif text[j] in CLOSE_BR:
                    depth -= 1
                    if depth == 0:
                        break
                j += 1
            args.append((i, text[i:j + 1]))
            i = j + 1
        else:
            m = re.match(IDENT, text[i:])
            if not m:
                break
            args.append((i, m.group(0)))
            i += m.end()
    return args


def wrapper_failures(text, wrappers, resolve):
    """(position, callee) of each wrapper call in `text` that is passed a failure."""
    found = []
    for m in re.finditer(IDENT, text):
        if m.start() and not (text[m.start() - 1].isspace() or text[m.start() - 1] in OPEN_BR):
            continue
        targets = wrappers.get(resolve(m.group(0)))
        if not targets:
            continue
        args = app_args(text, m.end())
        for idx, head in targets:
            if idx < len(args) and FAIL_ARG_RE.match(args[idx][1]):
                found.append((m.start(), head))
    return found


def find_wrappers(names, spaces):
    """Map each forwarding predicate in Specs/Defs to its (index, callee) pairs."""
    wrappers = {}
    for path in sorted(DEFS.glob("*.lean")):
        for _, _, name, sig, _, scope in statements(names, spaces, [path], DEF_RE, keep_body=True):
            targets = wrapper_target(sig)
            if targets:
                full = scope.resolve(name, names)
                wrappers[full] = [(i, display(scope.resolve(h))) for i, h in targets]
    return wrappers


def display(name):
    return name[len("keystore2."):] if name.startswith("keystore2.") else name


# Failure branches of Specs/Defs contracts.  A proposition is read as a tree: ("atom", terms),
# ("¬", p), (connective, p, q) or ("bind", quantifier, names, body); terms are tokens and
# bracket groups (open, terms).  A pattern variable is a token that starts with PVAR.

QUANTIFIERS = ("∀", "∃", "∃!")
CONNECTIVES = ("↔", "→", "∨", "∧")  # lowest precedence first
TOKEN_RE = re.compile(r"[()\[\]{}⦃⦄⟨⟩,¬:]|[^\s()\[\]{}⦃⦄⟨⟩,¬:]+")
FAIL_TOKEN_RE = re.compile(FAIL_CTOR)
PVAR = "?#"
FRESH = itertools.count()


def terms(text):
    """Token tree of `text`."""
    stack = [("", [])]
    for m in TOKEN_RE.finditer(text):
        t = m.group(0)
        if t in OPEN_BR:
            stack.append((t, []))
        elif t in CLOSE_BR:
            if len(stack) > 1:
                o, items = stack.pop()
                stack[-1][1].append((o, tuple(items)))
        else:
            stack[-1][1].append(t)
    while len(stack) > 1:
        o, items = stack.pop()
        stack[-1][1].append((o, tuple(items)))
    return tuple(stack[0][1])


def binder_names(items):
    """Names bound by the binders `x y : T` or `(x : T) {y : U}` of a quantifier."""
    names = []
    for t in items:
        if t == ":":
            break
        if isinstance(t, str):
            names.append(t)
        else:
            inner = t[1][:t[1].index(":")] if ":" in t[1] else t[1]
            names += [x for x in inner if isinstance(x, str)]
    return names


def logic(items):
    """Proposition tree of a term sequence, with Lean's precedences of the connectives."""
    items = tuple(items)
    while len(items) == 1 and isinstance(items[0], tuple) and items[0][0] == "(":
        items = items[0][1]
    if items and items[0] in QUANTIFIERS and "," in items:
        k = items.index(",")
        return ("bind", items[0], tuple(binder_names(items[1:k])), logic(items[k + 1:]))
    # A quantifier or `fun` extends to the end, so connectives after it belong to its body.
    cut = next((i for i, t in enumerate(items) if t in QUANTIFIERS + ("fun", "λ")), len(items))
    for op in CONNECTIVES:
        if op in items[:cut]:
            k = items.index(op)
            return (op, logic(items[:k]), logic(items[k + 1:]))
    if items and items[0] == "¬":
        return ("¬", logic(items[1:]))
    return ("atom", norm(items))


def norm(items):
    """Drop the parentheses around the head of an application: `(f a) b` is `f a b`."""
    items = tuple(items)
    while (items and isinstance(items[0], tuple) and items[0][0] == "("
           and not (len(items) > 1 and isinstance(items[1], str) and items[1].startswith("."))):
        items = items[0][1] + items[1:]
    return tuple(t if isinstance(t, str) else (t[0], norm(t[1])) for t in items)


def resolve_items(items, resolve, local):
    out = []
    for t in items:
        if isinstance(t, tuple):
            out.append((t[0], resolve_items(t[1], resolve, local)))
        elif t.split(".")[0] in local or not (t[0].isalpha() or t[0] in "_«"):
            out.append(t)
        else:
            out.append(resolve(t))
    return tuple(out)


def resolve_tree(node, resolve, local):
    """Full names for the global identifiers of a tree; `local` and bound names stay."""
    if node[0] == "atom":
        return ("atom", resolve_items(node[1], resolve, local))
    if node[0] == "bind":
        return node[:3] + (resolve_tree(node[3], resolve, local | set(node[2])),)
    return node[:1] + tuple(resolve_tree(n, resolve, local) for n in node[1:])


def subst(items, env):
    """Replace the names in `env` by their terms; `x.f` with `x` replaced by `t` gives `t.f`."""
    out = []
    for t in items:
        if isinstance(t, tuple):
            out.append((t[0], subst(t[1], env)))
            continue
        head, dot, rest = t.partition(".")
        if t in env:
            out.append(env[t])
        elif dot and head in env:
            rep = env[head]
            out += [rep + "." + rest] if isinstance(rep, str) else [rep, "." + rest]
        else:
            out.append(t)
    return norm(out)


def subst_tree(node, env):
    if node[0] == "atom":
        return ("atom", subst(node[1], env))
    if node[0] == "bind":
        return node[:3] + (subst_tree(node[3], {k: v for k, v in env.items() if k not in node[2]}),)
    return node[:1] + tuple(subst_tree(n, env) for n in node[1:])


def conjuncts(node):
    return conjuncts(node[1]) + conjuncts(node[2]) if node[0] == "∧" else [node]


def is_fail_value(t):
    """True when the term `t` is a failure value `fail e`, with or without parentheses."""
    while isinstance(t, tuple) and t[0] == "(" and t[1]:
        t = t[1][0]
    return isinstance(t, str) and FAIL_TOKEN_RE.fullmatch(t) is not None


def fail_index(items):
    """Index of the `=` of `lhs = fail e` or `lhs = (fail e)` in an atom, or None."""
    for k in range(len(items) - 1):
        if items[k] == "=" and is_fail_value(items[k + 1]):
            return k
    return None


def fresh():
    return PVAR + str(next(FRESH))


def branches(node, env, guards, contracts, seen):
    """(guards, failure atom) for each failure branch of a contract body.

    A branch is an atom `call = fail e` reached through conjunctions, quantifiers and the
    consequents of implications; its guards are the antecedents on the way.  Disjunctions,
    negations and equivalences are not entered: a failure in one disjunct is possible, but no
    single premise selects it.  An atom that applies another contract is expanded in place.
    """
    kind = node[0]
    if kind == "bind":
        yield from branches(node[3], {**env, **{n: fresh() for n in node[2]}}, guards, contracts, seen)
    elif kind == "→":
        yield from branches(node[2], env, guards + conjuncts(subst_tree(node[1], env)), contracts, seen)
    elif kind == "∧":
        for n in node[1:]:
            yield from branches(n, env, guards, contracts, seen)
    elif kind == "atom":
        items = subst(node[1], env)
        if fail_index(items) is not None:
            yield guards, items
        elif items and isinstance(items[0], str) and items[0] in contracts and items[0] not in seen:
            yield from instantiate(items, guards, contracts, seen)


def instantiate(items, guards, contracts, seen):
    """Branches of the contract applied in `items`; missing and implicit arguments are patterns."""
    explicit, implicit, body = contracts[items[0]]
    env = {p: fresh() for p in implicit + explicit}
    env.update(zip(explicit, items[1:]))
    yield from branches(body, env, guards, contracts, seen | {items[0]})


def unify(p, t, b):
    """Extend the binding `b` so that the pattern `p` matches `t`, or return None.

    `.c` matches any name ending in `.c`, so that `fail .panic` matches `fail Error.panic`.
    """
    if isinstance(p, str):
        if p.startswith(PVAR):
            var, dot, rest = p.partition(".")
            if dot:
                if not (isinstance(t, str) and t.endswith("." + rest) and len(t) > len(rest) + 1):
                    return None
                t = t[:-len(rest) - 1]
            if var in b:
                return b if b[var] == t else None
            return {**b, var: t}
        if isinstance(t, str) and (p == t or p[0] == "." and t.endswith(p) or t[0] == "." and p.endswith(t)):
            return b
        return None
    if isinstance(t, str) or len(p) != len(t):
        return None
    for x, y in zip(p, t):
        b = unify(x, y, b)
        if b is None:
            return None
    return b


def select(guards, facts, b):
    """A binding under which every guard is one of the facts, or None."""
    if not guards:
        return b
    for f in facts:
        b2 = unify(guards[0], f, b)
        if b2 is not None:
            b3 = select(guards[1:], facts, b2)
            if b3 is not None:
                return b3
    return None


def find_contracts(names, spaces):
    """Map each `def` or `abbrev` in Specs/Defs to (explicit params, other params, body tree)."""
    contracts = {}
    for path in sorted(DEFS.glob("*.lean")):
        for _, _, name, sig, _, scope in statements(names, spaces, [path], DEF_RE, keep_body=True):
            end = top_level_body(sig)
            explicit, implicit = [], []
            for _, b in split_top(sig[:end])[0]:
                (explicit if b.startswith("(") else implicit).extend(binder_types(b))
            body = logic(terms(sig[end + 2:]))
            body = resolve_tree(body, scope.resolve, set(explicit) | set(implicit))
            contracts[scope.resolve(name, names)] = (tuple(explicit), tuple(implicit), body)
    return contracts


def contexts(node, facts):
    """Hypotheses of each leaf of a conclusion: the premises and the antecedents on the way."""
    if node[0] == "bind":
        yield from contexts(node[3], facts)
    elif node[0] == "→":
        yield from contexts(node[2], facts + [(f, "implication") for f in conjuncts(node[1])])
    elif node[0] == "∧":
        for n in node[1:]:
            yield from contexts(n, facts)
    else:
        yield facts


def activated(facts, contracts):
    """(failure atom, fact, contract) for each contract fact whose failure branch the facts select."""
    nodes = [f for f, _ in facts]
    for fact in facts:
        node = fact[0]
        if node[0] != "atom" or not node[1] or node[1][0] not in contracts:
            continue
        for guards, atom in instantiate(node[1], [], contracts, frozenset()):
            b = select(guards, nodes, {})
            if b is not None:
                yield subst(atom, b), fact, node[1][0]


def head_of(items):
    """(head name, arguments) of an application."""
    if not items:
        return "", ()
    h = items[0]
    while isinstance(h, tuple) and h[1]:
        h = h[1][0]
    h = h if isinstance(h, str) else ""
    if len(items) > 1 and isinstance(items[1], str) and items[1].startswith("."):
        return h + items[1], items[2:]
    return h, items[1:]


def scan(paths=None):
    names, spaces = known_names()
    wrappers = find_wrappers(names, spaces)
    contracts = find_contracts(names, spaces)
    assumptions, self_failures = {}, []
    for fname, line, stmt, sig, sig_line, scope in statements(names, spaces, paths):
        binders, colon = split_top(sig)
        bound = {}
        for _, b in binders:
            bound.update(binder_types(b))
        local = set(bound)

        def callee(head):
            first, _, rest = head.partition(".")
            if first in bound and rest:
                typ = re.match(IDENT, bound[first])
                base = scope.resolve(typ.group(0), names | spaces) if typ else first
                return display(base + "." + rest)
            return display(scope.resolve(head))

        def args_of(items):
            """Each argument that is a declared constant, by name; None for any other term."""
            return [display(a) if isinstance(a, str) and a in names else None for a in items]

        def call_args(text, pos):
            return args_of(head_of(norm(resolve_items(terms(lhs_text(text, pos)), scope.resolve, local)))[1])

        found = []
        for start, b in binders:
            for m in FAIL_RE.finditer(b):
                found.append((callee(lhs_head(b, m.start())), start + m.start(), "premise", call_args(b, m.start())))
            for off, head in wrapper_failures(b, wrappers, scope.resolve):
                found.append((head, start + off, "premise", []))
        concl = sig[colon:]
        concluded = None
        hits = [(m.start(), callee(lhs_head(concl, m.start())), call_args(concl, m.start()))
                for m in FAIL_RE.finditer(concl)]
        for off, head, args in hits + [(o, h, []) for o, h in wrapper_failures(concl, wrappers, scope.resolve)]:
            if is_antecedent(concl, off):
                found.append((head, colon + off, "implication", args))
            else:
                concluded = concluded or head
        records = [{"callee": head, "line": sig_line + sig[:off].count("\n"), "kind": kind, "args": args}
                   for head, off, kind, args in found]

        # Failure branches of Specs/Defs contracts that the premises select.
        premises = []
        for start, b in binders:
            node = resolve_tree(logic(terms(b[1:-1].partition(":")[2])), scope.resolve, local)
            premises += [(f, sig_line + sig[:start].count("\n")) for f in conjuncts(node)]
        concl_line = sig_line + sig[:colon].count("\n")
        tree = resolve_tree(logic(terms(concl)), scope.resolve, local)
        # A hypothesis that already gave a direct or wrapper record gives no second, contract record.
        seen = {(head, concl_line if kind == "implication"
                 else sig_line + sig[:max(s for s, _ in binders if s <= off)].count("\n"))
                for head, off, kind, _ in found}
        for ctx in contexts(tree, premises):
            ctx = [(f, concl_line if where == "implication" else where) for f, where in ctx]
            for atom, (_, where), contract in activated(ctx, contracts):
                head, args = head_of(atom[:fail_index(atom)])
                rec = {"callee": callee(head), "line": where, "kind": "contract",
                       "via": display(contract), "args": args_of(args)}
                if (rec["callee"], where) not in seen:
                    seen.add((rec["callee"], where))
                    records.append(rec)
        for rec in records:
            assumptions.setdefault(rec.pop("callee"), []).append(
                {"file": fname, "statement": stmt, "statement_line": line, **rec})
        if concluded and not records:
            self_failures.append({"file": fname, "line": line, "statement": stmt,
                                  "function": concluded})
    return assumptions, self_failures


def by_instance(assumptions, classes):
    """Key the assumptions about a callee with an `instance_arg` by that argument.

    An assumption whose argument at that index is a declared constant goes to the key
    `callee[constant]`; one whose argument is a variable or any other term stays at `callee`.
    """
    out = {}
    for key, recs in assumptions.items():
        k = classes.get(key, {}).get("instance_arg")
        for a in recs:
            args = a.get("args") or []
            inst = args[k] if k is not None and k < len(args) else None
            out.setdefault(f"{key}[{inst}]" if inst else key, []).append(a)
    return out


def validate_classification(data):
    """Return (well-formed entries, errors) of a parsed classification file."""
    callees = data.get("callees") if isinstance(data, dict) else None
    if not isinstance(callees, dict):
        return {}, ['top-level "callees" must be an object']
    classes, errors = {}, []
    for key, entry in sorted(callees.items()):
        if not isinstance(entry, dict):
            errors.append(f"{key}: entry must be an object")
            continue
        bad = [f"unknown field {f}" for f in sorted(set(entry) - set(FIELDS))]
        if not isinstance(entry.get("class"), str) or entry["class"] not in CLASSES:
            bad.append(f"class must be one of {', '.join(CLASSES)}")
        for field in ("reason", "citation"):
            if not isinstance(entry.get(field), str) or not entry[field].strip():
                bad.append(f"{field} must be a non-empty string")
        arg = entry.get("instance_arg")
        if "instance_arg" in entry and (type(arg) is not int or arg < 0):
            bad.append("instance_arg must be a non-negative integer")
        if "[" in key or "]" in key:
            m = INSTANCE_KEY_RE.fullmatch(key)
            base = callees.get(m.group(1)) if m else None
            if not m:
                bad.append("an instance key must have the form callee[instance]")
            elif not (isinstance(base, dict) and "instance_arg" in base):
                bad.append(f"{m.group(1)} needs an entry with instance_arg")
            if "instance_arg" in entry:
                bad.append("an instance key cannot have instance_arg")
        errors += [f"{key}: {b}" for b in bad]
        if not bad:
            classes[key] = entry
    return classes, errors


def load_classification():
    return validate_classification(json.loads(CLASSIFICATION.read_text(encoding="utf-8")))


def print_list(assumptions, self_failures, classes):
    for key in sorted(assumptions):
        cls = classes.get(key, {}).get("class", "MISSING")
        print(f"{key}  [{cls}]")
        for a in assumptions[key]:
            via = f" {a['via']}" if "via" in a else ""
            print(f"    {a['file']}:{a['line']}  {a['statement']}  ({a['kind']}{via})")
    print(f"\nStatements concluding a failure without assuming one ({len(self_failures)}):")
    for s in self_failures:
        print(f"    {s['file']}:{s['line']}  {s['statement']}  -> {s['function']}")
    counts = {c: sum(1 for k in assumptions if classes.get(k, {}).get("class") == c) for c in CLASSES}
    missing = sum(1 for k in assumptions if k not in classes)
    total = sum(len(v) for v in assumptions.values())
    print(f"\n{len(assumptions)} callees in {total} failure assumptions: "
          + ", ".join(f"{counts[c]} {c}" for c in CLASSES) + f", {missing} unclassified")


def check(assumptions, classes, schema_errors):
    errors = list(schema_errors)
    for key in sorted(assumptions):
        if key not in classes:
            sites = ", ".join(f"{a['file']}:{a['line']}" for a in assumptions[key])
            errors.append(f"unclassified callee {key} (assumed at {sites})")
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

    # Parenthesized antecedents, qualified failure constructors, `⦃ ... ⦄` postconditions.
    for ctor in ("fail", ".fail", "Result.fail", "Aeneas.Std.Result.fail", "Std.Result.fail"):
        concl = f" (f x = {ctor} e) → g x = ok y"
        m = FAIL_RE.search(concl)
        assert m and lhs_head(concl, m.start()) == "f" and is_antecedent(concl, m.start()), ctor
    assert not FAIL_RE.search("fr = .failed ∨ x = fail_count")
    post = " g x ⦃ (r : T) => (f x = .fail e) → r = a ⦄ ∧ (h y = fail e)"
    occ = [m.start() for m in FAIL_RE.finditer(post)]
    assert is_antecedent(post, occ[0]) and not is_antecedent(post, occ[1])
    step = "@[step] theorem t (x : T) : g x ⦃ r => (k x = Aeneas.Std.Result.fail e) → r = a ⦄"
    m = STMT_RE.match(step)
    assert m and m.group(2) == "t"
    concl = step[m.end():][split_top(step[m.end():])[1]:]
    m = FAIL_RE.search(concl)
    assert lhs_head(concl, m.start()) == "k" and is_antecedent(concl, m.start())

    # Redundant parentheses around the failure value, `f x = (fail e)`, in every position.
    ctors = ("fail", ".fail", "Result.fail", "Aeneas.Std.Result.fail", "Std.Result.fail")
    for ctor, wrap in itertools.product(ctors, ("({} e)", "(({} e))", "( ( {} e ) )")):
        val = wrap.format(ctor)
        for text, ante in ((f" f x = {val} → P", True), (f" (f x = {val}) → P", True),
                           (f" g ⦃ r => (f x = {val}) → r = a ⦄", True),
                           (f" g ⦃ r => f x = {val} → r = a ⦄", True),
                           (f" g x ⦃ r => r = a ∧ (f x = {val}) ⦄", False), (f" f x = {val}", False)):
            ms = list(FAIL_RE.finditer(text))
            assert len(ms) == 1, text
            assert lhs_head(text, ms[0].start()) == "f" and is_antecedent(text, ms[0].start()) == ante, text
    assert not FAIL_RE.search("fr = (.failed) ∨ x = (fail_count) ∨ y = ((Result.failure e)) ∨ z = (failed)")

    # A parenthesized failure value in a contract body is a failure branch too.
    toy_paren = {"P": (("g", "h"), (), logic(terms("∀ k, h k = none → g k = ((fail .panic))")))}
    paren_branches = list(instantiate(("P", "gg", "hh"), [], toy_paren, frozenset()))
    assert len(paren_branches) == 1, "a contract failure branch `call = ((fail e))` is not found"
    atom = paren_branches[0][1]
    assert head_of(atom[:fail_index(atom)])[0] == "gg"
    assert fail_index(norm(terms("g k = (fail_count e)"))) is None
    assert fail_index(norm(terms("g k = (f (fail e))"))) is None

    # A wrapper predicate forwards a failure of the call it equates to its `Result` parameter.
    wsig = (" (data : Slice Std.U8) (params : Slice KeyParam)\n"
            "    (r : Result (core.result.Result sw_keyblob.KeyBlob anyhow.Error)) : Prop :=\n"
            "  ∃ hidden, HiddenOf params hidden ∧ sw_keyblob.KeyBlob.new_from_serialized data hidden = r")
    assert wrapper_target(wsig) == [(2, "sw_keyblob.KeyBlob.new_from_serialized")]
    assert wrapper_target(" (f : A → Result B) : Prop := ∀ a, f a = ok b") == []
    wrappers = {"W.ParsesTo": [(2, "sw_keyblob.KeyBlob.new_from_serialized")]}
    res = lambda n: "W." + n if n == "ParsesTo" else n
    for ctor, wrap in itertools.product(("fail x", ".fail x", "Result.fail x", "Aeneas.Std.Result.fail x"),
                                        ("({})", "(({}))")):
        hits = wrapper_failures(f"(hp : ParsesTo data params {wrap.format(ctor)})", wrappers, res)
        assert [h for _, h in hits] == ["sw_keyblob.KeyBlob.new_from_serialized"], ctor
    assert wrapper_failures("(hp : ParsesTo data params (ok (.Ok kb)))", wrappers, res) == []
    concl = " ParsesTo d p (.fail x) → export_key d p = fail x"
    (off, _), = wrapper_failures(concl, wrappers, res)
    assert is_antecedent(concl, off)
    assumptions, _ = scan()
    assert any(a["statement"] == "export_key_fail_parse"
               for a in assumptions.get("sw_keyblob.KeyBlob.new_from_serialized", [])), \
        "export_key_fail_parse is not attributed to sw_keyblob.KeyBlob.new_from_serialized"
    # `ParsesTo` is a wrapper and a contract: the one hypothesis is one assumption, not two.
    assert [a["statement"] for a in assumptions["sw_keyblob.KeyBlob.new_from_serialized"]
            ].count("export_key_fail_parse") == 1

    # Malformed classification entries are rejected, not coerced.
    good = {"class": "reachable", "reason": "r", "citation": "c"}
    assert validate_classification({"callees": {"f": good}}) == ({"f": good}, [])
    for bad in ({**good, "reason": None}, {**good, "reason": []}, {**good, "citation": ""},
                {**good, "citation": "  "}, {**good, "class": ["reachable"]},
                {**good, "class": "maybe"}, "reachable", None):
        classes, errors = validate_classification({"callees": {"f": bad}})
        assert classes == {} and errors, bad
    assert validate_classification({"callees": []})[1]
    assert validate_classification([])[1]

    # Instance keys: `callee[instance]` needs a base entry with `instance_arg`; unknown fields fail.
    base = {**good, "instance_arg": 0}
    ok = {"f": base, "f[I]": good}
    assert validate_classification({"callees": ok}) == (ok, [])
    for callees in ({"f": good, "f[I]": good}, {"f[I]": good}, {"f": base, "f[I": good},
                    {"f": base, "f[I]x": good}, {"f": base, "f[I]": {**good, "instance_arg": 1}},
                    {"f": {**good, "instance_arg": True}}, {"f": {**good, "instance_arg": -1}},
                    {"f": {**good, "instance_arg": "0"}}, {"f": {**good, "note": "n"}}):
        assert validate_classification({"callees": callees})[1], callees

    # Proposition trees, contract branches and pattern matching.
    tree = logic(terms("∀ x, A x → B ∧ ¬ C = D ∨ E"))
    assert tree == ("bind", "∀", ("x",), ("→", ("atom", ("A", "x")), ("∨", ("∧", ("atom", ("B",)),
                    ("¬", ("atom", ("C", "=", "D")))), ("atom", ("E",)))))
    assert logic(terms("A ∧ ∀ y, B → C"))[0] == "∧"
    assert norm(terms("(f a) b = (g c).x")) == ("f", "a", "b", "=", ("(", ("g", "c")), ".x")
    toy = {"P": (("g", "h"), (), logic(terms("∀ k, (h k = none → g k = fail .panic) ∧ "
                                             "(h k = some 0 ∨ g k = fail .panic)")))}
    (guards, atom), = instantiate(("P", "gg", "hh"), [], toy, frozenset())
    b = select(guards, [("atom", ("hh", "z", "=", "none"))], {})
    assert b is not None and head_of(subst(atom, b))[0] == "gg"
    assert select(guards, [("atom", ("hh", "z", "=", "some", "c"))], {}) is None
    assert unify("?#1.val", "n.val", {}) == {"?#1": "n"} and unify(".panic", "Error.panic", {}) == {}

    # Contract failure branches on the real repository: the premises select a failure branch of a
    # Specs/Defs contract, and the callee of that branch is classified.
    tls = {"list_entries_tls_panics", "list_entries_batched_tls_panics", "count_num_entries_tls_panics",
           "auth_info_after_finish_tls_panics", "find_auth_token_tls_panics",
           "get_app_uids_affected_by_sid_tls_panics"}
    expected = {"std.thread.local.LocalKey.with": tls,
                "rusqlite.row.Row.get": {"sql_field_get_invalid_type_panics"},
                "database.KeystoreDB.with_transaction": {"store_new_key_transaction_fails",
                                                         "store_new_certificate_transaction_fails"}}
    real, real_self = scan()
    for key, stmts in expected.items():
        missing = stmts - {a["statement"] for a in real.get(key, []) if a["kind"] == "contract"}
        assert not missing, f"{sorted(missing)} not attributed to {key}"
    assert not {s["statement"] for s in real_self} & set().union(*expected.values())
    classes, errors = load_classification()
    assert not errors

    def run_check(assumptions, classes):
        err = io.StringIO()
        with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(err):
            status = check(by_instance(assumptions, classes), classes, [])
        return status, err.getvalue()

    def quiet_check(assumptions, classes):
        return run_check(assumptions, classes)[0]

    assert quiet_check(real, classes) == 0
    for key in expected:
        assert quiet_check(real, {k: v for k, v in classes.items() if k != key}) == 1, key
        assert quiet_check(real, {**classes, key: {**classes[key], "class": "unreachable"}}) == 1, key

    # Synthetic statements: a branch that the premises do not select is not an assumption, and
    # check_permission is classified by its ClassPermission instance.
    lk = "std.thread.local.LocalKey (core.cell.RefCell database.KeystoreDB)"
    tls_binders = (f"(cell : {lk} → Option (core.cell.RefCell database.KeystoreDB)) (lk : {lk})"
                   " (c : core.cell.RefCell database.KeystoreDB)")
    row_binders = ("{T : Type} (cell : RowCells) (colName : ColNames)"
                   " (fsk : rusqlite.types.from_sql.FromSqlError → FromSqlErrorKind)"
                   " (walksSql : rusqlite.error.Error → Prop) (rootSql : rusqlite.error.Error → ErrRoot)"
                   " (inst : rusqlite.types.from_sql.FromSql T)\n    (hget : RowGetAssumption cell colName"
                   " fsk walksSql rootSql inst.column_result\n      (rusqlite.row.Row.get"
                   " Usize.Insts.RusqliteRowRowIndex inst))\n    (index : Std.Usize) (row : rusqlite.row.Row)"
                   " (v : V) (fe : F) (hcell : cell row index = some v)\n"
                   "    (hconv : inst.column_result v = ok (.Err fe)) (hkind : fsk fe = .invalidType)")
    perm = "(ctx t : core.ffi.c_str.CStr) (e : Error)"
    src = "\n".join([
        "namespace Keystore2Verify.SelfTest",
        "open Aeneas Aeneas.Std Result keystore2",
        "open Keystore2Verify.Externals Keystore2Verify.ExternalsMore",
        f"recall tls_some {tls_binders}\n    (hwith : DbWithSpec cell) (hcell : cell lk = some c) :\n"
        "    g = fail Error.panic",
        f"recall tls_none {tls_binders}\n    (hwith : DbWithSpec cell) (hcell : cell lk = none) :\n"
        "    g = fail Error.panic",
        f"recall tls_implication {tls_binders} :\n    DbWithSpec cell → cell lk = none → g = fail Error.panic",
        f"recall row_utf8 {row_binders}\n    (hname : Utf8Ok (colName row index)) :\n    g = fail Error.panic",
        f"recall row_not_utf8 {row_binders}\n    (hname : ¬ Utf8Ok (colName row index)) :\n"
        "    g = fail Error.panic",
        f"recall perm_key {perm} (p : permission.KeyPerm)\n    (h : keystore2_selinux.check_permission\n"
        "      permission.KeyPerm.Insts.Keystore2_selinuxClassPermission ctx t p = fail e) :\n    g = fail e",
        f"recall perm_keystore {perm} (p : permission.KeystorePerm)\n"
        "    (h : keystore2_selinux.check_permission\n"
        "      permission.KeystorePerm.Insts.Keystore2_selinuxClassPermission ctx t p = fail e) :\n"
        "    g = fail e",
        f"recall perm_any {{P : Type}} (inst : keystore2_selinux.ClassPermission P) {perm} (p : P)\n"
        "    (h : keystore2_selinux.check_permission inst ctx t p = fail e) :\n    g = fail e",
        "end Keystore2Verify.SelfTest", ""])
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "SelfTest.lean"
        path.write_text(src, encoding="utf-8")
        syn, syn_self = scan([path])
    attributed = lambda key: {a["statement"] for a in syn.get(key, [])}
    assert attributed("std.thread.local.LocalKey.with") == {"tls_none", "tls_implication"}
    assert attributed("rusqlite.row.Row.get") == {"row_not_utf8"}
    assert {"tls_some", "row_utf8"} <= {s["statement"] for s in syn_self}
    keyed = by_instance(syn, classes)
    perm_key = "keystore2_selinux.check_permission[permission.{}.Insts.Keystore2_selinuxClassPermission]"
    for stmt, key, status in (("perm_key", perm_key.format("KeyPerm"), 1),
                              ("perm_keystore", perm_key.format("KeystorePerm"), 1),
                              ("perm_any", "keystore2_selinux.check_permission", 0)):
        assert {a["statement"] for a in keyed.get(key, [])} == {stmt}, (stmt, key)
        only = {k: [a for a in v if a["statement"] == stmt] for k, v in syn.items()}
        assert quiet_check({k: v for k, v in only.items() if v}, classes) == status, stmt

    # A parenthesized failure value is an assumption: its callee must be classified.  The forms
    # are direct premises and implication antecedents, bare, grouped and inside a postcondition.
    stmts = {}
    for i, v in enumerate(("(fail e)", "((.fail e))", "(Result.fail e)", "(Aeneas.Std.Result.fail e)",
                           "(Std.Result.fail e)")):
        stmts[f"paren_premise_{i}"] = (" (h : unknown_fn x = " + v + ")", "g x = ok y", "premise")
        for tag, concl in (("bare", f"unknown_fn x = {v} → g x = ok y"),
                           ("group", f"(unknown_fn x = {v}) → g x = ok y"),
                           ("post", f"g x ⦃ r => (unknown_fn x = {v}) → r = a ⦄"),
                           ("post_bare", f"g x ⦃ r => unknown_fn x = {v} → r = a ⦄")):
            stmts[f"paren_{tag}_{i}"] = ("", concl, "implication")
    stmts["paren_conclusion"] = ("", "unknown_fn x = (fail e)", None)
    stmts["paren_not_failure"] = (" (h : fr = (.failed)) (h2 : x = (fail_count))", "g x = ok y", None)
    src = "\n".join(["namespace Keystore2Verify.SelfTest"]
                    + [f"recall {n} (x : X) (e : E){b} :\n    {c}" for n, (b, c, _) in stmts.items()]
                    + ["end Keystore2Verify.SelfTest", ""])
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "SelfTest.lean"
        path.write_text(src, encoding="utf-8")
        par, par_self = scan([path])
    kinds = {a["statement"]: a["kind"] for a in par.get("unknown_fn", [])}
    assert set(par) == {"unknown_fn"} and len(par["unknown_fn"]) == len(kinds)
    assert kinds == {n: k for n, (_, _, k) in stmts.items() if k}, kinds
    assert {s["statement"] for s in par_self} == {"paren_conclusion"}
    classified = {**classes, "unknown_fn": {"class": "reachable", "reason": "r", "citation": "c"}}
    for stmt in kinds:
        only = {"unknown_fn": [a for a in par["unknown_fn"] if a["statement"] == stmt]}
        status, err = run_check(only, classes)
        assert status == 1 and "unclassified callee unknown_fn" in err, stmt
        assert run_check(only, classified) == (0, ""), stmt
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
    classes, schema_errors = load_classification() if CLASSIFICATION.exists() else ({}, [])
    assumptions = by_instance(assumptions, classes)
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
    return check(assumptions, classes, schema_errors)


if __name__ == "__main__":
    sys.exit(main())
