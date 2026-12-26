#!/usr/bin/env python3
"""Build the blueprint of the faithful unit-distance formalization.

Reads   statements.json   the curated registry: one node per statement and definition
                          of the paper, its dependencies and its Lean declarations.
        template.html     the page skeleton.
        ../FaithfulUnitDistance/**/*.lean and ../FaithfulUnitDistance.lean
                          the Lean sources (scanned as text; nothing is compiled).

Writes  milestones.json                    the registry with statuses and Lean references
        dependency_graph.dot, .svg         all nodes
        dependency_graph_statements.svg    numbered theorems, lemmas, propositions, corollaries
        index.html                         the self-contained page

Only the Python standard library is used, and Graphviz `dot` for the drawings.

    python3 blueprint/build.py            rebuild everything
    python3 blueprint/build.py --check    rebuild in memory, fail if the written files are stale
    python3 blueprint/build.py --paper-audit paper/faithful_unit_distance.tex [AUX]
                                          compare the registry with the paper's labels and proofs,
                                          and list comments in the Lean sources that do not cite
                                          the paper by its printed numbers
"""

from __future__ import annotations

import argparse
import hashlib
import html
import json
import os
import re
import shutil
import subprocess
import sys
import textwrap
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parent
REGISTRY = HERE / "statements.json"
TEMPLATE = HERE / "template.html"

STATUS_PROVED = "proved"
STATUS_STATED = "stated"
STATUS_OPEN = "no Lean declaration"
STATUS_NOT_THEOREM = "not a theorem"
STATUS_LITERATURE = "literature"
STATUS_ORDER = [STATUS_PROVED, STATUS_STATED, STATUS_OPEN, STATUS_NOT_THEOREM, STATUS_LITERATURE]

# fill, border (the first three follow the reference blueprint's palette)
COLORS = {
    STATUS_PROVED: ("#c8e9ae", "#60953b"),
    STATUS_STATED: ("#c4e2f3", "#507e9a"),
    STATUS_OPEN: ("#ffffff", "#777777"),
    STATUS_NOT_THEOREM: ("#f3e9c9", "#a58a3c"),
    STATUS_LITERATURE: ("#ebe7f2", "#8a6ba6"),
}
STATUS_NAMES = {
    STATUS_PROVED: "Proved or defined in Lean",
    STATUS_STATED: "Stated in Lean, proof has sorry",
    STATUS_OPEN: "No Lean declaration",
    STATUS_NOT_THEOREM: "Not a theorem",
    STATUS_LITERATURE: "Literature",
}
STATUS_SHORT = {
    STATUS_PROVED: "proved",
    STATUS_STATED: "stated",
    STATUS_OPEN: "no Lean declaration",
    STATUS_NOT_THEOREM: "not a theorem",
    STATUS_LITERATURE: "literature",
}
STATUS_KEY = {
    STATUS_PROVED: "proved",
    STATUS_STATED: "stated",
    STATUS_OPEN: "open",
    STATUS_NOT_THEOREM: "question",
    STATUS_LITERATURE: "literature",
}

NUMBERED_KINDS = {
    "theorem": "Theorem", "lemma": "Lemma", "proposition": "Proposition",
    "corollary": "Corollary", "definition": "Definition", "question": "Question",
    "conjecture": "Conjecture", "problem": "Problem",
}
KIND_NAMES = dict(NUMBERED_KINDS, equation="Displayed statement", fact="Fact",
                  remark="Remark", literature="Literature")
KIND_ABBREV = {"theorem": "Thm", "lemma": "Lem", "proposition": "Prop", "corollary": "Cor",
               "definition": "Def", "question": "Question", "conjecture": "Conj",
               "problem": "Problem"}
THEOREM_KINDS = {"theorem", "lemma", "proposition", "corollary"}
OPEN_KINDS = {"question", "conjecture", "problem"}

# ----------------------------------------------------------------------------------------
# Lean source scanner
# ----------------------------------------------------------------------------------------

IDENT_CHAR = re.compile(r"[\w'!?]")
TOKEN = re.compile(r"(?<![\w'!?])(\.?)([^\W\d][\w'!?]*(?:\.[\w'!?]+)*)")
SORRY = re.compile(r"(?<![\w'!?.«])(sorry|admit|sorryAx)(?![\w'!?»])")
MODIFIERS = r"(?:private|protected|public|noncomputable|unsafe|partial|nonrec|scoped|local|meta)"
ATTRS = r"(?:@\[[^\]]*\]\s*)"
DECL = re.compile(
    rf"^\s*{ATTRS}*(?:{MODIFIERS}\s+)*"
    r"(?P<kw>theorem|lemma|def|abbrev|instance|structure|class\s+inductive|class|inductive"
    r"|opaque|axiom|example)\b[ \t]*(?P<name>[^\s:(\[{⦃]+)?")
ONLY_PREFIX = re.compile(rf"^\s*(?:{ATTRS}|{MODIFIERS}\s*)+$")
SECTION = re.compile(rf"^{ATTRS}*(?:{MODIFIERS}\s+)*section\b[ \t]*(?P<name>\S*)")
NAMESPACE = re.compile(r"^namespace\s+(?P<name>\S+)")
END = re.compile(r"^end\b[ \t]*(?P<name>\S*)")
MUTUAL = re.compile(r"^mutual\b")
OPEN = re.compile(r"^open\s+(?P<rest>.*)")
IMPORT = re.compile(r"^(?:public\s+|private\s+|meta\s+)*import\s+(?:all\s+)?(?P<mod>[\w.]+)", re.M)
CONTINUATION = ("|", ")", "]", "}", "⟩", ":=", "·", "<;>", "termination_by", "decreasing_by",
                "where", "deriving", "with", "then", "else", "using", "from", "at")
THEOREM_KW = {"theorem", "lemma"}
# A declaration with one of these attributes can be used by another proof without being
# named there (instance search, simp, aesop, ...).
AMBIENT_ATTRS = re.compile(
    r"\b(instance|simp|simps|aesop|ext|fun_prop|gcongr|grind|norm_cast|push_cast|norm_num"
    r"|positivity|measurability|continuity|mono|congr|refl|symm|trans|coe|to_additive)\b")
ATTRIBUTE_CMD = re.compile(r"^(?:local\s+|scoped\s+)?attribute\s*\[(?P<attrs>[^\]]*)\]\s*(?P<names>[^\n]*)")
LEADING_ATTRS = re.compile(rf"^\s*((?:{ATTRS})+)")
TAG = re.compile(r"^\s*\*\*\s*((?:Theorem|Lemma|Proposition|Corollary|Definition|Question"
                 r"|Conjecture|Problem)\s+\d+\.\d+)")
BOLD = re.compile(r"^\s*\*\*([^*]+)\*\*")
EQUATION_TAG = re.compile(r"\((\d+\.\d+)\)")


def mask_lean(src: str):
    """Blank out comments, docstrings and string literals, keeping offsets and line breaks.

    Returns the masked code, the docstrings as (start, end, text) and all comment texts.
    Block comments nest, as in Lean.
    """
    out = list(src)
    docs, comments = [], []
    n = len(src)

    def blank(a, b):
        for k in range(a, b):
            if out[k] != "\n":
                out[k] = " "

    i = 0
    while i < n:
        two = src[i:i + 2]
        c = src[i]
        if two == "--":
            j = src.find("\n", i)
            j = n if j < 0 else j
            comments.append((i, src[i + 2:j]))
            blank(i, j)
            i = j
        elif two == "/-":
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith("/-", j):
                    depth += 1
                    j += 2
                elif src.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            body = src[i + 3:j - 2] if src[i + 2:i + 3] in ("-", "!") else src[i + 2:j - 2]
            if src.startswith("/--", i):
                docs.append((i, j, body))
            comments.append((i, body))
            blank(i, j)
            i = j
        elif c == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            j = min(j + 1, n)
            blank(i + 1, j - 1)
            i = j
        elif c == "'" and (i == 0 or not IDENT_CHAR.match(src[i - 1])):
            m = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'").match(src, i)
            if m:
                blank(i + 1, m.end() - 1)
                i = m.end()
            else:
                i += 1
        else:
            i += 1
    return "".join(out), docs, comments


class Decl:
    __slots__ = ("full", "short", "kw", "path", "line", "start", "end", "sorry_lines", "doc",
                 "tag", "bold", "namespace", "refs", "tainted", "sources", "is_theorem",
                 "ambient", "anonymous")

    def __init__(self, **kw):
        for k in self.__slots__:
            setattr(self, k, kw.get(k))


class LeanTree:
    """All declarations of one checkout, with the sorry each one contains or depends on."""

    def __init__(self, root: Path, lib: str):
        self.root = root
        self.lib = lib
        self.files = {}      # rel path -> dict(code, imports, opens, comments)
        self.decls = {}      # full name -> Decl
        self.loose = []      # sorry outside any named declaration: (path, line, what)
        paths = sorted((root / lib).rglob("*.lean")) if (root / lib).is_dir() else []
        top = root / f"{lib}.lean"
        if top.is_file():
            paths.append(top)
        for path in paths:
            self._scan(path)
        self._link()

    # -- one file ------------------------------------------------------------------------
    def _scan(self, path: Path):
        rel = path.relative_to(self.root).as_posix()
        src = path.read_text(encoding="utf-8")
        code, docs, comments = mask_lean(src)
        lines = code.split("\n")
        offsets, pos = [], 0
        for line in lines:
            offsets.append(pos)
            pos += len(line) + 1
        # split into top-level commands: a line that starts in column 0 opens a command
        starts = []
        pending = None
        for idx, line in enumerate(lines):
            if not line or line[0].isspace():
                continue
            if line.lstrip().startswith(CONTINUATION):
                continue
            if pending is None:
                starts.append(idx)
            pending = idx if ONLY_PREFIX.match(line) else None
        info = {"code": code, "lower": code.lower(), "opens": set(), "comments": comments,
                "imports": [m.group("mod") for m in IMPORT.finditer(code)], "path": rel,
                "attributed": []}
        self.files[rel] = info
        stack = []           # (kind, name)
        docs = sorted(docs)
        for k, first in enumerate(starts):
            last = starts[k + 1] if k + 1 < len(starts) else len(lines)
            a = offsets[first]
            b = offsets[last] if last < len(lines) else len(code)
            text = code[a:b]
            head = lines[first]
            m = NAMESPACE.match(head)
            if m:
                stack.append(("namespace", m.group("name")))
                continue
            if SECTION.match(head) and not DECL.match(text):
                stack.append(("section", ""))
                continue
            if MUTUAL.match(head):
                stack.append(("mutual", ""))
                continue
            if END.match(head):
                if stack:
                    stack.pop()
                continue
            m = ATTRIBUTE_CMD.match(head)
            if m:
                if AMBIENT_ATTRS.search(m.group("attrs")):
                    namespace = ".".join(n for kind, n in stack if kind == "namespace")
                    info["attributed"] += [(namespace, w) for w in m.group("names").split()
                                           if w != "in"]
                continue
            m = OPEN.match(head)
            if m:
                for word in m.group("rest").split():
                    if word in ("in", "hiding", "renaming") or word.startswith("("):
                        break
                    if word != "scoped":
                        info["opens"].add(word)
                continue
            sorry_lines = [code.count("\n", 0, a + s.start()) + 1 for s in SORRY.finditer(text)]
            m = DECL.match(text)
            if not m:
                for ln in sorry_lines:
                    self.loose.append((rel, ln, head.split()[0] if head.split() else "?"))
                continue
            kw = " ".join(m.group("kw").split())
            name = (m.group("name") or "").rstrip(".")
            name = re.sub(r"\.\{.*$", "", name)
            line_no = code.count("\n", 0, a + m.start("kw")) + 1
            anonymous = False
            if kw == "instance" and (not name or not re.match(r"[^\W\d]", name)):
                name, anonymous = f"instance_at_line_{line_no}", True
            if kw == "example" or not name or not re.match(r"[^\W\d]", name):
                for ln in sorry_lines:
                    self.loose.append((rel, ln, kw))
                continue
            namespace = ".".join(n for kind, n in stack if kind == "namespace")
            lead = LEADING_ATTRS.match(text)
            ambient = kw == "instance" or bool(lead and AMBIENT_ATTRS.search(lead.group(1)))
            if name.startswith("_root_."):
                full = name[len("_root_."):]
            else:
                full = f"{namespace}.{name}" if namespace else name
            doc = None
            for (ds, de, body) in docs:
                if de <= a and not code[de:a].strip():
                    doc = body
            tag = bold = None
            if doc:
                mt = TAG.match(doc)
                tag = " ".join(mt.group(1).split()) if mt else None
                mb = BOLD.match(doc)
                bold = " ".join(mb.group(1).split()) if mb else None
            self.decls[full] = Decl(
                full=full, short=name, kw=kw, path=rel, line=line_no, start=a, end=b,
                sorry_lines=sorry_lines + ([line_no] if kw == "axiom" else []),
                doc=" ".join(doc.split()) if doc else None, tag=tag, bold=bold,
                namespace=namespace, refs=set(), tainted=False, sources=set(),
                is_theorem=kw in THEOREM_KW, ambient=ambient, anonymous=anonymous)

    # -- references between declarations ---------------------------------------------------
    def _module_file(self, mod: str):
        rel = mod.replace(".", "/") + ".lean"
        return rel if rel in self.files else None

    def _link(self):
        reach = {}
        for rel, info in self.files.items():
            seen, todo = {rel}, [rel]
            while todo:
                cur = todo.pop()
                for mod in self.files[cur]["imports"]:
                    f = self._module_file(mod)
                    if f and f not in seen:
                        seen.add(f)
                        todo.append(f)
            reach[rel] = seen
        by_last = {}
        for d in self.decls.values():
            parts = d.full.split(".")
            if len(parts) >= 2:
                by_last.setdefault(parts[-1], []).append(d)

        def prefixes(d: Decl):
            out, seen = [], set()
            chains = [d.namespace.split(".") if d.namespace else [],
                      d.full.split(".")[:-1]]
            for chain in chains:
                for k in range(len(chain), 0, -1):
                    p = ".".join(chain[:k])
                    if p not in seen:
                        seen.add(p)
                        out.append(p)
            for o in sorted(self.files[d.path]["opens"]):
                for p in [o] + [f"{q}.{o}" for q in list(out)]:
                    if p not in seen:
                        seen.add(p)
                        out.append(p)
            return out

        for d in self.decls.values():
            info = self.files[d.path]
            visible = reach[d.path]
            pre = prefixes(d)
            text = info["code"][d.start:d.end]

            def exact(name):
                found = set()
                for p in pre:
                    t = self.decls.get(f"{p}.{name}")
                    if t is not None:
                        found.add(t.full)
                t = self.decls.get(name)
                if t is not None:
                    found.add(t.full)
                return {f for f in found if self.decls[f].path in visible}

            def fields(names):
                found = set()
                for name in names:
                    for t in by_last.get(name, ()):
                        owner = t.full.split(".")[-2]
                        if t.path in visible and owner.lower() in info["lower"]:
                            found.add(t.full)
                return found

            for m in TOKEN.finditer(text):
                parts = [p for p in m.group(2).split(".")]
                if m.group(1):          # `.name` applied to an expression
                    d.refs |= fields(parts)
                    continue
                hit = 0
                for k in range(len(parts), 0, -1):
                    found = exact(".".join(parts[:k]))
                    if found:
                        d.refs |= found
                        hit = k
                        break
                rest = parts[hit:] if hit else parts[1:]
                if rest:
                    d.refs |= fields(rest)
            d.refs.discard(d.full)
        # `attribute [instance] foo` and the like
        for rel, info in self.files.items():
            for namespace, word in info["attributed"]:
                chain = namespace.split(".") if namespace else []
                for k in range(len(chain), -1, -1):
                    t = self.decls.get(".".join(chain[:k] + [word]))
                    if t is not None:
                        t.ambient = True
                        break
        # instances and simp lemmas can be used without being named
        ambient = [d for d in self.decls.values() if d.ambient]
        for d in self.decls.values():
            for t in ambient:
                if t is d or t.path not in reach[d.path]:
                    continue
                if t.path == d.path and t.start > d.start:
                    continue
                d.refs.add(t.full)
        # sorry: own, then through references
        for d in self.decls.values():
            if d.sorry_lines:
                d.tainted = True
                d.sources = {d.full}
        changed = True
        while changed:
            changed = False
            for d in self.decls.values():
                for r in d.refs:
                    t = self.decls[r]
                    if t.sources - d.sources:
                        d.sources |= t.sources
                        d.tainted = True
                        changed = True

    def sorry_count(self):
        return sum(len(d.sorry_lines) for d in self.decls.values()) + len(self.loose)


# ----------------------------------------------------------------------------------------
# Registry, bindings and statuses
# ----------------------------------------------------------------------------------------

def paper_label(node):
    kind, number = node["kind"], node.get("number")
    if kind in NUMBERED_KINDS and number:
        return f"{NUMBERED_KINDS[kind]} {number}"
    if kind == "equation" and number:
        return number
    return None


def load_registry():
    data = json.loads(REGISTRY.read_text(encoding="utf-8"))
    ids = [n["id"] for n in data["nodes"]]
    if len(ids) != len(set(ids)):
        dup = sorted({i for i in ids if ids.count(i) > 1})
        raise SystemExit(f"statements.json: duplicate ids {dup}")
    known = set(ids)
    sections = {s["id"] for s in data["meta"]["sections"]}
    for n in data["nodes"]:
        for dep in n.get("needs", []):
            if dep not in known:
                raise SystemExit(f"statements.json: {n['id']} needs unknown node {dep}")
        if n["section"] not in sections:
            raise SystemExit(f"statements.json: {n['id']} is in unknown section {n['section']}")
        if n["kind"] not in KIND_NAMES:
            raise SystemExit(f"statements.json: {n['id']} has unknown kind {n['kind']}")
    labels = [paper_label(n) for n in data["nodes"] if paper_label(n)]
    dup = sorted({l for l in labels if labels.count(l) > 1})
    if dup:
        raise SystemExit(f"statements.json: printed labels used twice: {dup}")
    # the dependency relation must be acyclic
    by_id = {n["id"]: n for n in data["nodes"]}
    state = {}

    def visit(v, trail):
        if state.get(v) == 2:
            return
        if state.get(v) == 1:
            raise SystemExit("statements.json: dependency cycle " + " -> ".join(trail + [v]))
        state[v] = 1
        for w in by_id[v].get("needs", []):
            visit(w, trail + [v])
        state[v] = 2

    for i in ids:
        visit(i, [])
    return data


def ancestors_of(nodes):
    by_id = {n["id"]: n for n in nodes}
    memo = {}

    def anc(v):
        if v not in memo:
            s = set()
            for w in by_id[v]["needs"]:
                s.add(w)
                s |= anc(w)
            memo[v] = s
        return memo[v]

    return {v: anc(v) for v in by_id}


def is_definition(node):
    return node["kind"] == "definition" or bool(node.get("isDefinition"))


def bind(registry, tree: LeanTree):
    """Attach Lean declarations to the nodes and derive the statuses.

    Returns (nodes, report). `nodes` are fresh dictionaries in registry order.
    """
    by_label = {paper_label(n): n["id"] for n in registry["nodes"] if paper_label(n)}
    nodes = []
    claimed = {}                      # declaration -> node id (first non-literature binding)
    report = {"tagMismatches": [], "unknownTags": [], "autoBound": [], "missing": []}
    refs_of = {}
    for src in registry["nodes"]:
        refs = []
        for b in src.get("lean", []):
            refs.append({"declaration": b["decl"], "part": b.get("part"), "binding": "curated"})
            if src["kind"] != "literature":
                claimed.setdefault(b["decl"], src["id"])
        refs_of[src["id"]] = refs
    # declarations found by the tag in their docstring
    for d in sorted(tree.decls.values(), key=lambda d: (d.path, d.line)):
        if not d.tag or d.full in claimed:
            continue
        entry = {"declaration": d.full, "tag": d.tag, "path": d.path, "line": d.line}
        if d.tag in by_label:
            refs_of[by_label[d.tag]].append(
                {"declaration": d.full, "part": None, "binding": "docstring"})
            claimed[d.full] = by_label[d.tag]
            report["autoBound"].append(dict(entry, node=by_label[d.tag]))
        else:
            report["unknownTags"].append(entry)
    for src in registry["nodes"]:
        node = {k: v for k, v in src.items() if k != "lean"}
        label = paper_label(src)
        node["paperLabel"] = label
        refs = []
        for r in refs_of[src["id"]]:
            d = tree.decls.get(r["declaration"])
            ref = dict(r)
            ref["present"] = d is not None
            if d is None:
                report["missing"].append({"declaration": r["declaration"], "node": src["id"]})
            else:
                ref.update(path=d.path, line=d.line, keyword=d.kw, sorry=len(d.sorry_lines),
                           clean=not d.tainted, tag=d.tag)
                if d.tag and label and src["kind"] in NUMBERED_KINDS and d.tag != label:
                    ref["tagMismatch"] = True
                    report["tagMismatches"].append(
                        {"declaration": d.full, "tag": d.tag, "node": src["id"], "label": label,
                         "path": d.path, "line": d.line})
                if d.tainted and not d.sorry_lines:
                    ref["waitsFor"] = sorted(d.sources)
            refs.append(ref)
        node["leanReferences"] = refs
        present = [tree.decls[r["declaration"]] for r in refs if r["present"]]
        detail = None
        if src["kind"] in OPEN_KINDS:
            status = STATUS_NOT_THEOREM
        elif src["kind"] == "literature":
            status = STATUS_LITERATURE
        elif not present:
            status = STATUS_OPEN
        elif any(d.sorry_lines for d in present):
            status = STATUS_STATED
        elif any(d.tainted for d in present):
            status = STATUS_STATED
            node["ownProofComplete"] = True
            detail = "no sorry in its own declarations; they use declarations that still have sorry"
        elif not is_definition(src) and not any(d.is_theorem for d in present):
            status = STATUS_STATED
            detail = "only definitions are bound to this node, no theorem"
        else:
            status = STATUS_PROVED
        node["status"] = status
        if detail:
            node["statusDetail"] = detail
        if status == STATUS_STATED:
            own = {d.full for d in present}
            sources = set()
            for d in present:
                sources |= d.sources
            waiting = sorted({claimed[s] for s in sources - own if s in claimed} - {src["id"]})
            if waiting:
                node["waitsForNodes"] = waiting
            loose = sorted(s for s in sources - own if s not in claimed)
            if loose:
                node["waitsForDeclarations"] = loose
        nodes.append(node)
    # helpers that belong to no node
    open_helpers = []
    for d in sorted(tree.decls.values(), key=lambda d: (d.path, d.line)):
        if d.full not in claimed and d.sorry_lines:
            open_helpers.append({"declaration": d.full, "path": d.path, "line": d.line,
                                 "sorry": len(d.sorry_lines)})
    report["unboundWithSorry"] = open_helpers
    report["unboundCount"] = sum(1 for d in tree.decls.values() if d.full not in claimed)
    report["looseSorry"] = [{"path": p, "line": l, "command": w} for p, l, w in tree.loose]
    return nodes, report


def source_checks(tree: LeanTree, lib: str):
    """Docstring and module-doc references that do not match the sources or the paper."""
    dangling, eqtags = [], []
    modules = {rel[:-5].replace("/", ".") for rel in tree.files}
    # a namespace is named by every proper prefix of a declaration or module name
    prefixes = set()
    for name in list(tree.decls) + list(modules):
        parts = name.split(".")
        prefixes.update(".".join(parts[:k]) for k in range(1, len(parts)))
    ref = re.compile(rf"`({re.escape(lib)}(?:\.[A-Z]\w*)+)`")
    for rel, info in sorted(tree.files.items()):
        src_lines = None
        for start, body in info["comments"]:
            for m in ref.finditer(body):
                name = m.group(1)
                if name not in modules and name not in tree.decls and name not in prefixes:
                    if src_lines is None:
                        src_lines = (tree.root / rel).read_text(encoding="utf-8")
                    line = src_lines.count("\n", 0, start) + 1 + body.count("\n", 0, m.start())
                    dangling.append({"path": rel, "line": line, "name": name})
            for m in EQUATION_TAG.finditer(body):
                if src_lines is None:
                    src_lines = (tree.root / rel).read_text(encoding="utf-8")
                line = src_lines.count("\n", 0, start) + 1 + body.count("\n", 0, m.start())
                eqtags.append({"path": rel, "line": line, "tag": m.group(0)})
    return {"danglingReferences": dangling, "sectionwiseEquationTags": eqtags}


def count_statuses(nodes):
    counts = {s: 0 for s in STATUS_ORDER}
    for n in nodes:
        counts[n["status"]] += 1
    return counts


# ----------------------------------------------------------------------------------------
# Statement markup -> HTML
# ----------------------------------------------------------------------------------------

UPRIGHT = {"sin", "cos", "cot", "span", "dim", "mod"}
ITEM = re.compile(r"^\((?:[a-z]|[ivx]+|[A-Z]{1,2}\d?|\d+)\)\s")


def render_math(s: str) -> str:
    out = []
    i, n = 0, len(s)
    while i < n:
        c = s[i]
        if c in "_^" and i + 1 < n:
            tag = "sub" if c == "_" else "sup"
            i += 1
            if s[i] == "{":
                depth, j = 1, i + 1
                while j < n and depth:
                    depth += (s[j] == "{") - (s[j] == "}")
                    j += 1
                inner = s[i + 1:j - 1]
                i = j
            else:
                j = i + 1
                if s[i].isdigit():
                    while j < n and s[j].isdigit():
                        j += 1
                inner = s[i:j]
                i = j
            out.append(f"<{tag}>{render_math(inner)}</{tag}>")
        elif c.isascii() and c.isalpha():
            j = i
            while j < n and s[j].isascii() and s[j].isalpha():
                j += 1
            word = s[i:j]
            i = j
            out.append(word if word in UPRIGHT else f"<i>{word}</i>")
        else:
            out.append({"'": "′", "-": "−"}.get(c, html.escape(c)))
            i += 1
    return "".join(out)


def render_markup(text: str) -> str:
    """`$…$` is mathematics with `_`, `^` and `{}` grouping; `*…*` is emphasis;
    a name between backticks is code."""
    paragraphs = []
    for para in text.split("\n\n"):
        para = " ".join(para.split())
        if not para:
            continue
        pieces, emph = [], False
        for part in re.split(r"(\$[^$]*\$|`[^`]*`)", para):
            if part.startswith("$") and part.endswith("$") and len(part) >= 2:
                pieces.append(f'<span class="m">{render_math(part[1:-1])}</span>')
                continue
            if part.startswith("`") and part.endswith("`") and len(part) >= 2:
                pieces.append(f"<code>{html.escape(part[1:-1], quote=False)}</code>")
                continue
            for k, chunk in enumerate(part.split("*")):
                if k:
                    pieces.append("</em>" if emph else "<em>")
                    emph = not emph
                pieces.append(html.escape(chunk, quote=False))
        if emph:
            pieces.append("</em>")
        cls = ' class="item"' if ITEM.match(para) else ""
        paragraphs.append(f"<p{cls}>{''.join(pieces)}</p>")
    return "".join(paragraphs)


def render_inline(text: str) -> str:
    """One line of markup (a title) as HTML."""
    out = render_markup(text)
    return out[3:-4] if out.startswith("<p>") and out.endswith("</p>") else out


SUBSCRIPT_DIGITS = str.maketrans("0123456789", "₀₁₂₃₄₅₆₇₈₉")


def plain_text(text: str) -> str:
    """One line of markup as plain text, for graph labels and tooltips."""
    def math(m):
        seg = m.group(1).replace("'", "′")
        seg = re.sub(r"_\{([^}]*)\}|_(\w)",
                     lambda k: (k.group(1) or k.group(2)).translate(SUBSCRIPT_DIGITS), seg)
        return re.sub(r"\^\{([^}]*)\}|\^(\w)", lambda k: k.group(1) or k.group(2), seg)
    return re.sub(r"\$([^$]*)\$", math, text).replace("*", "").replace("`", "")


def markup_warnings(nodes):
    warn = []
    for n in nodes:
        texts = [n["statement"], n["title"], n.get("note", ""), n.get("coverageNote", ""),
                 n.get("leanTreatment", "")]
        for seg in re.findall(r"\$([^$]*)\$", " ".join(texts)):
            for word in re.findall(r"[A-Za-z]{4,}", seg):
                if word not in UPRIGHT:
                    warn.append(f"{n['id']}: the word '{word}' is set as mathematics")
        if n["statement"].count("$") % 2 or n["title"].count("$") % 2:
            warn.append(f"{n['id']}: unbalanced $ in the statement or the title")
        if n["statement"].count("*") % 2:
            warn.append(f"{n['id']}: unbalanced * in the statement")
    return warn


# ----------------------------------------------------------------------------------------
# Dependency graphs
# ----------------------------------------------------------------------------------------

def reduced_edges(ids, parents):
    """Transitive reduction: keep u -> v unless u is reachable through another parent of v."""
    memo = {}

    def anc(v):
        if v not in memo:
            s = set()
            for w in parents[v]:
                s.add(w)
                s |= anc(w)
            memo[v] = s
        return memo[v]

    edges = []
    for v in ids:
        for u in parents[v]:
            if not any(u in anc(w) for w in parents[v] if w != u):
                edges.append((u, v))
    return edges


def short_label(node):
    label = node.get("paperLabel")
    kind = node["kind"]
    if label and kind in KIND_ABBREV:
        head = f"{KIND_ABBREV[kind]} {node['number']}"
    elif label:
        head = label
    else:
        head = None
    title = plain_text(node["title"])
    body = textwrap.wrap(title, 24, break_long_words=False)
    if len(body) > 2:
        body = body[:2]
        body[1] = body[1].rstrip(" ,;:") + "…"
    lines = ([head] if head else []) + body
    return "\\n".join(line.replace('"', '\\"') for line in lines)


def graph_dot(nodes, view, sections):
    index = {n["id"]: k for k, n in enumerate(nodes)}
    by_id = {n["id"]: n for n in nodes}
    if view == "all":
        chosen = [n["id"] for n in nodes]
        parents = {v: list(by_id[v]["needs"]) for v in chosen}
    else:
        chosen = [n["id"] for n in nodes if n["kind"] in THEOREM_KINDS]
        keep = set(chosen)
        anc = ancestors_of(nodes)
        parents = {v: [u for u in chosen if u in anc[v] and u in keep] for v in chosen}
    edges = reduced_edges(chosen, parents)
    lines = [
        "digraph blueprint {",
        '  graph [rankdir=TB, bgcolor="transparent", pad="0.15", nodesep="0.22",'
        ' ranksep="0.5", outputorder="edgesfirst", fontname="Times-Roman", fontsize=13];',
        '  node [shape=ellipse, style=filled, fontname="Times-Roman", fontsize=13,'
        ' margin="0.11,0.06", height=0.36, penwidth=1];',
        '  edge [color="#999999", arrowsize=0.55, penwidth=0.7];',
    ]
    for nid in chosen:
        n = by_id[nid]
        fill, border = COLORS[n["status"]]
        attrs = {
            "id": f"{view}-n{index[nid]}",
            "label": short_label(n),
            "fillcolor": fill,
            "color": border,
            "URL": f"#{nid}",
            "tooltip": f"{n.get('paperLabel') or KIND_NAMES[n['kind']]}: "
                       f"{plain_text(n['title'])} ({STATUS_SHORT[n['status']]})",
            "class": f"bp-node st-{STATUS_KEY[n['status']]}",
        }
        if is_definition(n) or n["kind"] in ("fact", "equation"):
            attrs["shape"] = "box"
        if n["kind"] == "literature":
            attrs["shape"] = "box"
            attrs["style"] = "filled,dashed"
        if n["kind"] in OPEN_KINDS:
            attrs["shape"] = "hexagon"
        if n.get("main"):
            attrs["penwidth"] = "2.4"
        if n.get("ownProofComplete"):
            attrs["color"] = COLORS[STATUS_PROVED][1]
            attrs["penwidth"] = "2.2"
        if n.get("coverage") == "partial" and n["status"] != STATUS_OPEN:
            attrs["style"] = "filled,dashed"
        body = ", ".join(
            f'{k}="{v}"' if k == "label" else f"{k}={json.dumps(str(v), ensure_ascii=False)}"
            for k, v in attrs.items())
        lines.append(f'  "{nid}" [{body}];')
    for k, (u, v) in enumerate(edges):
        lines.append(f'  "{u}" -> "{v}" [id="{view}-e{k}", class="bp-edge f{index[u]} t{index[v]}"];')
    lines.append("}")
    return "\n".join(lines) + "\n", len(chosen), len(edges)


def find_dot():
    found = shutil.which("dot")
    if found:
        return found
    for cand in ("/opt/homebrew/bin/dot", "/usr/local/bin/dot", "/usr/bin/dot"):
        if Path(cand).is_file():
            return cand
    raise SystemExit("Graphviz `dot` was not found (brew install graphviz / apt install graphviz).")


def render_svg(dot_source: str) -> str:
    proc = subprocess.run([find_dot(), "-Tsvg"], input=dot_source, capture_output=True,
                          text=True, encoding="utf-8")
    if proc.returncode != 0:
        raise SystemExit("dot failed:\n" + proc.stderr)
    svg = proc.stdout
    svg = svg[svg.index("<svg"):]
    svg = re.sub(r"<!--.*?-->\n?", "", svg, flags=re.S)
    svg = re.sub(r"<title>.*?</title>\n?", "", svg, flags=re.S)
    return svg.strip() + "\n"


# ----------------------------------------------------------------------------------------
# Page
# ----------------------------------------------------------------------------------------

def esc(s):
    return html.escape(str(s), quote=True)


def source_link(base, path, line):
    return f"{base}{path}#L{line}"


def node_title_html(node):
    label = node.get("paperLabel")
    kind = KIND_NAMES[node["kind"]]
    if label and node["kind"] == "equation":
        head = f"Displayed statement {esc(label)}"
    elif label:
        head = esc(label)
    else:
        head = esc(kind)
    return head, render_inline(node["title"])


def link_to(node):
    label = node.get("paperLabel")
    text = esc(label).replace(" ", "&nbsp;") if label else render_inline(node["title"])
    return (f'<a class="ref st-{STATUS_KEY[node["status"]]}" href="#{esc(node["id"])}" '
            f'title="{esc(plain_text(node["title"]))}">{text}</a>')


def status_word(node):
    if node["status"] == STATUS_PROVED and is_definition(node):
        return "defined in Lean"
    return STATUS_SHORT[node["status"]]


def render_card(node, by_id, used_by, base):
    head, title = node_title_html(node)
    key = STATUS_KEY[node["status"]]
    parts = [f'<article class="card st-{key}" id="{esc(node["id"])}" data-status="{key}" '
             f'data-kind="{esc(node["kind"])}">']
    extra = ""
    if node.get("ownProofComplete"):
        extra = ' <span class="chip chip-wait" title="No sorry in its own declarations">proof written, inputs open</span>'
    if node.get("coverage") == "partial" and node["leanReferences"]:
        extra += (' <span class="chip chip-part" title="The Lean statements cover a part or a '
                  'variant of the printed statement">part of the statement</span>')
    parts.append(
        f'<header><h3><span class="label">{head}</span> <span class="title">{title}</span></h3>'
        f'<span class="chip chip-{key}">{esc(status_word(node))}</span>{extra}</header>')
    parts.append(f'<div class="statement">{render_markup(node["statement"])}</div>')
    if node.get("note"):
        parts.append(f'<p class="note">{render_inline(node["note"])}</p>')
    if node.get("leanTreatment"):
        parts.append(f'<p class="note"><b>In Lean</b> {render_inline(node["leanTreatment"])}</p>')
    if node.get("coverageNote"):
        parts.append(f'<p class="note"><b>Lean and the paper</b> '
                     f'{render_inline(node["coverageNote"])}</p>')
    if node.get("statusDetail"):
        parts.append(f'<p class="note"><b>Status</b> {esc(node["statusDetail"])}.</p>')
    if node["needs"]:
        links = ", ".join(link_to(by_id[d]) for d in node["needs"])
        parts.append(f'<p class="deps"><b>Uses</b> {links}</p>')
    if used_by.get(node["id"]):
        links = ", ".join(link_to(by_id[d]) for d in used_by[node["id"]])
        parts.append(f'<p class="deps"><b>Used by</b> {links}</p>')
    if node.get("waitsForNodes"):
        links = ", ".join(link_to(by_id[d]) for d in node["waitsForNodes"])
        parts.append(f'<p class="deps"><b>Lean proof waits for</b> {links}</p>')
    if node.get("waitsForDeclarations"):
        names = ", ".join(f"<code>{esc(short_name(d))}</code>" for d in node["waitsForDeclarations"])
        parts.append(f'<p class="deps"><b>Lean proof waits for the helpers</b> {names}</p>')
    refs = node["leanReferences"]
    if refs:
        items = []
        for r in refs:
            name = esc(r["declaration"])
            if not r["present"]:
                badge = '<span class="badge b-missing">not in the sources</span>'
                where = ""
                code = f"<code>{name}</code>"
            else:
                if r["sorry"]:
                    badge = '<span class="badge b-sorry">sorry</span>'
                elif not r["clean"]:
                    badge = '<span class="badge b-wait">uses sorry</span>'
                elif r["keyword"] in THEOREM_KW:
                    badge = '<span class="badge b-ok">proved</span>'
                else:
                    badge = f'<span class="badge b-def">{esc(r["keyword"])}</span>'
                href = esc(source_link(base, r["path"], r["line"]))
                code = f'<a href="{href}"><code>{name}</code></a>'
                where = f' <span class="where">{esc(r["path"])}:{r["line"]}</span>'
            part = (f' <span class="part">— {render_inline(r["part"])}</span>'
                    if r.get("part") else "")
            tagnote = ""
            if r.get("tagMismatch"):
                tagnote = (f' <span class="badge b-tag" title="The docstring carries another number '
                           f'than the paper">docstring says {esc(r["tag"])}</span>')
            if r["binding"] == "docstring":
                tagnote += ' <span class="badge b-auto" title="Bound through its docstring tag">by tag</span>'
            items.append(f"<li>{code} {badge}{tagnote}{part}{where}</li>")
        parts.append(f'<div class="lean"><b>Lean</b><ul>{"".join(items)}</ul></div>')
    parts.append("</article>")
    return "".join(parts)


def short_name(full):
    return full.split(".", 1)[1] if "." in full else full


def render_list(nodes, sections, base):
    by_id = {n["id"]: n for n in nodes}
    used_by = {}
    for n in nodes:
        for d in n["needs"]:
            used_by.setdefault(d, []).append(n["id"])
    out = []
    for sec in sections:
        members = [n for n in nodes if n["section"] == sec["id"]]
        if not members:
            continue
        counts = count_statuses(members)
        summary = ", ".join(f"{counts[s]} {STATUS_SHORT[s]}" for s in STATUS_ORDER if counts[s])
        number = f'{sec["number"]}. ' if sec.get("number") else ""
        out.append(f'<section class="sec" id="sec-{esc(sec["id"])}">'
                   f'<h2>{esc(number + sec["title"])} <small>{esc(summary)}</small></h2>')
        for n in members:
            out.append(render_card(n, by_id, used_by, base))
        out.append("</section>")
    return "\n".join(out)


def render_legend(nodes):
    counts = count_statuses(nodes)
    items = []
    for s in STATUS_ORDER:
        if not counts[s]:
            continue
        fill, border = COLORS[s]
        items.append(
            f'<button type="button" class="key" data-filter="{STATUS_KEY[s]}" aria-pressed="false">'
            f'<span class="swatch" style="background:{fill};border-color:{border}"></span>'
            f'{esc(STATUS_NAMES[s])} <b>{counts[s]}</b></button>')
    return "".join(items)


def render_progress(nodes):
    provable = [n for n in nodes if n["status"] in (STATUS_PROVED, STATUS_STATED, STATUS_OPEN)]
    counts = count_statuses(provable)
    total = len(provable) or 1
    if counts[STATUS_PROVED] == len(provable):
        return ""                     # nothing is open: no bar
    segs = []
    for s in (STATUS_PROVED, STATUS_STATED, STATUS_OPEN):
        fill, border = COLORS[s]
        pct = 100.0 * counts[s] / total
        segs.append(f'<span style="width:{pct:.2f}%;background:{fill};border-color:{border}" '
                    f'title="{counts[s]} {STATUS_SHORT[s]}"></span>')
    return f'<div class="bar" role="img" aria-label="progress">{"".join(segs)}</div>'


def render_summary(nodes, tree_stats):
    thm = [n for n in nodes if n["kind"] in THEOREM_KINDS]
    c = count_statuses(thm)
    defs = [n for n in nodes if is_definition(n)]
    cd = count_statuses(defs)
    rest = [n for n in nodes if n["kind"] in ("fact", "equation", "remark") and not is_definition(n)]
    cr = count_statuses(rest)
    rows = [
        ("Numbered theorems, lemmas, propositions, corollaries", thm, c),
        ("Definitions", defs, cd),
        ("Displayed facts and remarks", rest, cr),
    ]
    total = count_statuses(nodes)
    # the columns "stated" and "no Lean declaration" appear only when they are not empty
    columns = [(STATUS_PROVED, "proved or defined in Lean")]
    columns += [(s, STATUS_SHORT[s]) for s in (STATUS_STATED, STATUS_OPEN) if total[s]]
    body = []
    for name, group, cnt in rows:
        cells = "".join(f"<td>{cnt[s]}</td>" for s, _ in columns)
        body.append(f"<tr><th>{esc(name)}</th><td>{len(group)}</td>{cells}</tr>")
    head = "".join(f"<th>{esc(title)}</th>" for _, title in columns)
    table = ('<table class="summary"><thead><tr><th></th><th>nodes</th>' + head
             + '</tr></thead><tbody>' + "".join(body) + "</tbody></table>")
    sorry = tree_stats["sorry"]
    lean = (f'<p class="small">Lean sources scanned: {tree_stats["files"]} files, '
            f'{tree_stats["declarations"]} declarations, '
            + (f'{sorry} occurrence{"s" if sorry != 1 else ""} of <code>sorry</code>.'
               if sorry else 'no <code>sorry</code>.')
            + (f' The other nodes: {total[STATUS_NOT_THEOREM]} questions, conjectures and '
               f'problems, {total[STATUS_LITERATURE]} results taken from the literature.')
            + '</p>')
    return table + lean


def is_complete(nodes, tree_stats):
    counts = count_statuses(nodes)
    return not counts[STATUS_STATED] and not counts[STATUS_OPEN] and not tree_stats["sorry"]


def render_state(nodes, tree_stats):
    """The sentence at the top of the page; it follows the scanned sources."""
    counts = count_statuses(nodes)
    if is_complete(nodes, tree_stats):
        return ('<b>The formalization is complete.</b> Every numbered statement and every '
                'definition of the paper is a node below, with the Lean declarations that '
                'formalize it; the Lean sources contain no <code>sorry</code>.')
    left = []
    if counts[STATUS_STATED]:
        left.append(f'{counts[STATUS_STATED]} stated with <code>sorry</code>')
    if counts[STATUS_OPEN]:
        left.append(f'{counts[STATUS_OPEN]} without a Lean declaration')
    if not left:
        left.append(f'{tree_stats["sorry"]} <code>sorry</code> in supporting declarations')
    return ('<b>The formalization is not complete in the scanned sources</b> ('
            + ", ".join(left) + '). Every numbered statement and every definition of the '
            'paper is a node below; its colour gives the state of its Lean declarations.')


def render_notes(nodes, report, checks, base, meta, tree_stats):
    by_id = {n["id"]: n for n in nodes}
    out = []
    out.append("<h2>How the statuses are computed</h2>")
    out.append(
        "<p>Every node is bound to Lean declarations by name in <code>statements.json</code>, "
        "or through the bold tag that opens a declaration's docstring (for example "
        "<code>**Lemma 2.1**</code>). <code>build.py</code> scans the Lean sources as text: "
        "comments, docstrings and strings are removed, each <code>sorry</code> is attributed to "
        "the declaration that contains it, and a declaration that mentions another one of this "
        "repository inherits its <code>sorry</code>. A node is <b>proved</b> if its "
        "declarations are present and free of <code>sorry</code> in this transitive sense, and "
        "for a theorem, lemma, proposition or corollary at least one of them is a theorem; a "
        "definition with this status is shown as “defined in Lean”. A node would be shown as "
        "<b>stated</b> if a <code>sorry</code> remained in its declarations or below them, and "
        "as having <b>no Lean declaration</b> if none of its declarations were found. "
        "Questions, conjectures and problems are <b>not theorems</b>, and the cited results "
        "are <b>literature</b>.</p>")
    if is_complete(nodes, tree_stats):
        out.append(
            "<p>In the scanned sources every node is proved or defined, and no "
            "<code>sorry</code> occurs. The scan does not replace the compiler. The "
            "authoritative check is <code>lake build</code> together with "
            "<code>checks/Axioms.lean</code>, which prints the axioms behind the main results; "
            "continuous integration accepts only <code>propext</code>, "
            "<code>Classical.choice</code> and <code>Quot.sound</code>.</p>")
    else:
        out.append(
            "<p>The scan does not replace the compiler: the authoritative check is "
            "<code>lake build</code> together with the axiom check "
            "<code>checks/Axioms.lean</code> in continuous integration.</p>")
    notes = meta.get("leanNotes", [])
    partial = [n for n in nodes if n.get("coverageNote")]
    if notes or partial:
        out.append("<h2>The Lean statements and the paper</h2>")
        if notes:
            out.append("<ul>" + "".join(f"<li>{render_inline(t)}</li>" for t in notes) + "</ul>")
        if partial:
            out.append("<p>Statements whose Lean form covers a part or a variant of the "
                       "printed statement:</p><ul>")
            for n in partial:
                out.append(f"<li>{link_to(n)}: {render_inline(n['coverageNote'])}</li>")
            out.append("</ul>")
    if report["tagMismatches"]:
        out.append("<h2>Docstring numbers that differ from the paper</h2>"
                   "<p>These declarations are bound by name. Their docstrings carry the "
                   "number of another statement of the printed paper.</p><ul>")
        for t in report["tagMismatches"]:
            href = esc(source_link(base, t["path"], t["line"]))
            out.append(f'<li><a href="{href}"><code>{esc(short_name(t["declaration"]))}</code></a>: '
                       f'docstring “{esc(t["tag"])}”, paper {link_to(by_id[t["node"]])}</li>')
        out.append("</ul>")
    if checks["sectionwiseEquationTags"]:
        tags = sorted({(e["tag"], e["path"]) for e in checks["sectionwiseEquationTags"]})
        out.append("<h2>Equation numbers in comments</h2><p>The paper numbers its displayed "
                   "equations (1)–(53) through all sections. These comments use section-wise "
                   "numbers, which do not occur in the paper:</p><ul>")
        for tag, path in tags:
            out.append(f"<li><code>{esc(tag)}</code> in <code>{esc(path)}</code></li>")
        out.append("</ul>")
    if checks["danglingReferences"]:
        out.append("<h2>Names in comments that the sources do not contain</h2><ul>")
        for d in checks["danglingReferences"]:
            href = esc(source_link(base, d["path"], d["line"]))
            out.append(f'<li><code>{esc(d["name"])}</code>, mentioned in '
                       f'<a href="{href}"><code>{esc(d["path"])}:{d["line"]}</code></a></li>')
        out.append("</ul>")
    if report["unknownTags"]:
        out.append("<h2>Tagged declarations that are not bound</h2><p>Their docstring tag "
                   "is the label of no node.</p><ul>")
        for t in report["unknownTags"]:
            out.append(f'<li><code>{esc(t["declaration"])}</code> ({esc(t["path"])}:{t["line"]}): '
                       f'no node carries the label “{esc(t["tag"])}”</li>')
        out.append("</ul>")
    if report["unboundWithSorry"] or report["looseSorry"]:
        out.append("<h2>Supporting declarations with sorry</h2><p>These belong to no node of "
                   "the paper; statements that use them stay “stated” until they are proved.</p><ul>")
        for t in report["unboundWithSorry"]:
            href = esc(source_link(base, t["path"], t["line"]))
            out.append(f'<li><a href="{href}"><code>{esc(short_name(t["declaration"]))}</code></a> '
                       f'<span class="where">{esc(t["path"])}:{t["line"]}</span></li>')
        for t in report["looseSorry"]:
            out.append(f'<li><code>{esc(t["command"])}</code> without a name '
                       f'<span class="where">{esc(t["path"])}:{t["line"]}</span></li>')
        out.append("</ul>")
    missing = report["missing"]
    if missing:
        out.append("<h2>Bindings whose declaration is missing</h2><p>Named in "
                   "<code>statements.json</code>, not present in the scanned sources:</p><ul>")
        for t in missing:
            out.append(f'<li><code>{esc(short_name(t["declaration"]))}</code> → '
                       f'{link_to(by_id[t["node"]])}</li>')
        out.append("</ul>")
    if report["autoBound"]:
        out.append("<h2>Declarations bound through their docstring tag</h2><ul>")
        for t in report["autoBound"]:
            out.append(f'<li><code>{esc(short_name(t["declaration"]))}</code> → '
                       f'{link_to(by_id[t["node"]])}</li>')
        out.append("</ul>")
    return "\n".join(out)


def edition_line(tree: "LeanTree"):
    """A line that depends on the scanned sources only, so that `--check` is meaningful."""
    digest = hashlib.sha256()
    for rel in sorted(tree.files):
        digest.update(rel.encode("utf-8") + b"\0")
        digest.update((tree.root / rel).read_bytes())
    return (f"Built from {len(tree.files)} Lean files with {len(tree.decls)} declarations; "
            f"fingerprint of the sources {digest.hexdigest()[:12]}")


def build_page(nodes, report, checks, meta, svgs, tree_stats, edition):
    base = meta.get("sourceBase", "../")
    template = TEMPLATE.read_text(encoding="utf-8")
    index = {n["id"]: k for k, n in enumerate(nodes)}
    data = {
        "nodes": [{"id": n["id"], "s": STATUS_KEY[n["status"]],
                   "n": [index[d] for d in n["needs"]]} for n in nodes],
    }
    payload = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("<", "\\u003c")
    views = (
        '<button type="button" class="seg" data-graph="statements" aria-pressed="true">'
        f'Numbered statements <b>{svgs["statements"][1]}</b></button>'
        '<button type="button" class="seg" data-graph="all" aria-pressed="false">'
        f'All nodes <b>{svgs["all"][1]}</b></button>')
    dag = (f'<div class="graphwrap" data-graph="statements">{svgs["statements"][0]}</div>'
           f'<div class="graphwrap" data-graph="all" hidden>{svgs["all"][0]}</div>')
    paper = ""
    if meta.get("paperFile"):
        # The relative link is right for a page that sits in blueprint/ beside paper/. When the
        # links to the sources are absolute, the same base gives a second address of the paper;
        # the page uses it if it is served from another place (see template.html).
        fallback = ""
        target = meta["paperFile"]
        if re.match(r"https?://", base) and target.startswith("../"):
            fallback = f' data-fallback="{esc(base + target[3:])}"'
        paper = f' <a id="paperlink" href="{esc(target)}"{fallback}>Paper (PDF)</a>.'
    replacements = {
        "<!--BLUEPRINT_TITLE-->": esc(meta["title"]),
        "<!--BLUEPRINT_PAPER-->": esc(meta.get("paper", "")) + paper,
        "<!--BLUEPRINT_STATE-->": render_state(nodes, tree_stats),
        "<!--BLUEPRINT_PROGRESS-->": render_progress(nodes),
        "<!--BLUEPRINT_LEGEND-->": render_legend(nodes),
        "<!--BLUEPRINT_SUMMARY-->": render_summary(nodes, tree_stats),
        "<!--BLUEPRINT_VIEWS-->": views,
        "<!--BLUEPRINT_DAG-->": dag,
        "<!--BLUEPRINT_LIST-->": render_list(nodes, meta["sections"], base),
        "<!--BLUEPRINT_NOTES-->": render_notes(nodes, report, checks, base, meta, tree_stats),
        "<!--BLUEPRINT_EDITION-->": esc(edition),
        "/*BLUEPRINT_DATA*/": payload,
    }
    for key, value in replacements.items():
        if key not in template:
            raise SystemExit(f"template.html: placeholder {key} is missing")
        template = template.replace(key, value)
    return template


# ----------------------------------------------------------------------------------------
# Optional: compare the registry with the paper
# ----------------------------------------------------------------------------------------

STATEMENT_ENVS = ("theorem", "proposition", "lemma", "corollary", "definition", "question",
                  "conjecture", "problem")


def read_aux(aux_path: Path):
    """The printed number of every label of the paper."""
    aux = aux_path.read_text(encoding="utf-8")
    return {m.group(1): m.group(2) for m in
            re.finditer(r"\\newlabel\{([^}@]+)\}\{\{([^}]*)\}", aux)}


KIND_MENTION = re.compile(
    r"\b(Theorem|Lemma|Proposition|Corollary|Definition|Question|Conjecture|Problem)s?\s+"
    r"(\d+\.\d+(?:\s*(?:\([a-z]+\))?(?:\s*,|\s+and|\s*–|\s+to)\s*\d+\.\d+)*)")
LABEL_MENTION = re.compile(r"[a-z]+:[A-Za-z][A-Za-z0-9-]*")
LINE_MENTION = re.compile(r"\b[Ll]ines?\s+\d{3,}(?:\s*–\s*\d+)?")


def comment_audit(tree: "LeanTree", registry, printed):
    """Comments of the Lean sources that do not cite the printed paper by its numbers.

    Reported: a statement cited with the wrong kind or with a number that the paper does not
    have, a displayed equation cited by its LaTeX label alone, and line numbers of the TeX
    source (they move with every edit of the paper).
    """
    kind_of = {n["number"]: NUMBERED_KINDS[n["kind"]] for n in registry["nodes"]
               if n["kind"] in NUMBERED_KINDS and n.get("number")}
    found = []
    for rel, info in sorted(tree.files.items()):
        src = (tree.root / rel).read_text(encoding="utf-8")
        for start, body in info["comments"]:
            def where(m):
                return f"{rel}:{src.count(chr(10), 0, start) + 1 + body.count(chr(10), 0, m.start())}"
            for m in KIND_MENTION.finditer(body):
                for number in re.findall(r"\d+\.\d+", m.group(2)):
                    have = kind_of.get(number)
                    if have is None:
                        found.append(f"{where(m)}: {m.group(1)} {number} is not a statement "
                                     f"of the paper")
                    elif have != m.group(1):
                        found.append(f"{where(m)}: cites {m.group(1)} {number}; the paper "
                                     f"has {have} {number}")
            for m in LABEL_MENTION.finditer(body):
                number = printed.get(m.group(0), "")
                if re.fullmatch(r"\d+", number) \
                        and f"({number})" not in body[max(0, m.start() - 14):m.start()]:
                    found.append(f"{where(m)}: cites the equation label {m.group(0)}; the "
                                 f"paper prints ({number})")
            for m in LINE_MENTION.finditer(body):
                found.append(f"{where(m)}: cites line numbers of the TeX source "
                             f"(“{' '.join(m.group(0).split())}”)")
    return found


def paper_audit(registry, tex_path: Path, aux_path: Path | None):
    """Check printed numbers against the .aux file and cited results against `needs`."""
    tex = tex_path.read_text(encoding="utf-8").split("\n")
    problems, notes = [], []
    nodes = registry["nodes"]
    by_id = {n["id"]: n for n in nodes}
    owner = {}
    for n in nodes:
        owner[n["id"]] = n["id"]
        for alias in n.get("aliases", []):
            owner[alias] = n["id"]
    if aux_path and aux_path.is_file():
        printed = read_aux(aux_path)
        for n in nodes:
            if n["id"] in printed and n.get("number"):
                want = printed[n["id"]]
                have = n["number"]
                if n["kind"] == "equation":
                    ok = f"({want})" in have or f"({want})–" in have or have.startswith(f"({want})")
                else:
                    ok = have == want
                if not ok:
                    problems.append(f"{n['id']}: registry number {have}, paper prints {want}")
        for label, number in printed.items():
            if re.fullmatch(r"\d+\.\d+", number) and not label.startswith("sec") \
                    and label not in owner and not label.endswith("sec-anchors"):
                problems.append(f"paper statement {label} ({number}) has no node")
    else:
        problems.append("no .aux file: printed numbers were not compared")
    start = next(k for k, l in enumerate(tex) if "\\begin{document}" in l)
    env_re = re.compile(r"\s*\\begin\{(%s)\}" % "|".join(STATEMENT_ENVS))
    line_owner, last = {}, None
    i = start
    while i < len(tex):
        m = env_re.match(tex[i])
        if m:
            j = i
            while f"\\end{{{m.group(1)}}}" not in tex[j]:
                j += 1
            lab = re.search(r"\\label\{([^}]+)\}", "\n".join(tex[i:j + 1]))
            last = lab.group(1) if lab else None
            for k in range(i, j + 1):
                line_owner[k] = ("statement", last)
            i = j + 1
            continue
        m = re.match(r"\s*\\begin\{proof\}(\[(.*)\])?", tex[i])
        if m:
            owners = [last]
            if m.group(2):
                named = re.findall(r"\\(?:[cC]?ref)\{([^}]+)\}", m.group(2))
                if named:
                    owners = [x.strip() for part in named for x in part.split(",")]
            j, depth = i, 0
            while True:
                depth += tex[j].count("\\begin{proof}") - tex[j].count("\\end{proof}")
                if depth == 0:
                    break
                j += 1
            for k in range(i, j + 1):
                line_owner[k] = ("proof", tuple(owners))
            i = j + 1
            continue
        i += 1
    # labels of equations inside statements and proofs belong to that statement
    for k, (kind, own) in line_owner.items():
        for lab in re.findall(r"\\label\{([^}]+)\}", tex[k]):
            owners = own if isinstance(own, tuple) else (own,)
            if owners[0] and lab != owners[0]:
                owner.setdefault(lab, owner.get(owners[0], owners[0]))
    cited, quoted = {}, {}
    for k, (kind, own) in line_owner.items():
        owners = own if isinstance(own, tuple) else (own,)
        line = re.sub(r"\\begin\{proof\}\[.*\]", "", tex[k])
        for m in re.finditer(r"\\(?:[cC]?ref|eqref)\{([^}]+)\}", line):
            for lab in m.group(1).split(","):
                for o in owners:
                    if o:
                        (cited if kind == "proof" else quoted).setdefault(o, set()).add(lab.strip())
    anc = ancestors_of(nodes)
    for where, table in (("proof", cited), ("statement", quoted)):
        for stmt, labs in sorted(table.items()):
            if stmt not in by_id:
                continue
            for lab in sorted(labs):
                if lab.startswith("sec:") or lab.endswith("sec-anchors"):
                    continue
                target = owner.get(lab)
                if target is None:
                    problems.append(f"{stmt}: its {where} cites {lab}, which no node covers")
                elif target != stmt and target not in by_id[stmt]["needs"]:
                    if where == "statement":
                        # quoting another statement's hypotheses is not a dependency
                        notes.append(f"{stmt}: its statement mentions {target}, "
                                     f"which is not among its needs")
                        continue
                    note = " (reached through other dependencies)" if target in anc[stmt] else ""
                    problems.append(
                        f"{stmt}: its proof cites {lab} -> {target}, not in its needs{note}")
    return problems, notes


# ----------------------------------------------------------------------------------------
# Main
# ----------------------------------------------------------------------------------------

def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--root", type=Path, default=REPO,
                    help="checkout whose Lean sources are scanned (default: the repository)")
    ap.add_argument("--out", type=Path, default=HERE,
                    help="where the generated files go (default: this folder)")
    ap.add_argument("--source-base", help="prefix of links to Lean files (default: meta.sourceBase)")
    ap.add_argument("--check", action="store_true",
                    help="do not write; exit 1 if the generated files are out of date")
    ap.add_argument("--paper-audit", nargs="+", metavar=("TEX", "AUX"),
                    help="compare the registry with the paper source (and its .aux file)")
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args(argv)

    registry = load_registry()
    meta = registry["meta"]
    lib = meta["leanLibrary"]
    args.out = args.out.resolve()
    if args.source_base:
        meta["sourceBase"] = args.source_base
    elif args.out != HERE:
        # relative links are written for a page that sits in blueprint/
        up = os.path.relpath(HERE, args.out).replace(os.sep, "/") + "/"
        for key in ("sourceBase", "paperFile"):
            if meta.get(key) and not re.match(r"[a-z]+://|/", meta[key]):
                meta[key] = up + meta[key]

    if args.paper_audit:
        tex = Path(args.paper_audit[0])
        aux = Path(args.paper_audit[1]) if len(args.paper_audit) > 1 else None
        problems, notes = paper_audit(registry, tex, aux)
        for p in notes:
            print("note:", p)
        for p in problems:
            print("audit:", p)
        print(f"paper audit: {len(problems)} problem{'s' if len(problems) != 1 else ''}, "
              f"{len(notes)} note{'s' if len(notes) != 1 else ''}")
        if aux and aux.is_file():
            # the comments of the Lean sources are not part of the registry: listed, not counted
            cited = comment_audit(LeanTree(args.root.resolve(), lib), registry, read_aux(aux))
            for line in cited:
                print("lean comment:", line)
            print(f"Lean comments that do not cite the printed numbers: {len(cited)}")
        return 1 if problems else 0

    tree = LeanTree(args.root.resolve(), lib)
    nodes, report = bind(registry, tree)
    checks = source_checks(tree, lib)
    tree_stats = {"files": len(tree.files), "declarations": len(tree.decls),
                  "sorry": tree.sorry_count()}

    dots, svgs = {}, {}
    for view in ("statements", "all"):
        dot_source, n_nodes, n_edges = graph_dot(nodes, view, meta["sections"])
        dots[view] = dot_source
        svgs[view] = (render_svg(dot_source), n_nodes, n_edges)

    counts = count_statuses(nodes)
    edition = edition_line(tree)
    out_meta = dict(meta)
    out_meta.update({
        "generatedBy": "blueprint/build.py",
        "edition": edition,
        "counts": counts,
        "countsByKind": {
            kind: count_statuses([n for n in nodes if n["kind"] == kind])
            for kind in KIND_NAMES if any(n["kind"] == kind for n in nodes)},
        "arrows": sum(len(n["needs"]) for n in nodes),
        "lean": tree_stats,
        "report": dict(report, **checks),
    })
    out_meta["complete"] = is_complete(nodes, tree_stats)
    data = {"meta": out_meta, "nodes": nodes}
    page = build_page(nodes, report, checks, meta, svgs, tree_stats, edition)

    outputs = {
        "milestones.json": json.dumps(data, ensure_ascii=False, indent=2) + "\n",
        "dependency_graph.dot": dots["all"],
        "dependency_graph.svg": svgs["all"][0],
        "dependency_graph_statements.svg": svgs["statements"][0],
        "index.html": page,
    }
    stale = []
    for name, content in outputs.items():
        path = args.out / name
        old = path.read_text(encoding="utf-8") if path.is_file() else None
        if old != content:
            stale.append(name)
            if not args.check:
                args.out.mkdir(parents=True, exist_ok=True)
                path.write_text(content, encoding="utf-8")

    if not args.quiet:
        total = len(nodes)
        print(f"{total} nodes, {out_meta['arrows']} dependencies; "
              + ", ".join(f"{counts[s]} {STATUS_SHORT[s]}" for s in STATUS_ORDER))
        thm = count_statuses([n for n in nodes if n["kind"] in THEOREM_KINDS])
        print(f"numbered theorems/lemmas/propositions/corollaries: {sum(thm.values())}; "
              f"{thm[STATUS_PROVED]} proved, {thm[STATUS_STATED]} stated, "
              f"{thm[STATUS_OPEN]} {STATUS_SHORT[STATUS_OPEN]}")
        print(f"Lean: {tree_stats['files']} files, {tree_stats['declarations']} declarations, "
              f"{tree_stats['sorry']} sorry")
        for w in markup_warnings(nodes):
            print("warning:", w)
        for t in report["tagMismatches"]:
            print(f"note: {short_name(t['declaration'])} is bound to {t['label']}; "
                  f"its docstring says {t['tag']}")
        for t in report["unknownTags"]:
            print(f"warning: {t['declaration']} has the tag {t['tag']}, which no node carries")
        for t in report["autoBound"]:
            print(f"note: {short_name(t['declaration'])} bound to {t['node']} by its tag {t['tag']}")
        for t in report["missing"]:
            print(f"warning: {t['declaration']} (node {t['node']}) is not in the sources")
        for t in checks["danglingReferences"]:
            print(f"warning: {t['path']}:{t['line']} mentions {t['name']}, "
                  f"which is neither a module nor a declaration")
        for n in nodes:
            if n["status"] in (STATUS_STATED, STATUS_OPEN):
                print(f"warning: {n['id']} is {STATUS_SHORT[n['status']]}"
                      + (f" ({n['statusDetail']})" if n.get("statusDetail") else ""))
        print("complete: every node is proved or defined, no sorry" if out_meta["complete"]
              else "NOT complete")
        if args.check:
            print("up to date" if not stale else "out of date: " + ", ".join(stale))
        else:
            print("written: " + (", ".join(stale) if stale else "nothing changed"))
    return 1 if (args.check and stale) else 0


if __name__ == "__main__":
    sys.exit(main())
