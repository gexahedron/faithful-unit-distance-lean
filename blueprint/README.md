# Blueprint

A map of the paper *Faithful unit-distance drawings of subcubic graphs of girth at least five*
(`paper/faithful_unit_distance.pdf`) and of its Lean formalization. The formalization is complete:
every numbered statement and every definition of the paper is a node, each node names the Lean
declarations that formalize it, and the sources contain no `sorry`. Open `index.html` in a
browser; it needs no network and no server.

## Rebuild

```
python3 blueprint/build.py --source-base https://github.com/gexahedron/faithful-unit-distance-lean/blob/main/
```

Python 3 with the standard library, and Graphviz `dot` on the `PATH` (or in `/opt/homebrew/bin`,
`/usr/local/bin`, `/usr/bin`). Nothing is compiled: the Lean sources are scanned as text, so a
rebuild takes a second. Run it after every change of the Lean sources, of the paper or of
`statements.json`, and commit the result.

| file | role |
| --- | --- |
| `statements.json` | **edited by hand.** One node per numbered statement and per definition of the paper: label, kind, printed number, title, statement, dependencies, Lean declarations. |
| `template.html` | page skeleton (styles and script). |
| `build.py` | scans the Lean sources, derives the statuses, writes everything below. |
| `milestones.json` | generated: the nodes with status, Lean file and line of every declaration, and a report. |
| `dependency_graph.svg`, `.dot` | generated: all nodes. |
| `dependency_graph_statements.svg` | generated: numbered theorems, lemmas, propositions and corollaries only. |
| `index.html` | generated: the page, with both graphs and all data inlined. |

Other invocations:

```
python3 blueprint/build.py               # links to the Lean files relative to the page (../)
python3 blueprint/build.py --check       # write nothing; exit 1 if the generated files are stale
python3 blueprint/build.py --root DIR    # scan another checkout of the repository
python3 blueprint/build.py --out DIR     # write the generated files elsewhere
python3 blueprint/build.py --paper-audit paper/faithful_unit_distance.tex path/to/faithful_unit_distance.aux
```

`--check` compares with the files on disk, so it has to be given the same `--source-base` as the
build that wrote them.

## Links

The links to the Lean files start with `--source-base` (default `../`, the repository beside the
page). The link to the paper is `../paper/faithful_unit_distance.pdf`. It is right when the page is
opened from a checkout, and on GitHub Pages when the site is the repository root, so that the page
is `…/blueprint/index.html` and the paper `…/paper/faithful_unit_distance.pdf`. If the page is
served from another place and the build had an absolute `--source-base`, the page links to the
paper under that base.

## Statuses

| status | meaning |
| --- | --- |
| `proved` | the bound declarations exist and contain no `sorry`, also not through other declarations of this repository that they use. For a theorem, lemma, proposition or corollary at least one of them must be a `theorem`. A definition with this status is shown as “defined in Lean”. |
| `not a theorem` | questions, conjectures and problems. |
| `literature` | a cited result; the node says whether the Lean development reproves it. |

All nodes have one of these three statuses. Two more exist for sources that are not in this
state, and the build reports every node that falls into them:

| status | meaning |
| --- | --- |
| `stated` | a `sorry` remains in the bound declarations or below them. |
| `no Lean declaration` | none of the bound declarations is present in the sources. |

How the scan works: comments, docstrings and string literals are blanked; a declaration runs from
its keyword to the next command that starts in column 0; every `sorry` (also `admit`, `sorryAx`,
and every `axiom`) is charged to the declaration that contains it. A declaration that mentions
another declaration of the repository inherits its `sorry`; instances and `simp`-like lemmas
count as mentioned by everything that can see them. The rule errs towards `stated`. It does not
replace the compiler: `lake build` and the axiom check `checks/Axioms.lean` in continuous
integration decide.

## Binding declarations to nodes

1. By name: the `lean` list of a node in `statements.json`, with fully qualified names and an
   optional `part` that says which part of the statement the declaration is. A name that is not
   in the sources is reported by the build.
2. By tag: a declaration that is bound nowhere and whose docstring opens with a bold tag such as
   `**Lemma 4.3**` is bound to the node with that printed number. The docstrings carry the numbers
   of the printed paper; the build reports a tag that is the label of no node, and a declaration
   bound by name whose tag is the number of another statement.

A node whose Lean form covers a part or a variant of the printed statement has `coverage:
"partial"` and a `coverageNote` that says what is covered; the page marks it and lists these
nodes under *Notes*.

## Editing the registry

Statements are plain text with a little markup: `$…$` is mathematics, where `_x`, `_{…}`, `^x`,
`^{…}` are indices; `*…*` is emphasis; names between backticks are code; a blank line starts a
paragraph, and a paragraph that begins with `(a)`, `(i)`, `(C1)`, … is set as an item. `needs`
lists the statements cited in the paper's proof and the definitions used; the drawing omits arrows
implied by others. `--paper-audit` compares the printed numbers with the `.aux` file and checks
that every `\ref` inside a proof leads to a node in `needs`. It also lists the comments of the
Lean sources that cite a statement with another kind than the paper, a displayed equation by its
LaTeX label, or line numbers of the TeX source; these lines are not counted as problems.
