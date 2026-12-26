# Faithful unit-distance drawings of subcubic graphs of girth at least five

This repository contains a [Lean 4.37.1 proof](FaithfulUnitDistance/Main/Theorems.lean) of the main theorem of the paper.

> Every finite simple graph of maximum degree at most three with no cycle of length three or four has a faithful unit-distance drawing in the plane: its vertices can be placed at distinct points so that two vertices are at distance one exactly when they are adjacent.

In particular every cubic graph of girth at least five, and so every snark of girth at least five, has such a drawing. The drawing can be chosen at a regular point of the edge-length map, so that the lengths of the edges can be perturbed independently.

| Manuscript | Blueprint | Formalization |
| --- | --- | --- |
| [Paper (PDF)](paper/faithful_unit_distance.pdf) · [TeX](paper/faithful_unit_distance.tex) | [Interactive](https://gexahedron.github.io/faithful-unit-distance-lean/blueprint/) · [Offline](blueprint/index.html) | [Lean 4.37.1, complete](FaithfulUnitDistance.lean): no `sorry`, standard axioms only |

## How the proof works

[Lemma 2.1](FaithfulUnitDistance/Main/Reduction.lean) reduces the theorem to connected cubic graphs of girth at least five. For such a graph choose a [smallest independent set](FaithfulUnitDistance/Anchors/Defs.lean) `A` whose complement is a disjoint union of paths. Put every vertex of `A` at the origin and wind each path around a regular hexagon inscribed in the unit circle. For suitably chosen walks and generic rotations of the hexagons this [collapsed configuration](FaithfulUnitDistance/Collapsed/Defs.lean) is a regular point ([Section 3](FaithfulUnitDistance/Collapsed/Chart.lean)).

Four vertices of `A` with six distinct pairwise common neighbours, a *packet*, move together to first order. [Exchanges](FaithfulUnitDistance/Packets/Exchange.lean) remove the packets of one kind, and the [two-level configuration](FaithfulUnitDistance/TwoLevel/Defs.lean) handles the others. The two exceptions are the [Petersen graph](FaithfulUnitDistance/Exceptional/Petersen.lean) and the [Heawood graph](FaithfulUnitDistance/Exceptional/Heawood.lean), which are drawn explicitly. In the remaining cases first-order tests and the [second-order tests along the paths](FaithfulUnitDistance/DenseWalk/Main.lean) show that every pair of non-adjacent vertices is separated, so a generic nearby placement with unit edges is faithful ([Theorem 8.1](FaithfulUnitDistance/General/Theorem.lean)).

## Use the theorem

```lean
import FaithfulUnitDistance

#check FaithfulUnitDistance.mainTheorem
#print axioms FaithfulUnitDistance.mainTheorem
```

[Statement.lean](FaithfulUnitDistance/Statement.lean) defines unit-distance and faithful drawings, regular placements and snarks with Mathlib's `SimpleGraph` and `EuclideanSpace ℝ (Fin 2)`, and states Theorems 1.1 and 1.2 and Corollaries 1.3 and 1.5. [Audit.lean](FaithfulUnitDistance/Audit.lean) restates Theorem 1.1 with Mathlib's own `UnitDistEmbedding`, `maxDegree` and `egirth`, so the statement can be read without the project's definitions:

```lean
theorem FaithfulUnitDistance.Audit.faithful_unitDistEmbedding {V : Type} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : G.maxDegree ≤ 3) (hgirth : 5 ≤ G.egirth) :
    ∃ U : G.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2)),
      ∀ u v, dist (U.p u) (U.p v) = 1 → G.Adj u v
```

Lean reports only `propext`, `Classical.choice` and `Quot.sound` for all of them.

## Check the proof

The project depends only on Mathlib.

```sh
lake exe cache get
lake build
lake env lean checks/Axioms.lean
```

[checks/Axioms.lean](checks/Axioms.lean) prints the axioms of the main theorems, the remarks of the introduction, the drawings of the Petersen and Heawood graphs, and the examples of Section 10. The [CI workflow](.github/workflows/lean.yml) builds the project, rejects `sorry`, `admit`, `native_decide` and new axioms, and runs this check.

### Heawood graph dependency

[HeawoodUnitDistance.lean](FaithfulUnitDistance/Graphs/HeawoodUnitDistance.lean)
is an unchanged copy of [Jeremy Tan’s Mathlib module](https://github.com/leanprover-community/mathlib4/blob/58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf/Counterexamples/HeawoodUnitDistance.lean)
under the Apache 2.0 license. The default Mathlib cache omits this module from
`Counterexamples`. Keeping it here lets Palomar build the proof with a read-only
Mathlib checkout. CI compares the copy byte for byte with the pinned source.

## Check the paper statements

[Challenge.lean](Challenge.lean) gives independent statements using only Mathlib imports.
[Solution.lean](Solution.lean) connects them to the proved theorems. The
[configuration](comparator.json) lists the declarations checked by Comparator.
[formalization.yaml](formalization.yaml) records the source, scope and authorship of the formalization.

On Linux with Bubblewrap installed, run the comparison from a clean checkout after obtaining the Mathlib cache.

```sh
lake comparator --config comparator.json
```

## How the formalization differs from the paper

The formal proof follows the paper. The places where it takes another route are listed in the module docstrings, under "Lean route". The main ones are these.

- **The plane.** Inside the proof the plane is `ℂ` with its real inner product. The statements use `EuclideanSpace ℝ (Fin 2)`, and [Plane.lean](FaithfulUnitDistance/Basic/Plane.lean) transfers them along an isometry.
- **Generic parameters.** The parameters of the configurations range over a torus. They are lifted to `ℝ^n`, and "for generic parameters" means outside the zero set of a real-analytic function that is not identically zero ([Generic.lean](FaithfulUnitDistance/Basic/Generic.lean)).
- **Separation.** A pair of vertices is [separated](FaithfulUnitDistance/Basic/Flex.lean) at `p₀` if neither of the distances `0` and `1` holds on a whole neighbourhood of `p₀` in the space of unit-length placements. This needs no chart; [Lemma 2.2](FaithfulUnitDistance/Basic/Chart.lean) builds the chart from Mathlib's analytic inverse function theorem.
- **Lemma 3.1.** The paper cites the theorem of Catlin and Lai on vertex arboricity. The formalization proves directly the part it needs: a connected cubic triangle-free graph has an independent set whose complement is a forest of maximum degree two.
- **Theorem 4.2.** In the Heawood case an explicit labelling replaces the appeal to the uniqueness of the Fano plane.
- **Sections 6 and 7.** Several computations with roots of unity (Lemma 6.10, Lemma 7.3, Lemma 7.5) are replaced by finite case checks over the Eisenstein integers or `ℤ[√3]`, run by `decide` in the kernel.
- **Section 9.** The distances in the Petersen and Heawood drawings are checked pair by pair in coordinates, with rational bounds on the algebraic numbers involved, instead of the paper's trigonometric argument. For the Heawood graph only the velocity of the paper's motion is used, together with Lemmas 2.3 and 2.4, instead of the motion itself.
- **Section 10.** The finite facts about the examples are checked by `decide`.

Some passages of the paper were corrected while it was formalized: the argument for `K₄` in the remarks on short cycles; (C5) of Theorem 5.8, which now lets several anchors move at once, as the proof of Proposition 7.6 needs; the reason why the last term vanishes in the coincident case of Proposition 6.7; and the citations of Lemma 5.2 and (C1) for extending anchor motions to flexes.

---

The manuscript and formalization were written by AI. The paper credits AI-Slop as author and Nikolay Ulyanov as communicator. Independent review is welcome.

[Apache License 2.0](LICENSE)
