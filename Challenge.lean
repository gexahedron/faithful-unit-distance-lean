module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.UnitDistance.Basic

/-!
# Faithful unit-distance drawings of subcubic graphs of girth at least five

A unit-distance drawing places distinct vertices at distinct points of the Euclidean
plane and gives every edge length one. Faithfulness requires the converse as well.
Straight segments representing edges may cross.

We compare Theorems 1.1 and 1.2 and Corollaries 1.3 and 1.5, including the answer
to Question 1.4 about proper snarks. All graphs are finite and simple. The condition
`5 ≤ G.egirth` excludes triangles and four-cycles and allows forests. Neither
connectivity nor the presence of a cycle is required for the two main theorems.

Regularity allows the edge lengths to vary independently while all nonedges stay
away from unit distance. The local manifold dimension and the questions about
shorter cycles and higher degrees lie outside this comparison.
-/

@[expose] public section

namespace FaithfulUnitDistance

open SimpleGraph

/-- The Euclidean plane, with its usual distance. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {V : Type*} (G : SimpleGraph V)

/-- The squared length of the segment joining the two vertices of an unordered pair. -/
noncomputable def squaredEdgeLength (p : V → Plane) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => ‖p u - p v‖ ^ 2, fun u v => by simp only [norm_sub_rev]⟩ e

/-- The vector of squared lengths, indexed by the edges of the graph. -/
noncomputable def squaredEdgeLengths (p : V → Plane) : G.edgeSet → ℝ :=
  fun e => squaredEdgeLength p e.1

end FaithfulUnitDistance

namespace FaithfulUnitDistance.Palomar

open SimpleGraph

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Theorem 1.1.** Every subcubic graph of girth at least five admits a faithful
unit-distance drawing in the plane. Mathlib's `UnitDistEmbedding` includes injectivity
and unit edge lengths. The displayed implication rules out any extra unit distances. -/
theorem theorem_1_1 (hdeg : G.maxDegree ≤ 3) (hgirth : 5 ≤ G.egirth) :
    ∃ U : G.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2)),
      ∀ u v, dist (U.p u) (U.p v) = 1 → G.Adj u v := by sorry

/-- **Theorem 1.2.** One can choose the drawing to be regular, meaning that the real
Fréchet derivative of the squared-edge-length map at the placement is surjective. -/
theorem theorem_1_2 [DecidableEq V] (hdeg : G.maxDegree ≤ 3) (hgirth : 5 ≤ G.egirth) :
    ∃ U : G.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2)),
      (∀ u v, dist (U.p u) (U.p v) = 1 → G.Adj u v) ∧
      Function.Surjective (fderiv ℝ (squaredEdgeLengths G) U.p) := by sorry

/-- **Corollary 1.3.** All assignments of edge lengths in one open interval about one
are realised by injective placements. The same interval excludes every distance
between distinct nonadjacent vertices. -/
theorem corollary_1_3 (hdeg : G.maxDegree ≤ 3) (hgirth : 5 ≤ G.egirth) :
    ∃ ε > 0, ∀ ℓ : G.edgeSet → ℝ, (∀ e, |ℓ e - 1| < ε) →
      ∃ p : V → EuclideanSpace ℝ (Fin 2), Function.Injective p ∧
        (∀ u v (h : G.Adj u v), dist (p u) (p v) = ℓ ⟨s(u, v), h⟩) ∧
        ∀ u v, u ≠ v → ¬ G.Adj u v → ε ≤ |dist (p u) (p v) - 1| := by sorry

/-- **Corollary 1.5.** Every cubic graph of girth at least five has a faithful
unit-distance drawing in the plane. -/
theorem corollary_1_5 (hcubic : ∀ v, G.degree v = 3) (hgirth : 5 ≤ G.egirth) :
    ∃ U : G.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2)),
      ∀ u v, dist (U.p u) (U.p v) = 1 → G.Adj u v := by sorry

/-- **Corollary 1.5, answering Question 1.4.** Every proper snark has such a drawing.
A snark is connected, cubic and admits no proper three-edge-colouring. The additional
requirements are girth at least five and at least four edges across every cut whose
two sides each contain a cycle. -/
theorem corollary_1_5_proper_snark (hconn : G.Connected) (hcubic : ∀ v, G.degree v = 3)
    (hnocol : ¬ ∃ c : G.edgeSet → Fin 3, ∀ e f : G.edgeSet, e ≠ f →
      (∃ v, v ∈ e.1 ∧ v ∈ f.1) → c e ≠ c f)
    (hgirth : 5 ≤ G.egirth)
    (hcut : ∀ S : Set V, ¬ (G.induce S).IsAcyclic → ¬ (G.induce Sᶜ).IsAcyclic →
      4 ≤ {e : Sym2 V | e ∈ G.edgeSet ∧ ∃ u v, e = s(u, v) ∧ u ∈ S ∧ v ∉ S}.ncard) :
    ∃ U : G.UnitDistEmbedding (EuclideanSpace ℝ (Fin 2)),
      ∀ u v, dist (U.p u) (U.p v) = 1 → G.Adj u v := by sorry

end FaithfulUnitDistance.Palomar
