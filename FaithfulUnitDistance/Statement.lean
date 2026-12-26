module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.UnitDistance.Basic

@[expose] public section

/-!
# Statements of *Faithful unit-distance drawings of subcubic graphs of girth at least five*

This file contains only definitions and the statements of the paper's results as propositions.
They are proved in `FaithfulUnitDistance.Main.Theorems`.

All graphs are finite and simple (`SimpleGraph` on a `Fintype`). The plane is
`EuclideanSpace ℝ (Fin 2)`.
-/

namespace FaithfulUnitDistance

open SimpleGraph

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

variable {V : Type*} (G : SimpleGraph V)

/-- `G` has no cycle of length `3` or `4`. -/
def NoShortCycles : Prop :=
  ∀ (v : V) (c : G.Walk v v), c.IsCycle → c.length ≠ 3 ∧ c.length ≠ 4

/-- A *unit-distance drawing*: an injective placement of the vertices in the plane in which
adjacent vertices are at distance one. -/
def IsUnitDistanceDrawing (p : V → Plane) : Prop :=
  Function.Injective p ∧ ∀ u v, G.Adj u v → dist (p u) (p v) = 1

/-- A *faithful* unit-distance drawing: a unit-distance drawing in which two vertices at distance
one are adjacent. -/
def IsFaithfulDrawing (p : V → Plane) : Prop :=
  IsUnitDistanceDrawing G p ∧ ∀ u v, dist (p u) (p v) = 1 → G.Adj u v

/-- The squared length of the edge `e` in the placement `p`. -/
noncomputable def squaredEdgeLength (p : V → Plane) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun u v => ‖p u - p v‖ ^ 2, fun u v => by simp only [norm_sub_rev]⟩ e

/-- The map sending a placement to the vector of the squared lengths of the edges. -/
noncomputable def squaredEdgeLengths (p : V → Plane) : G.edgeSet → ℝ :=
  fun e => squaredEdgeLength p e.1

section Regular

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- A placement is *regular* if the differential of the squared-edge-length map at it is
surjective. -/
def IsRegularPlacement (p : V → Plane) : Prop :=
  Function.Surjective (fderiv ℝ (squaredEdgeLengths G) p)

end Regular

/-! ## Snarks -/

/-- A proper `3`-edge-colouring: adjacent edges receive different colours. -/
def IsThreeEdgeColourable : Prop :=
  ∃ c : G.edgeSet → Fin 3, ∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ e.1 ∧ v ∈ f.1) → c e ≠ c f

/-- The number of edges with one end in `S` and the other outside `S`. -/
noncomputable def cutSize (S : Set V) : ℕ :=
  {e : Sym2 V | e ∈ G.edgeSet ∧ ∃ u v, e = s(u, v) ∧ u ∈ S ∧ v ∉ S}.ncard

/-- Cyclic `4`-edge-connectivity: every edge cut whose two sides both contain a cycle has at
least four edges. -/
def IsCyclicallyFourEdgeConnected : Prop :=
  ∀ S : Set V, ¬ (G.induce S).IsAcyclic → ¬ (G.induce Sᶜ).IsAcyclic → 4 ≤ cutSize G S

section Snark

variable [Fintype V] [DecidableRel G.Adj]

/-- A *snark*: a connected cubic graph with no `3`-edge-colouring. -/
def IsSnark : Prop :=
  G.Connected ∧ (∀ v, G.degree v = 3) ∧ ¬ IsThreeEdgeColourable G

/-- A *proper* snark: a snark of girth at least five that is cyclically `4`-edge-connected. -/
def IsProperSnark : Prop :=
  IsSnark G ∧ NoShortCycles G ∧ IsCyclicallyFourEdgeConnected G

end Snark

/-! ## The statements of the paper's main results -/

/-- **Theorem 1.1.** Every finite simple graph of maximum degree at most `3` with no cycle of
length `3` or `4` has a faithful unit-distance drawing in the plane. -/
def MainTheorem : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ 3) → NoShortCycles G → ∃ p : V → Plane, IsFaithfulDrawing G p

/-- **Theorem 1.2.** Every graph as in Theorem 1.1 has a faithful unit-distance drawing that is a
regular placement. -/
def RegularDrawingTheorem : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ 3) → NoShortCycles G →
      ∃ p : V → Plane, IsFaithfulDrawing G p ∧ IsRegularPlacement G p

/-- **Corollary 1.3.** The edge lengths of a faithful drawing can be perturbed independently: there
is `ε > 0` such that all edge lengths within `ε` of `1` are realised by an injective placement in
which no two non-adjacent vertices have a distance between `1 - ε` and `1 + ε`. -/
def EdgeLengthsCorollary : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v ≤ 3) → NoShortCycles G →
      ∃ ε > 0, ∀ ℓ : G.edgeSet → ℝ, (∀ e, |ℓ e - 1| < ε) →
        ∃ p : V → Plane, Function.Injective p ∧
          (∀ u v (h : G.Adj u v), dist (p u) (p v) = ℓ ⟨s(u, v), h⟩) ∧
          ∀ u v, u ≠ v → ¬ G.Adj u v → ε ≤ |dist (p u) (p v) - 1|

/-- **Corollary 1.5.** Every cubic graph of girth at least five has a faithful unit-distance
drawing in the plane. -/
def CubicCorollary : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    (∀ v, G.degree v = 3) → NoShortCycles G → ∃ p : V → Plane, IsFaithfulDrawing G p

/-- **Corollary 1.5**, for snarks; this answers **Question 1.4**. Every proper snark has a faithful
unit-distance drawing in the plane. -/
def ProperSnarkCorollary : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsProperSnark G → ∃ p : V → Plane, IsFaithfulDrawing G p

end FaithfulUnitDistance
