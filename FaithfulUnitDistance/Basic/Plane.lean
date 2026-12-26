module

public import FaithfulUnitDistance.Statement
public import FaithfulUnitDistance.Basic.Flex
public import Mathlib.Analysis.InnerProductSpace.TwoDim
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# From `ℂ` to the Euclidean plane

The internal placements live in `ℂ`. This file transfers faithfulness and regularity to
`EuclideanSpace ℝ (Fin 2)` along a linear isometry, and along isomorphisms of graphs.
-/

namespace FaithfulUnitDistance

open SimpleGraph

/-- A linear isometry from `ℂ` onto the Euclidean plane. -/
noncomputable def toPlane : ℂ ≃ₗᵢ[ℝ] Plane := Complex.orthonormalBasisOneI.repr

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem isFaithfulDrawing_of_isFaithfulC {p : V → ℂ} (h : IsFaithfulC G p) :
    IsFaithfulDrawing G (toPlane ∘ p) := by
  sorry

theorem isRegularPlacement_of_isRegular {p : V → ℂ} (h : IsRegular G p) :
    IsRegularPlacement G (toPlane ∘ p) := by
  sorry

theorem isRegular_of_isRegularPlacement {p : V → ℂ} (h : IsRegularPlacement G (toPlane ∘ p)) :
    IsRegular G p := by
  sorry

variable {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} [DecidableRel H.Adj]

/-- Faithful regular placements transfer along graph isomorphisms. -/
theorem IsFaithfulC.comp_iso {p : W → ℂ} (h : IsFaithfulC H p) (e : G ≃g H) :
    IsFaithfulC G (p ∘ e) := by
  sorry

theorem IsRegular.comp_iso {p : W → ℂ} (h : IsRegular H p) (e : G ≃g H) :
    IsRegular G (p ∘ e) := by
  sorry

/-- **Corollary 1.3** from a regular faithful drawing: the edge lengths can be perturbed
independently. -/
theorem edgeLengths_of_regular_faithful {p : V → Plane} (hf : IsFaithfulDrawing G p)
    (hr : IsRegularPlacement G p) :
    ∃ ε > 0, ∀ ℓ : G.edgeSet → ℝ, (∀ e, |ℓ e - 1| < ε) →
      ∃ p' : V → Plane, Function.Injective p' ∧
        (∀ u v (h : G.Adj u v), dist (p' u) (p' v) = ℓ ⟨s(u, v), h⟩) ∧
        ∀ u v, u ≠ v → ¬ G.Adj u v → ε ≤ |dist (p' u) (p' v) - 1| := by
  sorry

end FaithfulUnitDistance
