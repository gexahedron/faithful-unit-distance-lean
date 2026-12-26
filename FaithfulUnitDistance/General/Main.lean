module

public import FaithfulUnitDistance.Basic.Chart
public import FaithfulUnitDistance.Anchors.Defs
public import FaithfulUnitDistance.Graphs.Named

@[expose] public section

/-!
# The general case (Theorem 8.1 of the paper), in the form used by the main theorem

The full statement of Theorem 8.1 (for every admissible choice and generic parameters) is in
`FaithfulUnitDistance.General.Cubic`; this file records the consequence that the assembly uses.
-/

namespace FaithfulUnitDistance

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Theorem 8.1** (existence form): a regular point of `M_G` at which every pair of non-adjacent
vertices is separated. -/
theorem general_case (hG : IsCubicGirthFive G) (hP : ¬ IsPetersen G) (hH : ¬ IsHeawood G) :
    ∃ p₀ : V → ℂ, p₀ ∈ unitSet G ∧ IsRegular G p₀ ∧
      ∀ x y, x ≠ y → ¬ G.Adj x y → Separated G p₀ x y := by
  sorry

end FaithfulUnitDistance
