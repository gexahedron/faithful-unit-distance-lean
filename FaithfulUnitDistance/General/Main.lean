module

public import FaithfulUnitDistance.General.Theorem

@[expose] public section

/-!
# The general case (Theorem 8.1 of the paper), in the form used by the main theorem

The full statement of Theorem 8.1 (a minimum set without terminal packets, compatible walks
carrying the dense walk or its reflection, and, for every such choice and generic parameters, a
regular two-level configuration at which all non-adjacent pairs are separated) is `thm_cubic` in
`FaithfulUnitDistance.General.Theorem`. This file records the consequence that the assembly
(`FaithfulUnitDistance.Main.Cubic`) uses: one regular point with all non-adjacent pairs separated.
-/

namespace FaithfulUnitDistance

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **Theorem 8.1** (existence form): a regular point of `M_G` at which every pair of non-adjacent
vertices is separated. -/
theorem general_case (hG : IsCubicGirthFive G) (hP : ¬ IsPetersen G) (hH : ¬ IsHeawood G) :
    ∃ p₀ : V → ℂ, p₀ ∈ unitSet G ∧ IsRegular G p₀ ∧
      ∀ x y, x ≠ y → ¬ G.Adj x y → Separated G p₀ x y := by
  obtain ⟨A, -, -, ⟨W, hW, hD⟩, h⟩ := thm_cubic hG hP hH
  obtain ⟨x, hp, hreg, hsep, -⟩ := (h W hW hD).nonempty
  exact ⟨_, hp, hreg, hsep⟩

end FaithfulUnitDistance
