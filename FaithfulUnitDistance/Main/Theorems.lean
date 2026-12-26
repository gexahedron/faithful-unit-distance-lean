module

public import FaithfulUnitDistance.Main.Cubic
public import FaithfulUnitDistance.Main.Reduction
public import FaithfulUnitDistance.Intro.Remarks

@[expose] public section

/-!
# The theorems of Section 1 of the paper

Lemma 2.1 (`reduction`, in `FaithfulUnitDistance.Main.Reduction`) reduces Theorems 1.1 and 1.2 to
connected cubic graphs of girth at least five, for which `cubic_faithful_regular` gives faithful
regular placements in `ℂ`. They are transferred to the Euclidean plane along the isometry
`toPlane`. Corollary 1.3 follows from a regular faithful drawing
(`edgeLengths_of_regular_faithful`), and Corollary 1.5 is the cubic case of Theorem 1.1.

The remarks of the introduction on the hypothesis on short cycles are in
`FaithfulUnitDistance.Intro.Remarks`.
-/

namespace FaithfulUnitDistance

universe u

/-- The hypothesis of Lemma 2.1 holds. -/
theorem cubicHypothesis : CubicHypothesis.{u} := fun _ _ _ _ _ hH => by
  obtain ⟨p, -, hf, hr⟩ := cubic_faithful_regular hH
  exact ⟨p, hf, hr⟩

/-- Theorems 1.1 and 1.2 in `ℂ`: every finite graph of maximum degree at most `3` with no cycle of
length `3` or `4` has a faithful regular placement. -/
theorem exists_faithful_regular {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ 3) (hcyc : NoShortCycles G) :
    ∃ p : V → ℂ, IsFaithfulC G p ∧ IsRegular G p :=
  reduction cubicHypothesis G hdeg hcyc

/-- **Theorem 1.2.** -/
theorem regularDrawingTheorem : RegularDrawingTheorem := by
  intro V _ _ G _ hdeg hcyc
  obtain ⟨p, hf, hr⟩ := exists_faithful_regular G hdeg hcyc
  exact ⟨toPlane ∘ p, isFaithfulDrawing_of_isFaithfulC hf, isRegularPlacement_of_isRegular hr⟩

/-- **Theorem 1.1.** -/
theorem mainTheorem : MainTheorem := by
  intro V _ G _ hdeg hcyc
  classical
  obtain ⟨p, hp, -⟩ := regularDrawingTheorem V G hdeg hcyc
  exact ⟨p, hp⟩

/-- **Corollary 1.3.** -/
theorem edgeLengthsCorollary : EdgeLengthsCorollary := by
  intro V _ G _ hdeg hcyc
  classical
  obtain ⟨p, hf, hr⟩ := regularDrawingTheorem V G hdeg hcyc
  exact edgeLengths_of_regular_faithful hf hr

/-- Cubic graphs of girth at least five (**Corollary 1.5**). -/
theorem cubicCorollary : CubicCorollary := by
  intro V _ G _ h3 hcyc
  exact mainTheorem V G (fun v => (h3 v).le) hcyc

/-- **Corollary 1.5** for proper snarks; this answers **Question 1.4**. -/
theorem properSnarkCorollary : ProperSnarkCorollary := by
  intro V _ G _ hG
  exact cubicCorollary V G hG.1.2.1 hG.2.1

end FaithfulUnitDistance
