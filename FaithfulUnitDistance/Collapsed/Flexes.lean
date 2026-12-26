module

public import FaithfulUnitDistance.Collapsed.Defs
public import FaithfulUnitDistance.Anchors.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-!
# Flexes of the collapsed configuration (Lemma 3.5 of the paper)
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- The anchor part of a placement velocity. -/
def anchorPart (A : Finset V) (q : V → ℂ) : V → ℂ := fun v => if v ∈ A then q v else 0

theorem HexWalk.p0_mem_unitSet (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) (W : HexWalk G A)
    (φ : Phase G A) : W.p0 φ ∈ unitSet G := by
  sorry

/-- **Lemma 3.5**, equations (3.3) and (3.4): with `X_s = u_s · q_s`, `Y_s = J u_s · q_s`,
`q` is a flex iff `X_s = u_s · U_a` for every edge `sa` and
`X_s + X_{s'} = σ √3 (Y_s - Y_{s'})` for consecutive sites. -/
theorem HexWalk.mem_flexSpace_iff (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A)
    (W : HexWalk G A) (φ : Phase G A) (q : V → ℂ) :
    q ∈ flexSpace G (W.p0 φ) ↔
      (∀ s a, s ∉ A → a ∈ A → G.Adj s a → ⟪W.dir φ s, q s⟫_ℝ = ⟪W.dir φ s, q a⟫_ℝ) ∧
      ∀ s s', (forestGraph G A).Adj s s' →
        ⟪W.dir φ s, q s⟫_ℝ + ⟪W.dir φ s', q s'⟫_ℝ =
          W.sigma s s' * Real.sqrt 3 *
            (⟪Complex.I * W.dir φ s, q s⟫_ℝ - ⟪Complex.I * W.dir φ s', q s'⟫_ℝ) := by
  sorry

/-- **Lemma 3.5**: the anchor velocities of a flex form an element of `K`. -/
theorem HexWalk.anchorPart_mem_Kspace (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A)
    (W : HexWalk G A) (φ : Phase G A) {q : V → ℂ} (hq : q ∈ flexSpace G (W.p0 φ)) :
    anchorPart A q ∈ Kspace G A (W.dir φ) (Tset G A) := by
  sorry

/-- **Lemma 3.5**: every `U ∈ K` together with one tangential velocity `Y` per component
(prescribed at a site `r C` of each component `C` containing a site) is realised by a unique
flex. -/
theorem HexWalk.existsUnique_flex (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A)
    (W : HexWalk G A) (φ : Phase G A) {U : V → ℂ}
    (hU : U ∈ Kspace G A (W.dir φ) (Tset G A))
    (r : (forestGraph G A).ConnectedComponent → V)
    (hr : ∀ C, (∃ s, s ∉ A ∧ comp G A s = C) → r C ∉ A ∧ comp G A (r C) = C)
    (Y : (forestGraph G A).ConnectedComponent → ℝ) :
    ∃! q, q ∈ flexSpace G (W.p0 φ) ∧ anchorPart A q = U ∧
      ∀ C, (∃ s, s ∉ A ∧ comp G A s = C) → ⟪Complex.I * W.dir φ (r C), q (r C)⟫_ℝ = Y C := by
  sorry

/-- **Lemma 3.5**: the collapsed configuration is regular iff the terminal rows are
independent. -/
theorem HexWalk.isRegular_p0_iff (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A)
    (W : HexWalk G A) (φ : Phase G A) :
    IsRegular G (W.p0 φ) ↔ RowsIndep G A (W.dir φ) (Tset G A) := by
  sorry

end FaithfulUnitDistance
