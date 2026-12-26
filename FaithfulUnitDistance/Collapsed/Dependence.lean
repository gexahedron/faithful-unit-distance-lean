module

public import FaithfulUnitDistance.Collapsed.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank

@[expose] public section

/-!
# Dependences (Section 3.3 of the paper)

The two bullet points after (3.6): a load vanishes on `K(T')` iff it is the load of a family of
coefficients satisfying the first condition of (3.6); the rows of `T'` are independent iff the only
dependence is zero. The second is our definition `RowsIndep`; we relate it to dimensions.
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- A load vanishes on `K(T')` iff it is a combination of rows. -/
theorem vanishesOn_Kspace_iff (u : V → ℂ) (T' : Finset V) (hT' : ∀ t ∈ T', t ∉ A) (W : V → ℂ) :
    VanishesOn A W (Kspace G A u T') ↔
      ∃ c : V → V → ℝ, (∀ t ∈ T', ∑ a ∈ N G A t, c t a = 0) ∧
        ∀ a ∈ A, ∑ t ∈ T'.filter (fun t => a ∈ N G A t), c t a • u t = W a := by
  sorry

theorem RowsIndep.mono {u : V → ℂ} {T' T'' : Finset V} (h : RowsIndep G A u T')
    (hsub : T'' ⊆ T') : RowsIndep G A u T'' := by
  sorry

/-- Independence of the rows in terms of the dimension of `K(T')`. -/
theorem rowsIndep_iff_finrank (u : V → ℂ) (T' : Finset V) (hT' : ∀ t ∈ T', t ∉ A)
    (hN : ∀ t ∈ T', (N G A t).Nonempty) :
    RowsIndep G A u T' ↔
      Module.finrank ℝ (Kspace G A u T') + numRows G A T' = 2 * A.card := by
  sorry

end FaithfulUnitDistance
