module

public import FaithfulUnitDistance.Collapsed.Flexes
public import FaithfulUnitDistance.Collapsed.Dependence

@[expose] public section

/-!
# Regularity of the collapsed configuration (Theorem 3.7 of the paper)
-/

namespace FaithfulUnitDistance

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- **Theorem 3.7.** For generic phases the terminal rows are linearly independent. -/
theorem rowsIndep_generic (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) : Generic (fun φ : Phase G A => RowsIndep G A (W.dir φ) (Tset G A)) := by
  sorry

/-- **Theorem 3.7.** For generic phases the collapsed configuration is regular. -/
theorem isRegular_p0_generic (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (W : HexWalk G A) (hW : W.Nonparallel) :
    Generic (fun φ : Phase G A => IsRegular G (W.p0 φ)) := by
  sorry

end FaithfulUnitDistance
