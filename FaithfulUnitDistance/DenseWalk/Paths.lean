module

public import FaithfulUnitDistance.DenseWalk.Main
public import FaithfulUnitDistance.DenseWalk.Instance

@[expose] public section

/-!
# Theorem 7.1 on all path components at once
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Theorem 7.1 for all path components at once, in the form used by Theorem 8.1: if every path
component carries, in one of its two orientations, the dense walk or its reflection, then for
generic parameters every non-adjacent pair consisting of a site `v` of a path component and either
a site of the same component or an anchor in `A°` is separated. -/
theorem twoLevel_paths_separated {A : Finset V} (W : HexWalk G A) (D : TwoLevelData G A)
    (hD : D.SupportsDense W)
    (hdense : ∀ v, IsTerminal G A v → ∃ (m : ℕ) (s : ℕ → V) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      IsPathComponent (G := G) A m s ∧ comp G A (s 0) = comp G A v ∧ W.CarriesDense m s ε) :
    Generic (fun x => ∀ v w : V, v ≠ w → ¬ G.Adj v w → v ∉ A → ¬ IsIsolate G A v →
      ((w ∉ A ∧ comp G A w = comp G A v) ∨ w ∈ D.Ao) → Separated G (D.p0 x) v w) := by
  sorry

end FaithfulUnitDistance
