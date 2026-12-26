module

public import FaithfulUnitDistance.Collapsed.Separation

@[expose] public section

/-!
# A terminal or an isolate against a distant anchor (Theorem 3.12 of the paper)
-/

namespace FaithfulUnitDistance

open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- **Theorem 3.12 (a).** -/
theorem outsider_of_packet (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {T' : Finset V} (hT' : T' ⊆ Tset G A) {t a x : V} (ht : t ∈ T')
    (ha : a ∈ N G A t) (hx : x ∈ A) (hxN : x ∉ N G A t)
    (h : ∃ Q, IsPacket G A Q ∧ ContainsPacket G T' Q ∧ x ∈ Q ∧ 2 ≤ (Q ∩ N G A t).card) :
    Generic (fun φ : Phase G A =>
      ∀ U ∈ Kspace G A (W.dir φ) T', ⟪W.dir φ t, U a - U x⟫_ℝ = 0) := by
  sorry

/-- **Theorem 3.12 (b) (outsider test).** -/
theorem outsider (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {T' : Finset V} (hT' : T' ⊆ Tset G A) {t a x : V} (ht : t ∈ T')
    (ha : a ∈ N G A t) (hx : x ∈ A) (hxN : x ∉ N G A t)
    (h : ¬ ∃ Q, IsPacket G A Q ∧ ContainsPacket G T' Q ∧ x ∈ Q ∧ 2 ≤ (Q ∩ N G A t).card) :
    Generic (fun φ : Phase G A =>
      ∃ U ∈ Kspace G A (W.dir φ) T', ⟪W.dir φ t, U a - U x⟫_ℝ ≠ 0) := by
  sorry

end FaithfulUnitDistance
