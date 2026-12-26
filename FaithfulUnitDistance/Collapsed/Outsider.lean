module

public import FaithfulUnitDistance.Collapsed.Separation
public import FaithfulUnitDistance.Collapsed.SepOutWrap

@[expose] public section

/-!
# A terminal or an isolate against a distant anchor (Theorem 3.11 of the paper)

The proofs are in the files `Collapsed/SepOut*.lean` (namespace `FaithfulUnitDistance.Sep`):
(a) is `Sep.outsider_a` and (b) is `Sep.outsider_b` (`SepOutWrap`), with the case analysis in
`SepOutLabels` and `SepOutStops`. They follow the paper's route; the deviations, documented in
those files, are the normalisation `c_{t⁺,x} = 1` of the dependence of `Λ`, written with the
physical incidences of `t` plus one coefficient at `x`, and the replacement of the cycles of the
paper by the forest bound derived from Lemma 3.6.
-/

namespace FaithfulUnitDistance

open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- **Theorem 3.11 (a).** -/
theorem outsider_of_packet (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {T' : Finset V} (hT' : T' ⊆ Tset G A) {t a x : V} (ht : t ∈ T')
    (ha : a ∈ N G A t) (hx : x ∈ A) (hxN : x ∉ N G A t)
    (h : ∃ Q, IsPacket G A Q ∧ ContainsPacket G T' Q ∧ x ∈ Q ∧ 2 ≤ (Q ∩ N G A t).card) :
    Generic (fun φ : Phase G A =>
      ∀ U ∈ Kspace G A (W.dir φ) T', ⟪W.dir φ t, U a - U x⟫_ℝ = 0) :=
  Sep.outsider_a hG hA W hW hT' ht ha h

/-- **Theorem 3.11 (b) (outsider test).** -/
theorem outsider (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {T' : Finset V} (hT' : T' ⊆ Tset G A) {t a x : V} (ht : t ∈ T')
    (ha : a ∈ N G A t) (hx : x ∈ A) (hxN : x ∉ N G A t)
    (h : ¬ ∃ Q, IsPacket G A Q ∧ ContainsPacket G T' Q ∧ x ∈ Q ∧ 2 ≤ (Q ∩ N G A t).card) :
    Generic (fun φ : Phase G A =>
      ∃ U ∈ Kspace G A (W.dir φ) T', ⟪W.dir φ t, U a - U x⟫_ℝ ≠ 0) :=
  Sep.outsider_b hG hA W hW hT' ht ha hx hxN h

end FaithfulUnitDistance
