module

public import FaithfulUnitDistance.Anchors.Defs
public import Mathlib.Data.Set.Card

@[expose] public section

/-!
# Basic facts on anchors and sites (Section 3.1 of the paper)

The girth condition, the count `4|A| = |V| + 2c`, and the shape of `N_t`.
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- No triangles. -/
theorem IsCubicGirthFive.not_triangle (hG : IsCubicGirthFive G) {u v w : V} (huv : G.Adj u v)
    (hvw : G.Adj v w) (hwu : G.Adj w u) : False := by
  sorry

/-- **The girth condition**: two distinct vertices have at most one common neighbour. -/
theorem IsCubicGirthFive.common_neighbour_unique (hG : IsCubicGirthFive G) {u v w w' : V}
    (huv : u ≠ v) (huw : G.Adj u w) (hvw : G.Adj v w) (huw' : G.Adj u w') (hvw' : G.Adj v w') :
    w = w' := by
  sorry

variable {A : Finset V}

/-- Neighbours of an anchor are sites. -/
theorem IsAnchorSet.not_mem_of_adj (hA : IsAnchorSet G A) {a w : V} (ha : a ∈ A) (h : G.Adj a w) :
    w ∉ A := fun hw => hA.1 a ha w hw h

/-- A site has `3 - deg` anchor neighbours. -/
theorem card_N_add_degree (hG : IsCubicGirthFive G) {s : V} (hs : s ∉ A) :
    (N G A s).card + (forestGraph G A).degree s = 3 := by
  sorry

/-- Every site of an anchor set has an anchor neighbour. -/
theorem IsAnchorSet.N_nonempty (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) {s : V}
    (hs : s ∉ A) : (N G A s).Nonempty := by
  sorry

theorem card_N_of_isTerminal (hG : IsCubicGirthFive G) {t : V} (ht : IsTerminal G A t) :
    (N G A t).card = 2 := by
  sorry

theorem card_N_of_isIsolate (hG : IsCubicGirthFive G) {t : V} (ht : IsIsolate G A t) :
    (N G A t).card = 3 := by
  sorry

theorem card_N_of_isInner (hG : IsCubicGirthFive G) {t : V} (ht : IsInner G A t) :
    (N G A t).card = 1 := by
  sorry

/-- **(3.1)** `|N_t ∩ N_{t'}| ≤ 1` for distinct `t, t'`. -/
theorem card_N_inter_le_one (hG : IsCubicGirthFive G) {t t' : V} (h : t ≠ t') :
    (N G A t ∩ N G A t').card ≤ 1 := by
  sorry

/-- **The count** `4|A| = |V| + 2c`, `c` the number of components of `G - A` (anchors are not
counted as components). -/
theorem four_card_eq (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) :
    4 * A.card = Fintype.card V +
      2 * {C : (forestGraph G A).ConnectedComponent | ∃ s ∉ A, comp G A s = C}.ncard := by
  sorry

/-- A terminal has exactly one mate. -/
theorem existsUnique_mate (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) {t : V}
    (ht : IsTerminal G A t) : ∃! t', AreMates G A t t' := by
  sorry

theorem AreMates.symm {t t' : V} (h : AreMates G A t t') : AreMates G A t' t :=
  ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

/-- Minimum sets exist as soon as anchor sets exist. -/
theorem exists_isMinimumSet (h : ∃ A, IsAnchorSet G A) : ∃ A, IsMinimumSet G A := by
  sorry

end FaithfulUnitDistance
