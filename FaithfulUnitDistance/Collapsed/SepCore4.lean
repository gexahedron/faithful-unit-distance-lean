module

public import FaithfulUnitDistance.Collapsed.SepCore3

@[expose] public section

/-!
# Theorem 3.10(b): the set `M` of active anchors other than `x`, `y`

The tree of edge labels on `M` and the count `m + 2 ≤ 2m` of the paper: `M` is non-empty, its
edge labels form one tree, and it is closed under the edge labels that avoid `x`, `y`
(`IsClosedM`, `closed_eq`, `M_nonempty`).
-/

namespace FaithfulUnitDistance.Sep

open SimpleGraph Finset Complex
open scoped ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

section SepCore4

variable (G A) in
/-- The edge labels joining `w` to an element of `S`. -/
noncomputable def labTo (T' : Finset V) (c : V → V → ℝ) (w : V) (S : Finset V) : Finset V :=
  T'.filter (fun t => (actN G A c t).card = 2 ∧ w ∈ actN G A c t ∧ (actN G A c t ∩ S).Nonempty)

variable (G A) in
/-- `S` is closed under edge labels inside the active anchors other than `x, y`. -/
def IsClosedM (T' : Finset V) (c : V → V → ℝ) (x y : V) (S : Finset V) : Prop :=
  ∀ t ∈ T', ∀ p ∈ actN G A c t, ∀ q ∈ actN G A c t, p ∈ S → q ∈ actSet G A T' c \ {x, y} →
    q ∈ S

namespace SepData

variable {T' : Finset V} {u : V → ℂ} {x y : V} {n : ℂ} {c : V → V → ℝ}
variable (D : SepData G A T' u x y n c)
include D

theorem mem_M {a : V} : a ∈ actSet G A T' c \ {x, y} ↔
    a ∈ A ∧ (actAt G A T' c a).Nonempty ∧ a ≠ x ∧ a ≠ y := by
  rw [D.mem_actSet_sdiff]; simp

theorem card_labels_le {w : V} (L S0 : Finset V) (hL : ∀ t ∈ L, t ∈ T' ∧ w ∈ actN G A c t)
    (hS0 : ∀ p ∈ S0, p ≠ w) (h : ∀ t ∈ L, ∃ p ∈ S0, p ∈ actN G A c t) : L.card ≤ S0.card := by
  refine card_le_card_of_forall_subsingleton (fun t p => p ∈ actN G A c t)
    (fun t ht => ?_) (fun p hp => ?_)
  · obtain ⟨p, hp, h'⟩ := h t ht; exact ⟨p, hp, h'⟩
  · intro t ht t' ht'
    exact eq_of_two_common D.hG (hS0 p hp) (actN_subset ht.2) (actN_subset ht'.2)
      (actN_subset (hL t ht.1).2) (actN_subset (hL t' ht'.1).2)

theorem labTo_sub {w : V} {S : Finset V} : labTo G A T' c w S ⊆ actAt G A T' c w := by
  intro t ht
  rw [labTo, mem_filter] at ht
  exact (mem_actAt_iff ht.1).2 ht.2.2.1

theorem labTo_card_le {w : V} (hw : w = x ∨ w = y) {S : Finset V}
    (hSM : S ⊆ actSet G A T' c \ {x, y}) : (labTo G A T' c w S).card ≤ S.card := by
  refine D.card_labels_le (w := w) _ S (fun t ht => ?_) (fun p hp => ?_) (fun t ht => ?_)
  · rw [labTo, mem_filter] at ht; exact ⟨ht.1, ht.2.2.1⟩
  · obtain ⟨_, _, h1, h2⟩ := D.mem_M.1 (hSM hp)
    rcases hw with rfl | rfl
    · exact h1
    · exact h2
  · rw [labTo, mem_filter] at ht
    obtain ⟨p, hp⟩ := ht.2.2.2
    rw [mem_inter] at hp
    exact ⟨p, hp.2, hp.1⟩

theorem bdry_closed (hOE : ∀ t ∈ T', (actN G A c t).Nonempty → (actN G A c t).card = 2)
    {S : Finset V} (hSM : S ⊆ actSet G A T' c \ {x, y}) (hcl : IsClosedM G A T' c x y S) :
    bdry G A T' c S ≤ (labTo G A T' c x S).card + (labTo G A T' c y S).card := by
  have hxS : x ∉ S := fun h => (D.mem_M.1 (hSM h)).2.2.1 rfl
  have hyS : y ∉ S := fun h => (D.mem_M.1 (hSM h)).2.2.2 rfl
  refine (bdry_le T' c S (labTo G A T' c x S ∪ labTo G A T' c y S) ?_).trans ?_
  · intro t ht hne hnot
    have h2 := hOE t ht (hne.mono inter_subset_left)
    have : ¬ actN G A c t ⊆ S := fun h' => hnot ⟨h2, h'⟩
    obtain ⟨b, hb, hbS⟩ := not_subset.1 this
    obtain ⟨p, hp⟩ := hne
    rw [mem_inter] at hp
    have hbact := D.mem_actSet_of_actN ht hb
    by_cases hbM : b ∈ actSet G A T' c \ {x, y}
    · exact absurd (hcl t ht p hp.1 b hb hp.2 hbM) hbS
    · have hbxy : b = x ∨ b = y := by
        rw [mem_sdiff] at hbM
        push_neg at hbM
        simpa using hbM hbact
      rw [mem_union]
      rcases hbxy with rfl | rfl
      · left; exact mem_filter.2 ⟨ht, h2, hb, ⟨p, mem_inter.2 hp⟩⟩
      · right; exact mem_filter.2 ⟨ht, h2, hb, ⟨p, mem_inter.2 hp⟩⟩
  · have hle : ∀ t ∈ labTo G A T' c x S ∪ labTo G A T' c y S, (actN G A c t ∩ S).card ≤ 1 := by
      intro t ht
      have key : ∀ w, w ∉ S → t ∈ labTo G A T' c w S → (actN G A c t ∩ S).card ≤ 1 := by
        intro w hwS ht'
        rw [labTo, mem_filter] at ht'
        obtain ⟨p', _, he⟩ := eq_pair_of_card_two_of_mem ht'.2.1 ht'.2.2.1
        have hsub : actN G A c t ∩ S ⊆ {p'} := by
          intro a ha
          rw [mem_inter, he] at ha
          simp only [mem_insert, mem_singleton] at ha ⊢
          rcases ha.1 with h | h
          · exact absurd (h ▸ ha.2) hwS
          · exact h
        exact (card_le_card hsub).trans (by simp)
      rw [mem_union] at ht
      rcases ht with ht | ht
      · exact key x hxS ht
      · exact key y hyS ht
    calc _ ≤ (labTo G A T' c x S ∪ labTo G A T' c y S).card • 1 := sum_le_card_nsmul _ _ _ hle
      _ ≤ _ := by rw [smul_eq_mul, mul_one]; exact card_union_le _ _

/-- A closed non-empty subset of `M` is `M` (the forest on `M` is a single tree). -/
theorem closed_eq (hOE : ∀ t ∈ T', (actN G A c t).Nonempty → (actN G A c t).card = 2)
    {S : Finset V} (hSM : S ⊆ actSet G A T' c \ {x, y}) (hS : S.Nonempty)
    (hcl : IsClosedM G A T' c x y S) : S = actSet G A T' c \ {x, y} := by
  have key : ∀ S', S' ⊆ actSet G A T' c \ {x, y} → S'.Nonempty → IsClosedM G A T' c x y S' →
      S'.card + 2 ≤ (labTo G A T' c x S').card + (labTo G A T' c y S').card ∧ 2 ≤ S'.card := by
    intro S' hS'M hS' hcl'
    have h1 := D.KI0 S' (fun a ha => (D.mem_M.1 (hS'M ha)).1) hS'
      (fun a ha => (D.mem_M.1 (hS'M ha)).2.1) (fun h => (D.mem_M.1 (hS'M h)).2.2.1 rfl)
      (fun h => (D.mem_M.1 (hS'M h)).2.2.2 rfl)
    have h2 := D.bdry_closed hOE hS'M hcl'
    have h3 := D.labTo_card_le (Or.inl rfl) hS'M
    have h4 := D.labTo_card_le (Or.inr rfl) hS'M
    omega
  by_contra hne
  set M := actSet G A T' c \ {x, y} with hMdef
  set S' := M \ S with hS'def
  have hS' : S'.Nonempty := sdiff_nonempty.2 (fun h => hne (subset_antisymm hSM h))
  have hcl' : IsClosedM G A T' c x y S' := by
    intro t ht p hp q hq hpS hqM
    rw [hS'def, mem_sdiff] at hpS ⊢
    refine ⟨hqM, fun hqS => hpS.2 (hcl t ht q hq p hp hqS hpS.1)⟩
  obtain ⟨k1, k2⟩ := key S hSM hS hcl
  obtain ⟨k3, k4⟩ := key S' sdiff_subset hS' hcl'
  have hdisj : ∀ w, (w = x ∨ w = y) →
      Disjoint (labTo G A T' c w S) (labTo G A T' c w S') := by
    intro w hw
    rw [Finset.disjoint_left]
    intro t h1 h2
    rw [labTo, mem_filter] at h1 h2
    obtain ⟨a, ha⟩ := h1.2.2.2
    obtain ⟨b, hb⟩ := h2.2.2.2
    rw [mem_inter] at ha hb
    have hbM : b ∈ M := (mem_sdiff.1 hb.2).1
    have hne : ∀ z ∈ M, z ≠ w := fun z hz => by
      obtain ⟨_, _, h1, h2⟩ := D.mem_M.1 hz
      rcases hw with rfl | rfl
      · exact h1
      · exact h2
    obtain ⟨p', _, he⟩ := eq_pair_of_card_two_of_mem h1.2.1 h1.2.2.1
    have hp : ∀ z ∈ actN G A c t, z ≠ w → z = p' := by
      intro z hz hzw
      rw [he] at hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with h | h
      · exact absurd h hzw
      · exact h
    have hab : a = b := (hp a ha.1 (hne a (hSM ha.2))).trans (hp b hb.1 (hne b hbM)).symm
    exact (mem_sdiff.1 hb.2).2 (hab ▸ ha.2)
  have hdx : (labTo G A T' c x S).card + (labTo G A T' c x S').card ≤ 3 := by
    rw [← card_union_of_disjoint (hdisj x (Or.inl rfl))]
    exact (card_le_card (union_subset D.labTo_sub D.labTo_sub)).trans (card_actAt_le D.hG)
  have hdy : (labTo G A T' c y S).card + (labTo G A T' c y S').card ≤ 3 := by
    rw [← card_union_of_disjoint (hdisj y (Or.inr rfl))]
    exact (card_le_card (union_subset D.labTo_sub D.labTo_sub)).trans (card_actAt_le D.hG)
  omega

/-- `M` is not empty. -/
theorem M_nonempty (hOE : ∀ t ∈ T', (actN G A c t).Nonempty → (actN G A c t).card = 2) :
    (actSet G A T' c \ {x, y}).Nonempty := by
  obtain ⟨t, ht, t', ht', htt'⟩ := one_lt_card.1 (by have := D.act_x.1; omega :
    1 < (actAt G A T' c x).card)
  have hT := actAt_subset ht
  have hT' := actAt_subset ht'
  have hx1 := (mem_actAt_iff hT).1 ht
  have hx2 := (mem_actAt_iff hT').1 ht'
  obtain ⟨q, hqx, hq⟩ := eq_pair_of_card_two_of_mem (hOE t hT ⟨x, hx1⟩) hx1
  obtain ⟨q', hq'x, hq'⟩ := eq_pair_of_card_two_of_mem (hOE t' hT' ⟨x, hx2⟩) hx2
  have hqa : q ∈ actN G A c t := by rw [hq]; simp
  have hq'a : q' ∈ actN G A c t' := by rw [hq']; simp
  by_cases h1 : q = y
  · by_cases h2 : q' = y
    · rw [h1] at hqa
      rw [h2] at hq'a
      exact absurd (eq_of_two_common D.hG D.hxy (actN_subset hx1) (actN_subset hx2)
        (actN_subset hqa) (actN_subset hq'a)) htt'
    · exact ⟨q', D.mem_M.2 ⟨mem_A_of_mem_N (actN_subset hq'a), D.active_of_actN hT' hq'a,
        hq'x, h2⟩⟩
  · exact ⟨q, D.mem_M.2 ⟨mem_A_of_mem_N (actN_subset hqa), D.active_of_actN hT hqa, hqx, h1⟩⟩

end SepData

end SepCore4

end FaithfulUnitDistance.Sep
