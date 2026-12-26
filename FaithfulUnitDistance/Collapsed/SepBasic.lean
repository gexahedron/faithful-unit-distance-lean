module

public import FaithfulUnitDistance.Collapsed.SepCycle

@[expose] public section

/-!
# Combinatorial helpers for Theorems 3.10 and 3.11

Non-parallel complex numbers (`NonPar`), sites and anchors of the collapsed configuration
(`InT`, `IsTerminal`, `N`), the active labels `actAt c a` at an anchor and the active anchors
`actN c t` of a label, consequences of (9) (`actAt_trivalent`, `actAt_load`),
sources, relays, entries and outgoing terminals, and the recognition of a packet from six
labels (`packet_of_sig`). These are general facts used by both theorems; they are proved here
under names distinct from those of other lanes.
-/

namespace FaithfulUnitDistance.Sep

open SimpleGraph Finset Complex
open scoped ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-! ### Non-parallel vectors -/

/-- Two vectors of the plane are not parallel. -/
def NonPar (z w : ℂ) : Prop := (conj z * w).im ≠ 0

theorem nonPar_im_swap (z w : ℂ) : (conj w * z).im = -(conj z * w).im := by
  simp only [mul_im, conj_re, conj_im]; ring

theorem NonPar.symm {z w : ℂ} (h : NonPar z w) : NonPar w z := by
  unfold NonPar at *
  rw [nonPar_im_swap]; exact neg_ne_zero.2 h

theorem NonPar.ne_zero_left {z w : ℂ} (h : NonPar z w) : z ≠ 0 := by
  rintro rfl; simp [NonPar] at h

theorem NonPar.ne_zero_right {z w : ℂ} (h : NonPar z w) : w ≠ 0 := by
  rintro rfl; simp [NonPar] at h

/-- Two non-parallel vectors are independent. -/
theorem NonPar.eq_zero {z w : ℂ} (h : NonPar z w) {r s : ℝ} (hrs : r • z + s • w = 0) :
    r = 0 ∧ s = 0 := by
  have h1 := congrArg Complex.re hrs
  have h2 := congrArg Complex.im hrs
  simp only [add_re, add_im, smul_re, smul_im, smul_eq_mul, zero_re, zero_im] at h1 h2
  have hn : (conj z * w).im = z.re * w.im - z.im * w.re := by
    simp only [mul_im, conj_re, conj_im]; ring
  have hs0 : s * (conj z * w).im = 0 := by
    rw [hn]; linear_combination z.re * h2 - z.im * h1
  have hs : s = 0 := by
    rcases mul_eq_zero.1 hs0 with h' | h'
    · exact h'
    · exact absurd h' h
  refine ⟨?_, hs⟩
  rw [hs, zero_smul, add_zero, smul_eq_zero] at hrs
  rcases hrs with h' | h'
  · exact h'
  · exact absurd h' h.ne_zero_left

/-- A real multiple of `w` is parallel to `w`. -/
theorem not_nonPar_smul (r : ℝ) (w : ℂ) : ¬ NonPar (r • w) w := by
  unfold NonPar
  rw [not_not]
  simp only [mul_im, conj_re, conj_im, smul_re, smul_im, smul_eq_mul]
  ring

theorem NonPar.neg_left {z w : ℂ} (h : NonPar z w) : NonPar (-z) w := by
  unfold NonPar at *
  rw [map_neg, neg_mul, neg_im]
  exact neg_ne_zero.2 h

/-- Unit vectors that are not equal and not opposite are not parallel. -/
theorem nonPar_of_norm {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (h1 : w ≠ z) (h2 : w ≠ -z) :
    NonPar z w := by
  intro him
  set q := conj z * w with hq
  have hzz : z * conj z = 1 := by
    rw [mul_conj, normSq_eq_norm_sq, hz]; simp
  have hzq : z * q = w := by rw [hq, ← mul_assoc, hzz, one_mul]
  have hqn : ‖q‖ = 1 := by rw [hq, norm_mul, norm_conj, hz, hw, one_mul]
  have hqre : q = (q.re : ℂ) := Complex.ext (by simp) (by simp [him])
  have hre : q.re = 1 ∨ q.re = -1 := by
    have : ‖(q.re : ℂ)‖ = 1 := by rw [← hqre]; exact hqn
    rw [norm_real, Real.norm_eq_abs] at this
    rcases abs_eq (zero_le_one) |>.1 this with h | h
    · exact Or.inl h
    · exact Or.inr h
  rcases hre with h | h
  · apply h1; rw [← hzq, hqre, h]; simp
  · apply h2; rw [← hzq, hqre, h]; simp

/-! ### Sums of non-parallel vectors -/

/-- (9), the vector part: a vanishing combination of pairwise non-parallel non-zero vectors
with non-zero coefficients has no term or at least three. -/
theorem card_zero_or_three_le {ι : Type*} [DecidableEq ι] {F : Finset ι} {r : ι → ℝ}
    {d : ι → ℂ} (hpar : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → NonPar (d i) (d j))
    (hd : ∀ i ∈ F, d i ≠ 0) (hr : ∀ i ∈ F, r i ≠ 0) (hsum : ∑ i ∈ F, r i • d i = 0) :
    F.card = 0 ∨ 3 ≤ F.card := by
  rcases Nat.lt_or_ge F.card 3 with h | h
  · interval_cases hF : F.card
    · exact Or.inl rfl
    · obtain ⟨i, rfl⟩ := card_eq_one.1 hF
      rw [sum_singleton, smul_eq_zero] at hsum
      rcases hsum with h' | h'
      · exact absurd h' (hr i (mem_singleton_self i))
      · exact absurd h' (hd i (mem_singleton_self i))
    · obtain ⟨i, j, hij, rfl⟩ := card_eq_two.1 hF
      rw [sum_pair hij] at hsum
      have := (hpar i (by simp) j (by simp) hij).eq_zero hsum
      exact absurd this.1 (hr i (by simp))
  · exact Or.inr h

/-- A combination equal to a vector `w ≠ 0` not parallel to any of its terms has at least two
terms. -/
theorem two_le_card_of_sum_eq {ι : Type*} [DecidableEq ι] {F : Finset ι} {r : ι → ℝ}
    {d : ι → ℂ} {w : ℂ} (hw : w ≠ 0) (hpar : ∀ i ∈ F, NonPar w (d i))
    (hsum : ∑ i ∈ F, r i • d i = w) : 2 ≤ F.card := by
  rcases Nat.lt_or_ge F.card 2 with h | h
  · interval_cases hF : F.card
    · rw [card_eq_zero.1 hF, sum_empty] at hsum
      exact absurd hsum.symm hw
    · obtain ⟨i, rfl⟩ := card_eq_one.1 hF
      rw [sum_singleton] at hsum
      have := hpar i (mem_singleton_self i)
      rw [← hsum] at this
      exact absurd this (not_nonPar_smul _ _)
  · exact h

/-! ### Sites and anchors -/

theorem mem_N_iff {t a : V} : a ∈ N G A t ↔ G.Adj t a ∧ a ∈ A := by
  simp [N, mem_filter, mem_neighborFinset]

theorem adj_of_mem_N {t a : V} (h : a ∈ N G A t) : G.Adj t a := (mem_N_iff.1 h).1

theorem mem_A_of_mem_N {t a : V} (h : a ∈ N G A t) : a ∈ A := (mem_N_iff.1 h).2

theorem mem_N_of_adj {t a : V} (h : G.Adj t a) (ha : a ∈ A) : a ∈ N G A t := mem_N_iff.2 ⟨h, ha⟩

theorem _root_.FaithfulUnitDistance.IsCubicGirthFive.sep_card_nbrs (hG : IsCubicGirthFive G) (v : V) :
    (G.neighborFinset v).card = 3 := by
  rw [card_neighborFinset_eq_degree]; exact hG.cubic v

theorem _root_.FaithfulUnitDistance.InT.sep_not_mem {s : V} (h : InT G A s) : s ∉ A := h.1

theorem mem_Tset {s : V} : s ∈ Tset G A ↔ InT G A s := by simp [Tset]

theorem _root_.FaithfulUnitDistance.InT.sep_not_isInner {s : V} (h : InT G A s) : ¬ IsInner G A s := fun h' => by
  have := h.2; have := h'.2; omega

theorem isInner_of_not_inT (hA : IsAnchorSet G A) {s : V} (hs : s ∉ A) (h : ¬ InT G A s) :
    IsInner G A s := by
  refine ⟨hs, ?_⟩
  have h2 := hA.2.2 s
  have : ¬ (forestGraph G A).degree s ≤ 1 := fun h' => h ⟨hs, h'⟩
  omega

theorem _root_.FaithfulUnitDistance.InT.sep_isTerminal_or_isIsolate {s : V} (h : InT G A s) : IsTerminal G A s ∨ IsIsolate G A s := by
  have := h.2
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 this with h' | h'
  · exact Or.inr ⟨h.1, h'⟩
  · exact Or.inl ⟨h.1, h'⟩

theorem _root_.FaithfulUnitDistance.IsTerminal.sep_inT {s : V} (h : IsTerminal G A s) : InT G A s := ⟨h.1, h.2.le⟩

theorem _root_.FaithfulUnitDistance.IsIsolate.sep_inT {s : V} (h : IsIsolate G A s) : InT G A s := ⟨h.1, by rw [h.2]; omega⟩

theorem _root_.FaithfulUnitDistance.IsTerminal.sep_not_isIsolate {s : V} (h : IsTerminal G A s) : ¬ IsIsolate G A s :=
  fun h' => by have := h.2; have := h'.2; omega

/-- A terminal has two anchors, `a` and one other. -/
theorem _root_.FaithfulUnitDistance.IsTerminal.sep_N_eq_pair (hG : IsCubicGirthFive G) {t a : V} (ht : IsTerminal G A t)
    (ha : a ∈ N G A t) : ∃ b, b ≠ a ∧ N G A t = {a, b} := by
  obtain ⟨p, q, hpq, hN⟩ := card_eq_two.1 (card_N_of_isTerminal hG ht)
  rw [hN] at ha
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨q, hpq.symm, hN⟩
  · exact ⟨p, hpq, by rw [hN, pair_comm]⟩

/-- (3) in the form used everywhere. -/
theorem N_inter_false (hG : IsCubicGirthFive G) {t t' a b : V} (htt' : t ≠ t') (hab : a ≠ b)
    (ha : a ∈ N G A t) (ha' : a ∈ N G A t') (hb : b ∈ N G A t) (hb' : b ∈ N G A t') : False := by
  have h := card_N_inter_le_one (A := A) hG htt'
  have : ({a, b} : Finset V) ⊆ N G A t ∩ N G A t' := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact mem_inter.2 ⟨ha, ha'⟩
    · exact mem_inter.2 ⟨hb, hb'⟩
  have := card_le_card this
  rw [card_pair hab] at this
  omega

/-- The girth condition for anchors: two sites with two common anchors are equal. -/
theorem eq_of_two_common (hG : IsCubicGirthFive G) {t t' a b : V} (hab : a ≠ b)
    (ha : a ∈ N G A t) (ha' : a ∈ N G A t') (hb : b ∈ N G A t) (hb' : b ∈ N G A t') : t = t' := by
  by_contra h
  exact N_inter_false hG h hab ha ha' hb hb'

/-! ### Active labels at an anchor -/

variable (G A) in
/-- The labels of `F` active at `a`, with their physical incidences. -/
noncomputable def actAt (F : Finset V) (c : V → V → ℝ) (a : V) : Finset V :=
  F.filter (fun s => a ∈ N G A s ∧ c s a ≠ 0)

theorem mem_actAt {F : Finset V} {c : V → V → ℝ} {a s : V} :
    s ∈ actAt G A F c a ↔ s ∈ F ∧ a ∈ N G A s ∧ c s a ≠ 0 := by
  simp [actAt]

theorem actAt_subset_nbrs {F : Finset V} {c : V → V → ℝ} {a : V} :
    actAt G A F c a ⊆ G.neighborFinset a := by
  intro s hs
  rw [mem_neighborFinset]
  exact (adj_of_mem_N (mem_actAt.1 hs).2.1).symm

theorem actAt_subset {F : Finset V} {c : V → V → ℝ} {a : V} : actAt G A F c a ⊆ F :=
  filter_subset _ _

theorem actAt_mono {F F' : Finset V} (h : F ⊆ F') {c : V → V → ℝ} {a : V} :
    actAt G A F c a ⊆ actAt G A F' c a := by
  intro s hs
  rw [mem_actAt] at hs ⊢
  exact ⟨h hs.1, hs.2⟩

theorem card_actAt_le (hG : IsCubicGirthFive G) {F : Finset V} {c : V → V → ℝ} {a : V} :
    (actAt G A F c a).card ≤ 3 := by
  rw [← hG.sep_card_nbrs a]; exact card_le_card actAt_subset_nbrs

theorem sum_eq_sum_actAt {F : Finset V} {c : V → V → ℝ} {u : V → ℂ} {a : V} :
    ∑ s ∈ F.filter (fun s => a ∈ N G A s), c s a • u s =
      ∑ s ∈ actAt G A F c a, c s a • u s := by
  rw [actAt, ← filter_filter]
  symm
  apply sum_filter_of_ne
  intro s _ hs h
  exact hs (by rw [h, zero_smul])

/-- **(9).** At an anchor with zero load whose active labels are pairwise non-parallel elements
of `T`: if some label is active, the anchor is rigid and all its three incidences are active. -/
theorem actAt_trivalent (hG : IsCubicGirthFive G) {F : Finset V} (hF : F ⊆ Tset G A)
    {u : V → ℂ} (hpar : ∀ s ∈ F, ∀ s' ∈ F, s ≠ s' → NonPar (u s) (u s'))
    (hu : ∀ s ∈ F, u s ≠ 0) {c : V → V → ℝ} {a : V} (ha : a ∈ A)
    (hbal : ∑ s ∈ F.filter (fun s => a ∈ N G A s), c s a • u s = 0)
    (hne : (actAt G A F c a).Nonempty) :
    (actAt G A F c a).card = 3 ∧ IsRigid G A a ∧ ∀ w, G.Adj a w → w ∈ actAt G A F c a := by
  rw [sum_eq_sum_actAt] at hbal
  have h3 : 3 ≤ (actAt G A F c a).card := by
    rcases card_zero_or_three_le (F := actAt G A F c a) (r := fun s => c s a) (d := u)
      (fun i hi j hj hij => hpar i (actAt_subset hi) j (actAt_subset hj) hij)
      (fun i hi => hu i (actAt_subset hi)) (fun i hi => (mem_actAt.1 hi).2.2) hbal with h | h
    · exact absurd (card_eq_zero.1 h) hne.ne_empty
    · exact h
  have hcard : (actAt G A F c a).card = 3 := le_antisymm (card_actAt_le hG) h3
  have heq : actAt G A F c a = G.neighborFinset a :=
    eq_of_subset_of_card_le actAt_subset_nbrs (by rw [hG.sep_card_nbrs, hcard])
  have hall : ∀ w, G.Adj a w → w ∈ actAt G A F c a := fun w hw => by
    rw [heq, mem_neighborFinset]; exact hw
  refine ⟨hcard, ⟨ha, fun w hw => ?_⟩, hall⟩
  exact mem_Tset.1 (hF (actAt_subset (hall w hw)))

/-- A rigid anchor has no inner neighbour. -/
theorem _root_.FaithfulUnitDistance.IsRigid.sep_card_inner {a : V} (h : IsRigid G A a) :
    ((G.neighborFinset a).filter (IsInner G A)).card = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro w hw
  exact (h.2 w ((mem_neighborFinset _ _ _).1 hw)).sep_not_isInner

/-- At an anchor with a non-zero load `w` not parallel to any label: at least two active labels;
if the anchor is not rigid, exactly two, these are its two neighbours in `T`, and it has exactly
one inner neighbour. -/
theorem actAt_load (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) {F : Finset V}
    (hF : F ⊆ Tset G A) {u : V → ℂ} {c : V → V → ℝ} {a : V} (ha : a ∈ A) {w : ℂ}
    (hw : w ≠ 0) (hpar : ∀ s ∈ F, NonPar w (u s))
    (hbal : ∑ s ∈ F.filter (fun s => a ∈ N G A s), c s a • u s = w) :
    2 ≤ (actAt G A F c a).card ∧ (¬ IsRigid G A a → (actAt G A F c a).card = 2 ∧
      ((G.neighborFinset a).filter (IsInner G A)).card = 1 ∧
      ∀ s, G.Adj a s → InT G A s → s ∈ actAt G A F c a) := by
  rw [sum_eq_sum_actAt] at hbal
  have h2 : 2 ≤ (actAt G A F c a).card :=
    two_le_card_of_sum_eq hw (fun i hi => hpar i (actAt_subset hi)) hbal
  refine ⟨h2, fun hnr => ?_⟩
  have : ∃ w0, G.Adj a w0 ∧ ¬ InT G A w0 := by
    by_contra h
    push_neg at h
    exact hnr ⟨ha, h⟩
  obtain ⟨w0, hw0, hw0T⟩ := this
  have hw0A : w0 ∉ A := hA.not_mem_of_adj ha hw0
  have hw0I : IsInner G A w0 := isInner_of_not_inT hA hw0A hw0T
  have hsub : actAt G A F c a ⊆ (G.neighborFinset a).erase w0 := by
    intro s hs
    refine mem_erase.2 ⟨?_, actAt_subset_nbrs hs⟩
    rintro rfl
    exact hw0T (mem_Tset.1 (hF (actAt_subset hs)))
  have hc2 : ((G.neighborFinset a).erase w0).card = 2 := by
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 hw0), hG.sep_card_nbrs]
  have hcard : (actAt G A F c a).card = 2 :=
    le_antisymm (hc2 ▸ card_le_card hsub) h2
  have heq : actAt G A F c a = (G.neighborFinset a).erase w0 :=
    eq_of_subset_of_card_le hsub (by rw [hc2, hcard])
  refine ⟨hcard, ?_, fun s hs hsT => ?_⟩
  · rw [card_eq_one]
    refine ⟨w0, ?_⟩
    ext v
    simp only [mem_filter, mem_neighborFinset, mem_singleton]
    constructor
    · rintro ⟨hv, hvI⟩
      by_contra hne
      have : v ∈ actAt G A F c a := by
        rw [heq]; exact mem_erase.2 ⟨hne, (mem_neighborFinset _ _ _).2 hv⟩
      exact (mem_Tset.1 (hF (actAt_subset this))).sep_not_isInner hvI
    · rintro rfl; exact ⟨hw0, hw0I⟩
  · rw [heq]
    refine mem_erase.2 ⟨?_, (mem_neighborFinset _ _ _).2 hs⟩
    rintro rfl
    exact hw0T hsT

/-! ### Active anchors of a label -/

variable (G A) in
/-- The anchors at which the label `t` is active (physical incidences). -/
noncomputable def actN (c : V → V → ℝ) (t : V) : Finset V := (N G A t).filter (fun a => c t a ≠ 0)

theorem mem_actN {c : V → V → ℝ} {t a : V} : a ∈ actN G A c t ↔ a ∈ N G A t ∧ c t a ≠ 0 := by
  simp [actN]

theorem actN_subset {c : V → V → ℝ} {t : V} : actN G A c t ⊆ N G A t := filter_subset _ _

/-- A label whose coefficients sum to zero is not active at exactly one anchor. -/
theorem card_actN_ne_one {c : V → V → ℝ} {t : V} (hsum : ∑ a ∈ N G A t, c t a = 0) :
    (actN G A c t).card ≠ 1 := by
  intro h
  obtain ⟨a, ha⟩ := card_eq_one.1 h
  rw [← sum_filter_ne_zero] at hsum
  change ∑ b ∈ actN G A c t, c t b = 0 at hsum
  rw [ha, sum_singleton] at hsum
  have : a ∈ actN G A c t := by rw [ha]; exact mem_singleton_self a
  exact (mem_actN.1 this).2 hsum

/-- An active terminal is active at both of its anchors. -/
theorem _root_.FaithfulUnitDistance.IsTerminal.sep_active_other (hG : IsCubicGirthFive G) {c : V → V → ℝ} {t a b : V}
    (ht : IsTerminal G A t) (hsum : ∑ v ∈ N G A t, c t v = 0) (hN : N G A t = {a, b})
    (hab : a ≠ b) (ha : c t a ≠ 0) : c t b ≠ 0 := by
  rw [hN, sum_pair hab] at hsum
  intro hb; rw [hb, add_zero] at hsum; exact ha hsum

/-! ### Sources, relays, entries -/

theorem _root_.FaithfulUnitDistance.IsSource.sep_isRigid {v : V} (h : IsSource G A v) : IsRigid G A v := h.1

theorem _root_.FaithfulUnitDistance.IsRelay.sep_isRigid {v : V} (h : IsRelay G A v) : IsRigid G A v := h.1

theorem _root_.FaithfulUnitDistance.IsSource.sep_exists_isolate {v : V} (h : IsSource G A v) :
    ∃ g, G.Adj v g ∧ IsIsolate G A g := by
  obtain ⟨g, hg⟩ := card_eq_one.1 h.2
  have : g ∈ (G.neighborFinset v).filter (IsIsolate G A) := by rw [hg]; exact mem_singleton_self g
  rw [mem_filter, mem_neighborFinset] at this
  exact ⟨g, this⟩

theorem _root_.FaithfulUnitDistance.IsSource.sep_isolate_unique {v g g' : V} (h : IsSource G A v) (hg : G.Adj v g)
    (hgi : IsIsolate G A g) (hg' : G.Adj v g') (hgi' : IsIsolate G A g') : g = g' := by
  obtain ⟨g0, h0⟩ := card_eq_one.1 h.2
  have h1 : g ∈ (G.neighborFinset v).filter (IsIsolate G A) :=
    mem_filter.2 ⟨(mem_neighborFinset _ _ _).2 hg, hgi⟩
  have h2 : g' ∈ (G.neighborFinset v).filter (IsIsolate G A) :=
    mem_filter.2 ⟨(mem_neighborFinset _ _ _).2 hg', hgi'⟩
  rw [h0, mem_singleton] at h1 h2
  rw [h1, h2]

theorem _root_.FaithfulUnitDistance.IsRelay.sep_not_isSource {v : V} (h : IsRelay G A v) : ¬ IsSource G A v := by
  intro hs
  obtain ⟨g, hg, hgi⟩ := hs.sep_exists_isolate
  exact (h.2.1 g hg).sep_not_isIsolate hgi

theorem _root_.FaithfulUnitDistance.IsEntry.sep_not_isOutgoing {v t : V} (h : IsEntry G A v t) : ¬ IsOutgoing G A v t := by
  rintro ⟨_, _, hs | ⟨_, ht'⟩⟩
  · exact h.1.sep_not_isSource hs
  · exact h.2.2 ht'

theorem _root_.FaithfulUnitDistance.IsOutgoing.sep_isTerminal {v t : V} (h : IsOutgoing G A v t) : IsTerminal G A t := h.2.1

theorem _root_.FaithfulUnitDistance.IsOutgoing.sep_adj {v t : V} (h : IsOutgoing G A v t) : G.Adj v t := h.1

/-- A source or relay has two distinct outgoing terminals. -/
theorem exists_two_outgoing (hG : IsCubicGirthFive G) {v : V}
    (h : IsSource G A v ∨ IsRelay G A v) :
    ∃ t t', t ≠ t' ∧ IsOutgoing G A v t ∧ IsOutgoing G A v t' := by
  rcases h with hs | hr
  · obtain ⟨g, hg, hgi⟩ := hs.sep_exists_isolate
    have hc : ((G.neighborFinset v).erase g).card = 2 := by
      rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 hg), hG.sep_card_nbrs]
    obtain ⟨t, t', htt', he⟩ := card_eq_two.1 hc
    have hmem : ∀ w, w ∈ (G.neighborFinset v).erase g → IsOutgoing G A v w := by
      intro w hw
      rw [mem_erase, mem_neighborFinset] at hw
      have hT := hs.1.2 w hw.2
      have hterm : IsTerminal G A w := by
        rcases hT.sep_isTerminal_or_isIsolate with h' | h'
        · exact h'
        · exact absurd (hs.sep_isolate_unique hw.2 h' hg hgi) hw.1
      exact ⟨hw.2, hterm, Or.inl hs⟩
    exact ⟨t, t', htt', hmem t (by rw [he]; simp), hmem t' (by rw [he]; simp)⟩
  · obtain ⟨t, t', ht, ht', hm⟩ := hr.2.2
    exact ⟨t, t', hm.2.2.1, ⟨ht, hm.1, Or.inr ⟨hr, t', ht', hm⟩⟩,
      ⟨ht', hm.2.1, Or.inr ⟨hr, t, ht, hm.symm⟩⟩⟩

/-! ### Propagation -/

theorem _root_.FaithfulUnitDistance.PropReach.sep_cases {I : V → V → Prop} {R₀ : Set V} {w : V}
    (h : PropReach G A I R₀ w) : w ∈ R₀ ∨ ∃ v t, PropReach G A I R₀ v ∧ IsOutgoing G A v t ∧
      w ∈ N G A t ∧ w ≠ v ∧ IsRigid G A w ∧ I t v ∧ I t w := by
  cases h with
  | base h => exact Or.inl h
  | step hv ht hw hne hr h1 h2 => exact Or.inr ⟨_, _, hv, ht, hw, hne, hr, h1, h2⟩

/-! ### Packets from labels -/

/-- Four anchors with a label `s_{ab}` for every pair, adjacent to both and with signature
`σ s_{ab} = {a, b}`, form a packet contained in `T'`. -/
theorem packet_of_sig (hG : IsCubicGirthFive G) {T' Q : Finset V} (hQA : Q ⊆ A)
    (hQ4 : Q.card = 4) (σ : V → Finset V)
    (h : ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∃ s ∈ T', G.Adj a s ∧ G.Adj b s ∧ σ s = {a, b}) :
    IsPacket G A Q ∧ ContainsPacket G T' Q := by
  refine ⟨⟨hQA, hQ4, fun a ha b hb hab => ?_, ?_⟩, ?_⟩
  · obtain ⟨s, _, h1, h2, _⟩ := h a ha b hb hab
    exact ⟨s, h1, h2⟩
  · intro a ha b hb c hc d hd t hab hcd hat hbt hct hdt
    obtain ⟨s1, _, h1, h2, h3⟩ := h a ha b hb hab
    obtain ⟨s2, _, h4, h5, h6⟩ := h c hc d hd hcd
    have e1 := hG.common_neighbour_unique hab hat hbt h1 h2
    have e2 := hG.common_neighbour_unique hcd hct hdt h4 h5
    rw [← h3, ← h6, ← e1, ← e2]
  · intro a ha b hb hab t hat hbt
    obtain ⟨s1, hs1, h1, h2, _⟩ := h a ha b hb hab
    rw [hG.common_neighbour_unique hab hat hbt h1 h2]
    exact hs1

end FaithfulUnitDistance.Sep
