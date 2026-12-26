module

public import FaithfulUnitDistance.Collapsed.SepLabels

@[expose] public section

/-!
# Theorem 3.10(b): the data, the key inequality, and Case 1

`SepData G A T' u x y n c` collects the situation of the proof of Theorem 3.10(b) at fixed
phases and a fixed `n`: a dependence of `T' ∪ {*}` with `u_* = n`, with the generic conditions
(pairwise non-parallel directions, `n` parallel to no `u_t`, and the forest bound).

`IsFull` is the paper's "full isolate". The stops of the propagation with the active incidences
are classified as in (12) (`stop_cases`, `stops_eq`), and Case 1 ("`x` and `y` rigid") is
`case1`.

**Deviation from the paper.** Besides the forest form of Lemma 3.6 (see `SepCycle`), the cycles
of Cases 2 and 3 are excluded through the inequalities `KI` and `KI0`, which bound the number of
edge labels inside a set of anchors from below by counting active incidences, and compare with
`forest_bound`.
-/

namespace FaithfulUnitDistance.Sep

open SimpleGraph Finset Complex
open scoped ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-! ### Finset helpers -/

theorem eq_pair_of_card_two_of_mem {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (h : s.card = 2) (ha : a ∈ s) : ∃ b, b ≠ a ∧ s = {a, b} := by
  obtain ⟨p, q, hpq, hs⟩ := card_eq_two.1 h
  rw [hs] at ha
  simp only [mem_insert, mem_singleton] at ha
  rcases ha with rfl | rfl
  · exact ⟨q, hpq.symm, hs⟩
  · exact ⟨p, hpq, by rw [hs, pair_comm]⟩

/-! ### Edge labels, boundaries, full isolates -/

section SepCore

variable (G A) in
/-- Edge labels in `T'` with both active anchors in `S`. -/
noncomputable def edgesIn (T' : Finset V) (c : V → V → ℝ) (S : Finset V) : Finset V :=
  T'.filter (fun t => (actN G A c t).card = 2 ∧ actN G A c t ⊆ S)

variable (G A) in
/-- Active incidences at `S` of labels of `T'` that are not edge labels inside `S`. -/
noncomputable def bdry (T' : Finset V) (c : V → V → ℝ) (S : Finset V) : ℕ :=
  ∑ t ∈ T'.filter (fun t => ¬ ((actN G A c t).card = 2 ∧ actN G A c t ⊆ S)),
    (actN G A c t ∩ S).card

variable (G A) in
/-- The active anchors. -/
noncomputable def actSet (T' : Finset V) (c : V → V → ℝ) : Finset V :=
  A.filter (fun a => (actAt G A T' c a).Nonempty)

variable (G A) in
/-- A full isolate: an isolate in `T'` active at its three anchors. -/
def IsFull (T' : Finset V) (c : V → V → ℝ) (g : V) : Prop :=
  g ∈ T' ∧ IsIsolate G A g ∧ actN G A c g = N G A g

variable (G A) in
/-- Active incidences as the relation `I t v` of Lemma 3.4. -/
def actI (T' : Finset V) (c : V → V → ℝ) (t v : V) : Prop := t ∈ actAt G A T' c v

theorem mem_actSet {T' : Finset V} {c : V → V → ℝ} {a : V} :
    a ∈ actSet G A T' c ↔ a ∈ A ∧ (actAt G A T' c a).Nonempty := by
  simp [actSet]

theorem mem_actAt_iff {T' : Finset V} {c : V → V → ℝ} {t a : V} (ht : t ∈ T') :
    t ∈ actAt G A T' c a ↔ a ∈ actN G A c t := by
  rw [mem_actAt, mem_actN]; tauto

theorem sum_card_actAt (T' : Finset V) (c : V → V → ℝ) (S : Finset V) :
    ∑ a ∈ S, (actAt G A T' c a).card = ∑ t ∈ T', (actN G A c t ∩ S).card := by
  have h1 : ∀ a, (actAt G A T' c a).card =
      ∑ t ∈ T', if a ∈ actN G A c t then 1 else 0 := by
    intro a
    rw [card_eq_sum_ones, actAt, sum_filter]
    exact sum_congr rfl fun t _ => if_congr mem_actN.symm rfl rfl
  have h2 : ∀ t, (actN G A c t ∩ S).card = ∑ a ∈ S, if a ∈ actN G A c t then 1 else 0 := by
    intro t
    rw [card_eq_sum_ones, inter_comm, ← filter_mem_eq_inter, sum_filter]
  simp_rw [h1, h2]
  exact sum_comm

theorem bdry_le (T' : Finset V) (c : V → V → ℝ) (S L : Finset V)
    (hL : ∀ t ∈ T', (actN G A c t ∩ S).Nonempty →
      ¬ ((actN G A c t).card = 2 ∧ actN G A c t ⊆ S) → t ∈ L) :
    bdry G A T' c S ≤ ∑ t ∈ L, (actN G A c t ∩ S).card := by
  unfold bdry
  rw [← sum_filter_ne_zero]
  apply sum_le_sum_of_subset_of_nonneg
  · intro t ht
    simp only [mem_filter] at ht
    exact hL t ht.1.1 (card_pos.1 (Nat.pos_of_ne_zero ht.2)) ht.1.2
  · intros; exact Nat.zero_le _

open Classical in
variable (G A) in
/-- The set `R` of Lemma 3.4 for the active incidences. -/
noncomputable def reachF (T' : Finset V) (c : V → V → ℝ) (R₀ : Finset V) : Finset V :=
  univ.filter (fun v => PropReach G A (actI G A T' c) ↑R₀ v)

open Classical in
variable (G A) in
/-- The stops of Lemma 3.4 for the active incidences. -/
noncomputable def stopF (T' : Finset V) (c : V → V → ℝ) (R₀ : Finset V) : Finset (V × V) :=
  univ.filter (fun p => IsStop G A (actI G A T' c) ↑R₀ p.1 p.2)

theorem mem_reachF {T' : Finset V} {c : V → V → ℝ} {R₀ : Finset V} {v : V} :
    v ∈ reachF G A T' c R₀ ↔ PropReach G A (actI G A T' c) ↑R₀ v := by
  classical
  simp [reachF]

theorem mem_stopF {T' : Finset V} {c : V → V → ℝ} {R₀ : Finset V} {p : V × V} :
    p ∈ stopF G A T' c R₀ ↔ IsStop G A (actI G A T' c) ↑R₀ p.1 p.2 := by
  classical
  simp [stopF]

theorem subset_reachF {T' : Finset V} {c : V → V → ℝ} {R₀ : Finset V} :
    R₀ ⊆ reachF G A T' c R₀ := fun v hv => mem_reachF.2 (PropReach.base hv)

/-! ### The data of Theorem 3.10 at fixed phases and a fixed `n` -/

variable (G A) in
/-- The situation in the proof of Theorem 3.10(b): a dependence of `T' ∪ {*}` with `u_* = n`,
the coefficients of `*` being `-1` at `x` and `1` at `y`, for directions satisfying the generic
conditions (pairwise non-parallel, `n` parallel to none, the forest form of Lemma 3.6). -/
structure SepData (T' : Finset V) (u : V → ℂ) (x y : V) (n : ℂ) (c : V → V → ℝ) : Prop where
  hG : IsCubicGirthFive G
  hA : IsMinimumSet G A
  hT : T' ⊆ Tset G A
  hx : x ∈ A
  hy : y ∈ A
  hxy : x ≠ y
  par : ∀ s ∈ T', ∀ s' ∈ T', s ≠ s' → NonPar (u s) (u s')
  unit : ∀ s ∈ T', u s ≠ 0
  npn : ∀ s ∈ T', NonPar n (u s)
  hn : n ≠ 0
  sum0 : ∀ t ∈ T', ∑ a ∈ N G A t, c t a = 0
  bal : ∀ a ∈ A, ∑ t ∈ T'.filter (fun t => a ∈ N G A t), c t a • u t =
    single x n a - single y n a
  forest : ∀ (S E : Finset V) (star : Bool), S ⊆ A → S.Nonempty →
    (∀ t ∈ E, t ∈ T' ∧ ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ actN G A c t = {a, b}) →
    (star = true → x ∈ S ∧ y ∈ S) →
    (∀ a ∈ S, 2 ≤ sdeg G A c x y E star a →
      (actAt G A T' c a).card + (if a = x ∨ a = y then 1 else 0) = 3) →
    (x ∈ S → y ∈ S → 2 ≤ sdeg G A c x y E star x → 2 ≤ sdeg G A c x y E star y →
      ∀ t ∈ T', x ∈ actN G A c t → y ∉ actN G A c t) →
    E.card + (if star = true then 1 else 0) + 1 ≤ S.card

namespace SepData

variable {T' : Finset V} {u : V → ℂ} {x y : V} {n : ℂ} {c : V → V → ℝ}

theorem sdeg_swap (E : Finset V) (star : Bool) (a : V) :
    sdeg G A c y x E star a = sdeg G A c x y E star a := by
  unfold sdeg
  congr 1
  exact if_congr (and_congr Iff.rfl or_comm) rfl rfl

/-- The roles of `x` and `y` are symmetric (with `n` replaced by `-n`). -/
theorem swap (D : SepData G A T' u x y n c) : SepData G A T' u y x (-n) c where
  hG := D.hG
  hA := D.hA
  hT := D.hT
  hx := D.hy
  hy := D.hx
  hxy := D.hxy.symm
  par := D.par
  unit := D.unit
  npn := fun s hs => (D.npn s hs).neg_left
  hn := neg_ne_zero.2 D.hn
  sum0 := D.sum0
  bal := fun a ha => by
    rw [D.bal a ha]
    simp only [single, Pi.single_apply]
    split_ifs <;> ring
  forest := fun S E star hSA hS hE hstar htri hii => by
    refine D.forest S E star hSA hS hE (fun h => (hstar h).symm) ?_ ?_
    · intro a ha h2
      rw [← sdeg_swap] at h2
      rw [← htri a ha h2]
      exact congrArg _ (if_congr or_comm rfl rfl)
    · intro hx hy h1 h2 t ht hxa hya
      rw [← sdeg_swap] at h1 h2
      exact hii hy hx h2 h1 t ht hya hxa

variable (D : SepData G A T' u x y n c)
include D

theorem bal_x : ∑ t ∈ T'.filter (fun t => x ∈ N G A t), c t x • u t = n := by
  rw [D.bal x D.hx]; simp [single, D.hxy]

theorem bal_ne {a : V} (ha : a ∈ A) (hax : a ≠ x) (hay : a ≠ y) :
    ∑ t ∈ T'.filter (fun t => a ∈ N G A t), c t a • u t = 0 := by
  rw [D.bal a ha]; simp [single, hax, hay]

/-- (9) at anchors other than `x, y`. -/
theorem act_ne {a : V} (ha : a ∈ A) (hax : a ≠ x) (hay : a ≠ y)
    (hne : (actAt G A T' c a).Nonempty) :
    (actAt G A T' c a).card = 3 ∧ IsRigid G A a ∧ ∀ w, G.Adj a w → w ∈ actAt G A T' c a :=
  actAt_trivalent D.hG D.hT D.par D.unit ha (D.bal_ne ha hax hay) hne

theorem act_x : 2 ≤ (actAt G A T' c x).card ∧ (¬ IsRigid G A x →
    (actAt G A T' c x).card = 2 ∧ ((G.neighborFinset x).filter (IsInner G A)).card = 1 ∧
      ∀ s, G.Adj x s → InT G A s → s ∈ actAt G A T' c x) :=
  actAt_load D.hG D.hA.1 D.hT D.hx D.hn (fun s hs => D.npn s hs) D.bal_x

theorem act_xy {a : V} (h : a = x ∨ a = y) : 2 ≤ (actAt G A T' c a).card ∧ (¬ IsRigid G A a →
    (actAt G A T' c a).card = 2 ∧ ((G.neighborFinset a).filter (IsInner G A)).card = 1 ∧
      ∀ s, G.Adj a s → InT G A s → s ∈ actAt G A T' c a) := by
  rcases h with rfl | rfl
  · exact D.act_x
  · exact D.swap.act_x

theorem nonrigid_mem {a : V} (ha : a ∈ A) (hne : (actAt G A T' c a).Nonempty)
    (hr : ¬ IsRigid G A a) : a = x ∨ a = y := by
  by_contra h
  push_neg at h
  exact hr (D.act_ne ha h.1 h.2 hne).2.1

theorem card3_of_ne {a : V} (ha : a ∈ A) (hax : a ≠ x) (hay : a ≠ y)
    (hne : (actAt G A T' c a).Nonempty) : (actAt G A T' c a).card = 3 :=
  (D.act_ne ha hax hay hne).1

theorem x_active : (actAt G A T' c x).Nonempty :=
  card_pos.1 (by have := D.act_x.1; omega)

theorem y_active : (actAt G A T' c y).Nonempty := D.swap.x_active

/-- Active labels are edge labels or full isolates. -/
theorem label {t : V} (ht : t ∈ T') :
    actN G A c t = ∅ ∨ (actN G A c t).card = 2 ∨ IsFull G A T' c t := by
  have hT := mem_Tset.1 (D.hT ht)
  have hle : (actN G A c t).card ≤ (N G A t).card := card_le_card actN_subset
  have hne1 := card_actN_ne_one (D.sum0 t ht)
  rcases hT.sep_isTerminal_or_isIsolate with h | h
  · rw [card_N_of_isTerminal D.hG h] at hle
    interval_cases hc : (actN G A c t).card
    · exact Or.inl (card_eq_zero.1 hc)
    · exact absurd rfl hne1
    · exact Or.inr (Or.inl rfl)
  · rw [card_N_of_isIsolate D.hG h] at hle
    interval_cases hc : (actN G A c t).card
    · exact Or.inl (card_eq_zero.1 hc)
    · exact absurd rfl hne1
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨ht, h, eq_of_subset_of_card_le actN_subset
        (by rw [hc, card_N_of_isIsolate D.hG h])⟩)

theorem full_card {g : V} (hg : IsFull G A T' c g) : (actN G A c g).card = 3 := by
  rw [hg.2.2]; exact card_N_of_isIsolate D.hG hg.2.1

theorem full_active {g a : V} (hg : IsFull G A T' c g) (ha : a ∈ N G A g) :
    g ∈ actAt G A T' c a := by
  rw [mem_actAt_iff hg.1, hg.2.2]; exact ha

theorem active_of_actN {t a : V} (ht : t ∈ T') (ha : a ∈ actN G A c t) :
    (actAt G A T' c a).Nonempty := ⟨t, (mem_actAt_iff ht).2 ha⟩

theorem mem_actSet_of_actN {t a : V} (ht : t ∈ T') (ha : a ∈ actN G A c t) :
    a ∈ actSet G A T' c :=
  mem_actSet.2 ⟨mem_A_of_mem_N (actN_subset ha), D.active_of_actN ht ha⟩

/-- An active label which is not full is an edge label. -/
theorem edge_of_not_full {t : V} (ht : t ∈ T') (hne : (actN G A c t).Nonempty)
    (hf : ¬ IsFull G A T' c t) : (actN G A c t).card = 2 := by
  rcases D.label ht with h | h | h
  · exact absurd h hne.ne_empty
  · exact h
  · exact absurd h hf

/-- With the activity at `x, y`: a full isolate contains a source unless `x, y` are both in it and
both not rigid. -/
theorem full_source {g : V} (hg : IsFull G A T' c g)
    (h : ¬ (x ∈ N G A g ∧ y ∈ N G A g ∧ ¬ IsRigid G A x ∧ ¬ IsRigid G A y)) :
    ∃ v ∈ N G A g, IsSource G A v := by
  have hrig_of : ∀ a ∈ N G A g, a ≠ x → a ≠ y → IsRigid G A a := fun a ha h1 h2 =>
    (D.act_ne (mem_A_of_mem_N ha) h1 h2 ⟨g, D.full_active hg ha⟩).2.1
  by_cases hx' : x ∈ N G A g ∧ ¬ IsRigid G A x
  · refine locks_c D.hG D.hA hg.2.1 hx'.1 (fun a ha hax => ?_) ?_
    · by_cases hay : a = y
      · subst hay
        by_contra hr
        exact h ⟨hx'.1, ha, hx'.2, hr⟩
      · exact hrig_of a ha hax hay
    · rw [(D.act_x.2 hx'.2).2.1]
  by_cases hy' : y ∈ N G A g ∧ ¬ IsRigid G A y
  · refine locks_c D.hG D.hA hg.2.1 hy'.1 (fun a ha hay => ?_) ?_
    · by_cases hax : a = x
      · subst hax
        by_contra hr
        exact hx' ⟨ha, hr⟩
      · exact hrig_of a ha hax hay
    · rw [(D.swap.act_x.2 hy'.2).2.1]
  have hall : ∀ a ∈ N G A g, IsRigid G A a := by
    intro a ha
    by_cases hax : a = x
    · subst hax; by_contra hr; exact hx' ⟨ha, hr⟩
    by_cases hay : a = y
    · subst hay; by_contra hr; exact hy' ⟨ha, hr⟩
    exact hrig_of a ha hax hay
  have hne : (N G A g).Nonempty := card_pos.1 (by rw [card_N_of_isIsolate D.hG hg.2.1]; omega)
  obtain ⟨r, hr⟩ := hne
  refine locks_c D.hG D.hA hg.2.1 hr (fun a ha _ => hall a ha) ?_
  rw [(hall r hr).sep_card_inner]; omega

/-! ### The key inequality (forest form of Lemma 3.6 plus double counting) -/

/-- **Key inequality.** For a non-empty set `S` of active anchors, at whose elements in
`{x, y}` exactly two labels of `T'` are active: `|S| + 2 ≤ bdry(S) + |S ∩ {x, y}|`. -/
theorem KI (S : Finset V) (hSA : S ⊆ A) (hS : S.Nonempty)
    (hact : ∀ a ∈ S, (actAt G A T' c a).Nonempty)
    (h2 : ∀ a ∈ S, a = x ∨ a = y → (actAt G A T' c a).card = 2)
    (hii : x ∈ S → y ∈ S → 2 ≤ sdeg G A c x y (edgesIn G A T' c S) false x →
      2 ≤ sdeg G A c x y (edgesIn G A T' c S) false y →
      ∀ t ∈ T', x ∈ actN G A c t → y ∉ actN G A c t) :
    S.card + 2 ≤ bdry G A T' c S + (S.filter (fun a => a = x ∨ a = y)).card := by
  have h3 : ∀ a ∈ S, (actAt G A T' c a).card + (if a = x ∨ a = y then 1 else 0) = 3 := by
    intro a ha
    by_cases hxy : a = x ∨ a = y
    · rw [if_pos hxy, h2 a ha hxy]
    · push_neg at hxy
      rw [if_neg (by tauto), D.card3_of_ne (hSA ha) hxy.1 hxy.2 (hact a ha)]
  have hf := D.forest S (edgesIn G A T' c S) false hSA hS ?_ (by simp)
    (fun a ha _ => h3 a ha) hii
  · simp only [Bool.false_eq_true, if_false, add_zero] at hf
    have hsum := sum_card_actAt (G := G) (A := A) T' c S
    rw [← sum_filter_add_sum_filter_not T'
      (fun t => (actN G A c t).card = 2 ∧ actN G A c t ⊆ S)] at hsum
    have hE : ∑ t ∈ T'.filter (fun t => (actN G A c t).card = 2 ∧ actN G A c t ⊆ S),
        (actN G A c t ∩ S).card = 2 * (edgesIn G A T' c S).card := by
      rw [edgesIn, card_eq_sum_ones, mul_sum]
      refine sum_congr rfl fun t ht => ?_
      rw [mem_filter] at ht
      rw [inter_eq_left.2 ht.2.2, ht.2.1, mul_one]
    have h3' : ∑ a ∈ S, (actAt G A T' c a).card + (S.filter (fun a => a = x ∨ a = y)).card =
        3 * S.card := by
      rw [card_filter, ← sum_add_distrib, sum_congr rfl h3, sum_const, smul_eq_mul, mul_comm]
    unfold bdry
    omega
  · intro t ht
    rw [edgesIn, mem_filter] at ht
    obtain ⟨p, q, hpq, he⟩ := card_eq_two.1 ht.2.1
    exact ⟨ht.1, p, ht.2.2 (by rw [he]; simp), q, ht.2.2 (by rw [he]; simp), hpq, he⟩

/-- The `|actN g ∩ S|` of a label is at most `|N_g| - 1` if one anchor of it is outside `S`. -/
theorem card_actN_inter_le {t v : V} {S : Finset V} (hv : v ∈ N G A t) (hvS : v ∉ S) :
    (actN G A c t ∩ S).card ≤ (N G A t).card - 1 := by
  have : actN G A c t ∩ S ⊆ (N G A t).erase v := by
    intro a ha
    rw [mem_inter] at ha
    exact mem_erase.2 ⟨fun h => hvS (h ▸ ha.2), actN_subset ha.1⟩
  have := card_le_card this
  rw [card_erase_of_mem hv] at this
  exact this

/-! ### Propagation with the active incidences -/

theorem reach {R₀ : Finset V}
    (hR₀ : ∀ v ∈ R₀, IsSource G A v ∧ (actAt G A T' c v).Nonempty) {v : V}
    (h : PropReach G A (actI G A T' c) ↑R₀ v) :
    IsRigid G A v ∧ (actAt G A T' c v).Nonempty ∧ (IsSource G A v ∨ IsRelay G A v) := by
  refine ⟨?_, ?_, propagation_mem D.hG D.hA _ (fun v hv => Or.inl (hR₀ v hv).1) h⟩
  · cases h with
    | base hv => exact (hR₀ _ hv).1.1
    | step _ _ _ _ hr _ _ => exact hr
  · cases h with
    | base hv => exact (hR₀ _ hv).2
    | step _ _ _ _ _ _ h2 => exact ⟨_, h2⟩

/-- A terminal is outgoing at no two elements of `R` (Lemma 3.3(b)). -/
theorem outgoing_unique {R₀ : Finset V}
    (hR₀ : ∀ v ∈ R₀, IsSource G A v ∧ (actAt G A T' c v).Nonempty) {v v' t : V}
    (hv : PropReach G A (actI G A T' c) ↑R₀ v) (hv' : PropReach G A (actI G A T' c) ↑R₀ v')
    (h1 : IsOutgoing G A v t) (h2 : IsOutgoing G A v' t) : v = v' := by
  by_contra hne
  obtain ⟨hr, _, hsr⟩ := D.reach hR₀ hv
  obtain ⟨hr', _, _⟩ := D.reach hR₀ hv'
  have hvN : v ∈ N G A t := mem_N_of_adj h1.sep_adj.symm hr.1
  have hvN' : v' ∈ N G A t := mem_N_of_adj h2.sep_adj.symm hr'.1
  obtain ⟨b, hbv, hN⟩ := h1.sep_isTerminal.sep_N_eq_pair D.hG hvN
  have hb : v' = b := by
    rw [hN] at hvN'
    simp only [mem_insert, mem_singleton] at hvN'
    rcases hvN' with h | h
    · exact absurd h.symm hne
    · exact h
  subst hb
  have hentry := locks_b D.hG D.hA h1.sep_isTerminal hne hN hr hr' (by
    rcases hsr with hs | hs
    · exact Or.inl hs.sep_exists_isolate
    · exact Or.inr ⟨hs, h1⟩)
  exact hentry.sep_not_isOutgoing h2

/-- The two kinds of stops (12). -/
theorem stop_cases {R₀ : Finset V}
    (hR₀ : ∀ v ∈ R₀, IsSource G A v ∧ (actAt G A T' c v).Nonempty)
    {t v : V} (hs : IsStop G A (actI G A T' c) ↑R₀ t v) :
    (t ∉ actAt G A T' c v ∧ (v = x ∨ v = y) ∧ IsRigid G A v ∧ G.Adj v t) ∨
    (t ∈ actAt G A T' c v ∧ ∃ w, w ≠ v ∧ N G A t = {v, w} ∧ (w = x ∨ w = y) ∧
      ¬ IsRigid G A w ∧ t ∈ actAt G A T' c w) := by
  obtain ⟨hv, hout, w, hwN, hwv, hcond⟩ := hs
  obtain ⟨hvr, hva, _⟩ := D.reach hR₀ hv
  have hvN : v ∈ N G A t := mem_N_of_adj hout.sep_adj.symm hvr.1
  by_cases hI : t ∈ actAt G A T' c v
  · right
    obtain ⟨b, hbv, hN⟩ := hout.sep_isTerminal.sep_N_eq_pair D.hG hvN
    have hwb : w = b := by
      rw [hN] at hwN
      simp only [mem_insert, mem_singleton] at hwN
      rcases hwN with h | h
      · exact absurd h hwv
      · exact h
    subst hwb
    have htT := actAt_subset hI
    have hw : t ∈ actAt G A T' c w := mem_actAt.2 ⟨htT, hwN,
      hout.sep_isTerminal.sep_active_other D.hG (D.sum0 t htT) hN hwv.symm (mem_actAt.1 hI).2.2⟩
    have hnr : ¬ IsRigid G A w := by
      rcases hcond with h | h | h
      · exact h
      · exact absurd hI h
      · exact absurd hw h
    exact ⟨hI, w, hwv, hN, D.nonrigid_mem (mem_A_of_mem_N hwN) ⟨t, hw⟩ hnr, hnr, hw⟩
  · left
    refine ⟨hI, ?_, hvr, hout.sep_adj⟩
    by_contra hxy
    push_neg at hxy
    exact hI ((D.act_ne hvr.1 hxy.1 hxy.2 hva).2.2 t hout.sep_adj)

/-- Distinct stops have distinct terminals. -/
theorem stop_inj {R₀ : Finset V}
    (hR₀ : ∀ v ∈ R₀, IsSource G A v ∧ (actAt G A T' c v).Nonempty) :
    Set.InjOn Prod.fst (stopF G A T' c R₀ : Set (V × V)) := by
  intro p hp q hq h
  rw [mem_coe, mem_stopF] at hp hq
  have h2 : p.2 = q.2 := D.outgoing_unique hR₀ hp.1 hq.1 hp.2.1 (h ▸ hq.2.1)
  exact Prod.ext h h2

/-- The number of stops is `|R| + |R₀|`. -/
theorem stops_eq {R₀ : Finset V} (hR₀ : ∀ v ∈ R₀, IsSource G A v) :
    (stopF G A T' c R₀).card = (reachF G A T' c R₀).card + R₀.card := by
  classical
  have h := propagation_card_sources D.hG D.hA (actI G A T' c) (R₀ := (↑R₀ : Set V))
    (fun v hv => hR₀ v hv)
  have e1 : {p : V × V | IsStop G A (actI G A T' c) ↑R₀ p.1 p.2} =
      ↑(stopF G A T' c R₀) := by
    ext p; simp [mem_stopF]
  have e2 : {v | PropReach G A (actI G A T' c) ↑R₀ v} = ↑(reachF G A T' c R₀) := by
    ext v; simp [mem_reachF]
  rw [e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset, Set.ncard_coe_finset] at h
  exact h

/-- Two inactive incidences at `x` or `y` coincide. -/
theorem inactive_unique {v t t' : V} (hv : v = x ∨ v = y) (ht : G.Adj v t) (ht' : G.Adj v t')
    (h1 : t ∉ actAt G A T' c v) (h2 : t' ∉ actAt G A T' c v) : t = t' := by
  have hc : ((G.neighborFinset v) \ actAt G A T' c v).card ≤ 1 := by
    rw [card_sdiff_of_subset actAt_subset_nbrs, D.hG.sep_card_nbrs]
    have := (D.act_xy hv).1
    omega
  exact card_le_one.1 hc t (mem_sdiff.2 ⟨(mem_neighborFinset _ _ _).2 ht, h1⟩) t'
    (mem_sdiff.2 ⟨(mem_neighborFinset _ _ _).2 ht', h2⟩)

/-! ### There is no full isolate: Case 1 -/

theorem case1 (hrx : IsRigid G A x) (hry : IsRigid G A y) {g : V}
    (hg : IsFull G A T' c g) : False := by
  obtain ⟨v, hvN, hvs⟩ := D.full_source hg (by tauto)
  have hR₀ : ∀ w ∈ ({v} : Finset V), IsSource G A w ∧ (actAt G A T' c w).Nonempty := by
    intro w hw
    rw [mem_singleton] at hw
    subst hw
    exact ⟨hvs, ⟨g, D.full_active hg hvN⟩⟩
  have heq := D.stops_eq (R₀ := {v}) (fun w hw => (hR₀ w hw).1)
  have hle : (stopF G A T' c {v}).card ≤ (reachF G A T' c {v}).card := by
    apply card_le_card_of_injOn Prod.snd
    · intro p hp
      rw [mem_coe, mem_stopF] at hp
      exact mem_coe.2 (mem_reachF.2 hp.1)
    · intro p hp q hq h
      rw [mem_coe, mem_stopF] at hp hq
      have kA : ∀ {t w : V}, IsStop G A (actI G A T' c) ↑({v} : Finset V) t w →
          t ∉ actAt G A T' c w ∧ (w = x ∨ w = y) ∧ G.Adj w t := by
        intro t w hs
        rcases D.stop_cases hR₀ hs with h | ⟨_, w', _, _, hw', hnr, _⟩
        · exact ⟨h.1, h.2.1, h.2.2.2⟩
        · rcases hw' with rfl | rfl
          · exact absurd hrx hnr
          · exact absurd hry hnr
      obtain ⟨a1, a2, a3⟩ := kA hp
      obtain ⟨b1, _, b3⟩ := kA hq
      rw [h] at a1 a2 a3
      exact Prod.ext (D.inactive_unique a2 a3 b3 a1 b1) h
  rw [heq, card_singleton] at hle
  omega

end SepData

end SepCore

end FaithfulUnitDistance.Sep
