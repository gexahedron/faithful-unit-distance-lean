module

public import FaithfulUnitDistance.Collapsed.SepCore1

@[expose] public section

/-!
# Theorem 3.10(b): Case 2 (exactly one of `x`, `y` rigid)

Follows the paper: one source per full isolate, at most three stops, then the two sub-cases
`|R| = 1` (`c2_R1`) and `|R| = 2` (`c2_R2`), each ending in the forest bound instead of an
explicit cycle (see `SepCycle`).
-/

namespace FaithfulUnitDistance.Sep

open SimpleGraph Finset Complex
open scoped ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

theorem eq_singleton_of_card_one_mem {α : Type*} {s : Finset α} {a : α} (h : s.card = 1)
    (ha : a ∈ s) : s = {a} := by
  obtain ⟨b, rfl⟩ := card_eq_one.1 h
  rw [mem_singleton] at ha
  rw [ha]

theorem eq_of_card_two_mem {α : Type*} [DecidableEq α] {s : Finset α} {a b o : α}
    (h : s.card = 2) (ha : a ∈ s) (hb : b ∈ s) (ho : o ∈ s) (hao : a ≠ o) (hbo : b ≠ o) :
    a = b := by
  have hs : s = {a, o} := (eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.2 ho))
    (by rw [h, card_pair hao])).symm
  rw [hs] at hb
  simp only [mem_insert, mem_singleton] at hb
  rcases hb with hb | hb
  · exact hb.symm
  · exact absurd hb hbo

theorem ne_of_card_N_ne {t t' : V} (h : (N G A t).card ≠ (N G A t').card) : t ≠ t' := by
  rintro rfl; exact h rfl

theorem actN_inter_empty_of_N_pair {c : V → V → ℝ} {t p q : V} {S : Finset V}
    (hN : N G A t = {p, q}) (hp : p ∉ S) (hq : q ∉ S) : ¬ (actN G A c t ∩ S).Nonempty := by
  rintro ⟨a, ha⟩
  rw [mem_inter] at ha
  have := actN_subset ha.1
  rw [hN] at this
  simp only [mem_insert, mem_singleton] at this
  rcases this with rfl | rfl
  · exact hp ha.2
  · exact hq ha.2

section SepCore2

namespace SepData

variable {T' : Finset V} {u : V → ℂ} {x y : V} {n : ℂ} {c : V → V → ℝ}
variable (D : SepData G A T' u x y n c)
include D

theorem KI0 (S : Finset V) (hSA : S ⊆ A) (hS : S.Nonempty)
    (hact : ∀ a ∈ S, (actAt G A T' c a).Nonempty) (hx : x ∉ S) (hy : y ∉ S) :
    S.card + 2 ≤ bdry G A T' c S := by
  have := D.KI S hSA hS hact (fun a ha h => by rcases h with rfl | rfl <;> contradiction)
    (fun h => absurd h hx)
  have h0 : (S.filter (fun a => a = x ∨ a = y)).card = 0 := by
    rw [card_eq_zero, filter_eq_empty_iff]
    rintro a ha (rfl | rfl) <;> contradiction
  omega

theorem mem_actSet_sdiff {X : Finset V} {a : V} :
    a ∈ actSet G A T' c \ X ↔ a ∈ A ∧ (actAt G A T' c a).Nonempty ∧ a ∉ X := by
  rw [mem_sdiff, mem_actSet, and_assoc]

theorem full_N_card {g : V} (hg : IsFull G A T' c g) : (N G A g).card = 3 :=
  card_N_of_isIsolate D.hG hg.2.1

theorem N_card_of_pair {t p q : V} (hpq : p ≠ q) (h : N G A t = {p, q}) : (N G A t).card = 2 := by
  rw [h, card_pair hpq]

theorem actN_eq_of_pair {t p q : V} (ht : t ∈ T') (hN : N G A t = {p, q})
    (hp : t ∈ actAt G A T' c p) (hq : t ∈ actAt G A T' c q) : actN G A c t = {p, q} := by
  refine eq_of_subset_of_card_le (fun a ha => ?_) ?_
  · rw [← hN]; exact actN_subset ha
  · refine le_trans (card_le_card (s := {p, q}) ?_) le_rfl
    intro a ha
    simp only [mem_insert, mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact (mem_actAt_iff ht).1 hp
    · exact (mem_actAt_iff ht).1 hq

/-! ### Case 2: exactly one of `x, y` is rigid -/

theorem c2_label (hrx : IsRigid G A x) (hry : ¬ IsRigid G A y) {R₀ : Finset V}
    (hR₀ : ∀ v ∈ R₀, IsSource G A v ∧ (actAt G A T' c v).Nonempty)
    {t v : V} (hs : IsStop G A (actI G A T' c) ↑R₀ t v) :
    (t ∉ actAt G A T' c v ∧ v = x ∧ G.Adj x t) ∨
    (t ∈ actAt G A T' c v ∧ v ≠ y ∧ N G A t = {v, y} ∧ t ∈ actAt G A T' c y) := by
  rcases D.stop_cases hR₀ hs with ⟨h1, h2, h3, h4⟩ | ⟨h1, w, hwv, hN, hw, hnr, hwa⟩
  · left
    rcases h2 with rfl | rfl
    · exact ⟨h1, rfl, h4⟩
    · exact absurd h3 hry
  · right
    rcases hw with rfl | rfl
    · exact absurd hrx hnr
    · exact ⟨h1, hwv.symm, hN, hwa⟩

theorem c2_KA (hrx : IsRigid G A x) (hry : ¬ IsRigid G A y) {R₀ : Finset V}
    (hR₀ : ∀ v ∈ R₀, IsSource G A v ∧ (actAt G A T' c v).Nonempty) :
    ((stopF G A T' c R₀).filter (fun p => p.1 ∉ actAt G A T' c p.2)).card ≤ 1 := by
  rw [card_le_one]
  intro p hp q hq
  rw [mem_filter, mem_stopF] at hp hq
  rcases D.c2_label hrx hry hR₀ hp.1 with ⟨a1, a2, a3⟩ | h
  · rcases D.c2_label hrx hry hR₀ hq.1 with ⟨b1, b2, b3⟩ | h
    · rw [a2] at a1; rw [b2] at b1
      exact Prod.ext (D.inactive_unique (Or.inl rfl) a3 b3 a1 b1) (a2.trans b2.symm)
    · exact absurd h.1 hq.2
  · exact absurd h.1 hp.2

theorem c2_EX (hrx : IsRigid G A x) (hry : ¬ IsRigid G A y) {R₀ : Finset V}
    (hR₀ : ∀ v ∈ R₀, IsSource G A v ∧ (actAt G A T' c v).Nonempty) :
    ((stopF G A T' c R₀).filter (fun p => p.1 ∈ actAt G A T' c p.2)).card ≤ 2 := by
  calc _ ≤ (actAt G A T' c y).card := by
        apply card_le_card_of_injOn Prod.fst
        · intro p hp
          rw [mem_coe, mem_filter, mem_stopF] at hp
          rcases D.c2_label hrx hry hR₀ hp.1 with h | h
          · exact absurd hp.2 h.1
          · exact mem_coe.2 h.2.2.2
        · exact (D.stop_inj hR₀).mono (fun p hp => by
            rw [mem_coe, mem_filter] at hp; exact mem_coe.2 hp.1)
    _ = 2 := ((D.act_xy (Or.inr rfl)).2 hry).1

theorem c2_bound (hrx : IsRigid G A x) (hry : ¬ IsRigid G A y) {R₀ : Finset V}
    (hR₀ : ∀ v ∈ R₀, IsSource G A v ∧ (actAt G A T' c v).Nonempty) :
    (stopF G A T' c R₀).card ≤ 3 := by
  have h := card_filter_add_card_filter_not (s := stopF G A T' c R₀)
    (fun p => p.1 ∈ actAt G A T' c p.2)
  have h1 := D.c2_KA hrx hry hR₀
  have h2 := D.c2_EX hrx hry hR₀
  omega

/-- Case 2, `|R| = 1`. -/
theorem c2_R1 (hry : ¬ IsRigid G A y) {g t : V} (hg : IsFull G A T' c g)
    (hxg : x ∈ N G A g) (huniq : ∀ g', IsFull G A T' c g' → g' = g)
    (hx2 : (actAt G A T' c x).card = 2) (hNt : N G A t = {x, y})
    (htx : t ∈ actAt G A T' c x) : False := by
  have htT := actAt_subset htx
  have hgt : g ≠ t := ne_of_card_N_ne (by rw [D.full_N_card hg, D.N_card_of_pair D.hxy hNt]; omega)
  have hax : actAt G A T' c x = {g, t} := by
    refine (eq_of_subset_of_card_le (s := {g, t}) ?_ ?_).symm
    · intro s hs
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact D.full_active hg hxg
      · exact htx
    · rw [hx2, card_pair hgt]
  have hyg : y ∉ N G A g := fun h => hgt (eq_of_two_common D.hG D.hxy hxg
    (by rw [hNt]; simp) h (by rw [hNt]; simp))
  set S := (actSet G A T' c).erase x with hSdef
  have hmemS : ∀ a, a ∈ S ↔ a ∈ A ∧ (actAt G A T' c a).Nonempty ∧ a ≠ x := by
    intro a; rw [hSdef, mem_erase, mem_actSet]; tauto
  have hyS : y ∈ S := (hmemS y).2 ⟨D.hy, D.y_active, D.hxy.symm⟩
  have hgS : ∀ a ∈ N G A g, a ≠ x → a ∈ S := fun a ha hax' =>
    (hmemS a).2 ⟨mem_A_of_mem_N ha, ⟨g, D.full_active hg ha⟩, hax'⟩
  have hKI := D.KI S (fun a ha => ((hmemS a).1 ha).1) ⟨y, hyS⟩ (fun a ha => ((hmemS a).1 ha).2.1)
    (fun a ha h => by
      rcases h with rfl | rfl
      · exact absurd rfl ((hmemS _).1 ha).2.2
      · exact ((D.act_xy (Or.inr rfl)).2 hry).1)
    (fun h => absurd rfl ((hmemS x).1 h).2.2)
  have hf : (S.filter (fun a => a = x ∨ a = y)).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    rw [mem_filter] at ha hb
    have h1 : a = y := ha.2.resolve_left ((hmemS a).1 ha.1).2.2
    have h2 : b = y := hb.2.resolve_left ((hmemS b).1 hb.1).2.2
    rw [h1, h2]
  have hb : bdry G A T' c S ≤ 3 := by
    refine (bdry_le T' c S {g, t} ?_).trans ?_
    · intro t' ht' hne hnot
      rcases D.label ht' with h | h | h
      · rw [h, empty_inter] at hne; exact absurd hne (by simp)
      · have : ¬ actN G A c t' ⊆ S := fun h' => hnot ⟨h, h'⟩
        obtain ⟨b, hb, hbS⟩ := not_subset.1 this
        have hbact := D.mem_actSet_of_actN ht' hb
        have hbx : b = x := by
          by_contra hbx
          exact hbS ((hmemS b).2 ⟨(mem_actSet.1 hbact).1, (mem_actSet.1 hbact).2, hbx⟩)
        subst hbx
        rw [← hax]
        exact (mem_actAt_iff ht').2 hb
      · rw [huniq t' h]; simp
    · rw [sum_pair hgt]
      have h1 := D.card_actN_inter_le (c := c) hxg (show x ∉ S from fun h => ((hmemS x).1 h).2.2 rfl)
      have h2 := D.card_actN_inter_le (c := c) (t := t) (by rw [hNt]; simp)
        (show x ∉ S from fun h => ((hmemS x).1 h).2.2 rfl)
      rw [D.full_N_card hg] at h1
      rw [D.N_card_of_pair D.hxy hNt] at h2
      omega
  have hS3 : 3 ≤ S.card := by
    have hsub : insert y ((N G A g).erase x) ⊆ S := by
      intro a ha
      rw [mem_insert, mem_erase] at ha
      rcases ha with rfl | ⟨h1, h2⟩
      · exact hyS
      · exact hgS a h2 h1
    have := card_le_card hsub
    rw [card_insert_of_notMem (fun h => hyg (mem_erase.1 h).2), card_erase_of_mem hxg,
      D.full_N_card hg] at this
    omega
  omega

/-- Case 2, `|R| = 2`. -/
theorem c2_R2 (hry : ¬ IsRigid G A y) {g v t₁ tv tx : V} (hg : IsFull G A T' c g)
    (hvN : v ∈ N G A g) (huniq : ∀ g', IsFull G A T' c g' → g' = g)
    (hvx : v ≠ x) (hvy : v ≠ y) (hx2 : (actAt G A T' c x).card = 2)
    (h1 : N G A t₁ = {v, x}) (h2 : N G A tv = {v, y}) (h3 : N G A tx = {x, y})
    (h1v : t₁ ∈ actAt G A T' c v) (h1x : t₁ ∈ actAt G A T' c x)
    (h2v : tv ∈ actAt G A T' c v) (h2y : tv ∈ actAt G A T' c y)
    (h3x : tx ∈ actAt G A T' c x) (h3y : tx ∈ actAt G A T' c y) : False := by
  have hxg : x ∉ N G A g := fun h => by
    have := eq_of_two_common D.hG hvx hvN (by rw [h1]; simp) h (by rw [h1]; simp)
    exact ne_of_card_N_ne (by rw [D.full_N_card hg, D.N_card_of_pair hvx h1]; omega) this
  have hyg : y ∉ N G A g := fun h => by
    have := eq_of_two_common D.hG hvy hvN (by rw [h2]; simp) h (by rw [h2]; simp)
    exact ne_of_card_N_ne (by rw [D.full_N_card hg, D.N_card_of_pair hvy h2]; omega) this
  have hav : actAt G A T' c v ⊆ {g, t₁, tv} := by
    have hgt1 : g ≠ t₁ := ne_of_card_N_ne (by rw [D.full_N_card hg, D.N_card_of_pair hvx h1]; omega)
    have hgt2 : g ≠ tv := ne_of_card_N_ne (by rw [D.full_N_card hg, D.N_card_of_pair hvy h2]; omega)
    have ht12 : t₁ ≠ tv := by
      rintro rfl
      have : x ∈ N G A t₁ := by rw [h1]; simp
      rw [h2] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      · exact hvx h.symm
      · exact D.hxy h
    have hsub : ({g, t₁, tv} : Finset V) ⊆ actAt G A T' c v := by
      intro s hs
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact D.full_active hg hvN
      · exact h1v
      · exact h2v
    have hc : ({g, t₁, tv} : Finset V).card = 3 := by
      rw [card_insert_of_notMem (by simp [hgt1, hgt2]), card_pair ht12]
    rw [← eq_of_subset_of_card_le hsub (by
      rw [hc, D.card3_of_ne (mem_A_of_mem_N hvN) hvx hvy ⟨g, D.full_active hg hvN⟩])]
  have hax : actAt G A T' c x ⊆ {t₁, tx} := by
    have hne : t₁ ≠ tx := by
      rintro rfl
      have : v ∈ N G A t₁ := by rw [h1]; simp
      rw [h3] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      · exact hvx h
      · exact hvy h
    have hsub : ({t₁, tx} : Finset V) ⊆ actAt G A T' c x := by
      intro s hs
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact h1x
      · exact h3x
    rw [← eq_of_subset_of_card_le hsub (by rw [hx2, card_pair hne])]
  have hay : actAt G A T' c y ⊆ {tv, tx} := by
    have hne : tv ≠ tx := by
      rintro rfl
      have : v ∈ N G A tv := by rw [h2]; simp
      rw [h3] at this
      simp only [mem_insert, mem_singleton] at this
      rcases this with h | h
      · exact hvx h
      · exact hvy h
    have hsub : ({tv, tx} : Finset V) ⊆ actAt G A T' c y := by
      intro s hs
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact h2y
      · exact h3y
    rw [← eq_of_subset_of_card_le hsub (by rw [((D.act_xy (Or.inr rfl)).2 hry).1, card_pair hne])]
  set S := actSet G A T' c \ {v, x, y} with hSdef
  have hmemS : ∀ a, a ∈ S ↔ a ∈ A ∧ (actAt G A T' c a).Nonempty ∧ a ∉ ({v, x, y} : Finset V) :=
    fun a => D.mem_actSet_sdiff
  have hvS : v ∉ S := fun h => ((hmemS v).1 h).2.2 (by simp)
  have hxS : x ∉ S := fun h => ((hmemS x).1 h).2.2 (by simp)
  have hyS : y ∉ S := fun h => ((hmemS y).1 h).2.2 (by simp)
  have hgS : (N G A g).erase v ⊆ S := by
    intro a ha
    rw [mem_erase] at ha
    refine (hmemS a).2 ⟨mem_A_of_mem_N ha.2, ⟨g, D.full_active hg ha.2⟩, ?_⟩
    simp only [mem_insert, mem_singleton, not_or]
    exact ⟨ha.1, fun h => hxg (h ▸ ha.2), fun h => hyg (h ▸ ha.2)⟩
  have hgcard : ((N G A g).erase v).card = 2 := by
    rw [card_erase_of_mem hvN, D.full_N_card hg]
  have hSne : S.Nonempty := by
    obtain ⟨a, ha⟩ := card_pos.1 (by rw [hgcard]; omega : 0 < ((N G A g).erase v).card)
    exact ⟨a, hgS ha⟩
  have hKI := D.KI0 S (fun a ha => ((hmemS a).1 ha).1) hSne (fun a ha => ((hmemS a).1 ha).2.1)
    hxS hyS
  have hb : bdry G A T' c S ≤ 2 := by
    refine (bdry_le T' c S {g} ?_).trans ?_
    · intro t' ht' hne hnot
      rcases D.label ht' with h | h | h
      · rw [h, empty_inter] at hne; exact absurd hne (by simp)
      · have : ¬ actN G A c t' ⊆ S := fun h' => hnot ⟨h, h'⟩
        obtain ⟨b, hb, hbS⟩ := not_subset.1 this
        have hbact := D.mem_actSet_of_actN ht' hb
        have hbX : b = v ∨ b = x ∨ b = y := by
          by_contra hbX
          refine hbS ((hmemS b).2 ⟨(mem_actSet.1 hbact).1, (mem_actSet.1 hbact).2, ?_⟩)
          simpa using hbX
        have hbt : t' ∈ actAt G A T' c b := (mem_actAt_iff ht').2 hb
        rcases hbX with rfl | rfl | rfl
        · have := hav hbt
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl | rfl
          · simp
          · exact absurd hne (actN_inter_empty_of_N_pair h1 hvS hxS)
          · exact absurd hne (actN_inter_empty_of_N_pair h2 hvS hyS)
        · have := hax hbt
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact absurd hne (actN_inter_empty_of_N_pair h1 hvS hxS)
          · exact absurd hne (actN_inter_empty_of_N_pair h3 hxS hyS)
        · have := hay hbt
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact absurd hne (actN_inter_empty_of_N_pair h2 hvS hyS)
          · exact absurd hne (actN_inter_empty_of_N_pair h3 hxS hyS)
      · rw [huniq t' h]; simp
    · rw [sum_singleton]
      have := D.card_actN_inter_le (c := c) hvN hvS
      rw [D.full_N_card hg] at this
      omega
  have hS2 : 2 ≤ S.card := by rw [← hgcard]; exact card_le_card hgS
  omega

/-- **Case 2** of "there is no full isolate": `x` rigid, `y` not. -/
theorem case2 (hrx : IsRigid G A x) (hry : ¬ IsRigid G A y) {g : V}
    (hg : IsFull G A T' c g) : False := by
  have hsrc : ∀ {g'}, IsFull G A T' c g' → ∃ v ∈ N G A g', IsSource G A v :=
    fun hg' => D.full_source hg' (by tauto)
  obtain ⟨v, hvN, hvs⟩ := hsrc hg
  have hR₀ : ∀ w ∈ ({v} : Finset V), IsSource G A w ∧ (actAt G A T' c w).Nonempty := by
    intro w hw
    rw [mem_singleton] at hw
    subst hw
    exact ⟨hvs, ⟨g, D.full_active hg hvN⟩⟩
  have heq := D.stops_eq (R₀ := {v}) (fun w hw => (hR₀ w hw).1)
  rw [card_singleton] at heq
  have hb := D.c2_bound hrx hry hR₀
  set R := reachF G A T' c {v} with hRdef
  have hvR : v ∈ R := subset_reachF (mem_singleton_self v)
  have hR1 : 1 ≤ R.card := card_pos.2 ⟨v, hvR⟩
  have hstR : ∀ p ∈ stopF G A T' c {v}, p.2 ∈ R := fun p hp => mem_reachF.2 (mem_stopF.1 hp).1
  -- the full isolate is unique
  have huniq : ∀ g', IsFull G A T' c g' → g' = g := by
    intro g' hg'
    by_contra hne
    obtain ⟨v', hv'N, hv's⟩ := hsrc hg'
    have hvv' : v ≠ v' := by
      rintro rfl
      exact hne (hvs.sep_isolate_unique (adj_of_mem_N hv'N).symm hg'.2.1
        (adj_of_mem_N hvN).symm hg.2.1)
    have hR₀' : ∀ w ∈ ({v, v'} : Finset V), IsSource G A w ∧ (actAt G A T' c w).Nonempty := by
      intro w hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact ⟨hvs, ⟨g, D.full_active hg hvN⟩⟩
      · exact ⟨hv's, ⟨g', D.full_active hg' hv'N⟩⟩
    have heq' := D.stops_eq (R₀ := {v, v'}) (fun w hw => (hR₀' w hw).1)
    have hb' := D.c2_bound hrx hry hR₀'
    have hsub := card_le_card (subset_reachF (G := G) (A := A) (T' := T') (c := c)
      (R₀ := {v, v'}))
    rw [card_pair hvv'] at heq' hsub
    omega
  -- some stop is not active
  have hkA : ∃ t₀, (t₀, x) ∈ stopF G A T' c {v} ∧ t₀ ∉ actAt G A T' c x ∧ G.Adj x t₀ := by
    by_contra hno
    push_neg at hno
    have hall : ∀ p ∈ stopF G A T' c {v}, p.1 ∈ actAt G A T' c p.2 ∧ p.2 ≠ y ∧
        N G A p.1 = {p.2, y} := by
      intro p hp
      rcases D.c2_label hrx hry hR₀ (mem_stopF.1 hp) with ⟨h1, h2, h3⟩ | h
      · exfalso
        have hp' : (p.1, x) ∈ stopF G A T' c {v} := by rw [← h2]; exact hp
        exact hno p.1 hp' (h2 ▸ h1) h3
      · exact ⟨h.1, h.2.1, h.2.2.1⟩
    have hle : (stopF G A T' c {v}).card ≤ 2 := by
      calc _ ≤ (actAt G A T' c y).card := by
            apply card_le_card_of_injOn Prod.fst
            · intro p hp
              rw [mem_coe] at hp
              rcases D.c2_label hrx hry hR₀ (mem_stopF.1 hp) with h | h
              · exact absurd (hall p hp).1 h.1
              · exact mem_coe.2 h.2.2.2
            · exact D.stop_inj hR₀
        _ = 2 := ((D.act_xy (Or.inr rfl)).2 hry).1
    have hRc : R.card = 1 := by omega
    have hReq : R = {v} := eq_singleton_of_card_one_mem hRc hvR
    obtain ⟨p, q, hpq, hpqe⟩ := card_eq_two.1 (show (stopF G A T' c {v}).card = 2 by omega)
    have hp : p ∈ stopF G A T' c {v} := by rw [hpqe]; simp
    have hq : q ∈ stopF G A T' c {v} := by rw [hpqe]; simp
    have hp2 : p.2 = v := by have := hstR p hp; rw [hReq, mem_singleton] at this; exact this
    have hq2 : q.2 = v := by have := hstR q hq; rw [hReq, mem_singleton] at this; exact this
    obtain ⟨_, hpy, hpN⟩ := hall p hp
    obtain ⟨_, _, hqN⟩ := hall q hq
    rw [hp2] at hpy hpN
    rw [hq2] at hqN
    have : p.1 = q.1 := eq_of_two_common D.hG hpy (by rw [hpN]; simp) (by rw [hqN]; simp)
      (by rw [hpN]; simp) (by rw [hqN]; simp)
    exact hpq (Prod.ext this (hp2.trans hq2.symm))
  obtain ⟨t₀, ht₀s, ht₀a, ht₀adj⟩ := hkA
  have hxR : x ∈ R := hstR _ ht₀s
  have hx2 : (actAt G A T' c x).card = 2 := by
    have hsub : actAt G A T' c x ⊆ (G.neighborFinset x).erase t₀ := fun s hs =>
      mem_erase.2 ⟨fun h => ht₀a (h ▸ hs), actAt_subset_nbrs hs⟩
    have := card_le_card hsub
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 ht₀adj), D.hG.sep_card_nbrs] at this
    have := D.act_x.1
    omega
  have hKAle := D.c2_KA hrx hry hR₀
  have hsplit := card_filter_add_card_filter_not (s := stopF G A T' c {v})
    (fun p => p.1 ∈ actAt G A T' c p.2)
  rcases (show R.card = 1 ∨ R.card = 2 by omega) with hRc | hRc
  · -- |R| = 1
    have hReq : R = {v} := eq_singleton_of_card_one_mem hRc hvR
    have hxv : x = v := by rw [hReq, mem_singleton] at hxR; exact hxR
    obtain ⟨p, hp⟩ : ((stopF G A T' c {v}).filter
        (fun p => p.1 ∈ actAt G A T' c p.2)).Nonempty := card_pos.1 (by omega)
    rw [mem_filter] at hp
    rcases D.c2_label hrx hry hR₀ (mem_stopF.1 hp.1) with h | ⟨h1, _, hN, _⟩
    · exact absurd hp.2 h.1
    · have hp2 : p.2 = x := by
        have := hstR p hp.1; rw [hReq, mem_singleton] at this; rw [this, hxv]
      rw [hp2] at h1 hN
      exact D.c2_R1 hry hg (hxv ▸ hvN) huniq hx2 hN h1
  · -- |R| = 2
    have hEX : 2 ≤ ((stopF G A T' c {v}).filter (fun p => p.1 ∈ actAt G A T' c p.2)).card := by
      omega
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.1 hEX
    rw [mem_filter] at hp hq
    obtain ⟨hp1, hpy, hpN, hpa⟩ := (D.c2_label hrx hry hR₀ (mem_stopF.1 hp.1)).resolve_left
      (fun h => h.1 hp.2)
    obtain ⟨hq1, hqy, hqN, hqa⟩ := (D.c2_label hrx hry hR₀ (mem_stopF.1 hq.1)).resolve_left
      (fun h => h.1 hq.2)
    have h12 : p.1 ≠ q.1 := fun h => hpq ((D.stop_inj hR₀) (mem_coe.2 hp.1) (mem_coe.2 hq.1) h)
    have hr12 : p.2 ≠ q.2 := by
      intro h
      apply h12
      rw [h] at hpN hpy
      exact eq_of_two_common D.hG hpy (by rw [hpN]; simp) (by rw [hqN]; simp)
        (by rw [hpN]; simp) (by rw [hqN]; simp)
    have hRpq : R = {p.2, q.2} := by
      refine (eq_of_subset_of_card_le (s := {p.2, q.2}) ?_ ?_).symm
      · intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hstR p hp.1
        · exact hstR q hq.1
      · rw [hRc, card_pair hr12]
    -- reaching an element of `R` other than `v`
    have hreach : ∀ o ∈ R, o ≠ v → ∃ t', IsOutgoing G A v t' ∧ N G A t' = {v, o} ∧
        t' ∈ actAt G A T' c v ∧ t' ∈ actAt G A T' c o := by
      intro o ho hov
      rcases (mem_reachF.1 ho).sep_cases with h | ⟨v'', t', hv'', hout, hoN, hov'', _, hI1, hI2⟩
      · exact absurd (mem_singleton.1 h) hov
      · have hv''R : v'' ∈ R := mem_reachF.2 hv''
        have hv''v : v'' = v := eq_of_card_two_mem hRc hv''R hvR ho (fun h => hov'' h.symm) (fun h => hov h.symm)
        subst hv''v
        have hvN' : v'' ∈ N G A t' := mem_N_of_adj hout.sep_adj.symm (D.reach hR₀ hv'').1.1
        obtain ⟨b, hbv, hN⟩ := hout.sep_isTerminal.sep_N_eq_pair D.hG hvN'
        have hob : o = b := by
          rw [hN] at hoN
          simp only [mem_insert, mem_singleton] at hoN
          rcases hoN with h | h
          · exact absurd h hov''
          · exact h
        subst hob
        exact ⟨t', hout, hN, hI1, hI2⟩
    by_cases hxv : x = v
    · -- impossible: three outgoing terminals at the source `v`
      subst hxv
      have hexit : ∀ (r : V × V), r ∈ stopF G A T' c {x} → r.1 ∈ actAt G A T' c r.2 →
          r.2 ≠ y → N G A r.1 = {r.2, y} → r.2 = x → ∀ o ∈ R, o ≠ x → False := by
        intro r hr hra _ hrN hrx' o ho hox
        obtain ⟨t', hout', hN', hI', _⟩ := hreach o ho hox
        have hrout : IsOutgoing G A r.2 r.1 := (mem_stopF.1 hr).2.1
        rw [hrx'] at hrout hra hrN
        have ht₀out : IsOutgoing G A x t₀ := (mem_stopF.1 ht₀s).2.1
        obtain ⟨g', hg'adj, hg'iso⟩ := hvs.sep_exists_isolate
        have hoR := (D.reach hR₀ (mem_reachF.1 ho)).1
        have hne1 : t₀ ≠ r.1 := fun h => ht₀a (h ▸ hra)
        have hne2 : t₀ ≠ t' := fun h => ht₀a (h ▸ hI')
        have hne3 : r.1 ≠ t' := by
          intro h
          have : y ∈ N G A r.1 := by rw [hrN]; simp
          rw [h, hN'] at this
          simp only [mem_insert, mem_singleton] at this
          rcases this with h' | h'
          · exact D.hxy h'.symm
          · exact hry (h' ▸ hoR)
        have hiso : ∀ s, IsOutgoing G A x s → s ≠ g' := fun s hs h =>
          hs.sep_isTerminal.sep_not_isIsolate (h ▸ hg'iso)
        have hsub : ({g', t₀, r.1, t'} : Finset V) ⊆ G.neighborFinset x := by
          intro s hs
          simp only [mem_insert, mem_singleton] at hs
          rw [mem_neighborFinset]
          rcases hs with rfl | rfl | rfl | rfl
          · exact hg'adj
          · exact ht₀out.sep_adj
          · exact hrout.sep_adj
          · exact hout'.sep_adj
        have := card_le_card hsub
        rw [D.hG.sep_card_nbrs, card_insert_of_notMem (by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨(hiso _ ht₀out).symm, (hiso _ hrout).symm, (hiso _ hout').symm⟩),
          card_insert_of_notMem (by simp [hne1, hne2]), card_pair hne3] at this
        omega
      have hvpq : p.2 = x ∨ q.2 = x := by
        have := hvR; rw [hRpq] at this; simp only [mem_insert, mem_singleton] at this
        rcases this with h | h
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      rcases hvpq with h | h
      · exact hexit p hp.1 hp.2 hpy hpN h q.2 (hstR q hq.1) (fun h' => hr12 (h.trans h'.symm))
      · exact hexit q hq.1 hq.2 hqy hqN h p.2 (hstR p hp.1) (fun h' => hr12 (h'.trans h.symm))
    · -- `R = {v, x}`
      obtain ⟨t₁, _, h1N, h1v, h1x⟩ := hreach x hxR hxv
      have hvx : v ≠ x := fun h => hxv h.symm
      have hvy : v ≠ y := fun h => hry (h ▸ hvs.sep_isRigid)
      have hpqvx : (p.2 = v ∧ q.2 = x) ∨ (p.2 = x ∧ q.2 = v) := by
        have h1 := hvR; have h2 := hxR
        rw [hRpq] at h1 h2
        simp only [mem_insert, mem_singleton] at h1 h2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact absurd (h1.trans h2.symm) hvx
        · exact Or.inl ⟨h1.symm, h2.symm⟩
        · exact Or.inr ⟨h2.symm, h1.symm⟩
        · exact absurd (h1.trans h2.symm) hvx
      rcases hpqvx with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1] at hpN hp1
        rw [e2] at hqN hq1
        exact D.c2_R2 hry hg hvN huniq hvx hvy hx2 h1N hpN hqN h1v h1x hp1 hpa hq1 hqa
      · rw [e1] at hpN hp1
        rw [e2] at hqN hq1
        exact D.c2_R2 hry hg hvN huniq hvx hvy hx2 h1N hqN hpN h1v h1x hq1 hqa hp1 hpa

end SepData

end SepCore2

end FaithfulUnitDistance.Sep
