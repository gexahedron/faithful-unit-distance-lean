module

public import FaithfulUnitDistance.DenseWalk.Opposite

@[expose] public section

/-!
# Participating anchors outside `A_P` (Section 7.2: Proposition 7.4 and the count (44))

## Lean route

* The count (44) is proved for a family of sets indexed by a finite set (`count_eleven_finset`);
  `count_eleven` is its special case for `Fin n'`. The two inequalities of the paper come from
  `two_mul_card_le_of_noncons`: a set without two consecutive integers and its translate by one
  are disjoint subsets of an interval one longer.
* In Proposition 7.4 the set `N` of non-own participating positions is
  `(partSet i j).filter (¬ IsOwn ·)`; the triples are the sets `occIn (partSet i j) y` of the
  anchors `y = a_l`, `l ∈ N` (`biUnion_occIn_eq`). Lemma 6.8 (`oneAnchor_shape`) gives their
  shape; an antipodal pair or a reverse triple is handled by `oneAnchor_nonzero`, two adjacent
  forward triples by `twoAnchors_nonzero`. The count (44) is applied through
  `triple_family_count`, the bound `r ≤ 10` (`r ≤ 8` without terminals) through
  `card_sdiff_nonOwn_le` (`card_sdiff_nonOwn_le_inner`).
* In type (U5) the triples `O_i ∋ i`, `O_j ∋ j` are different because two elements of one forward
  triple differ by `2` or `4` modulo `6` (`triple_gaps`), while `j - i ≡ 5`; the paper argues with
  the angle of `u_i` and `u_j`.
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-! ### The count -/

/-- A set of naturals in `[p, q]` without two consecutive elements has at most `(q - p + 2)/2`
elements. -/
theorem two_mul_card_le_of_noncons {T : Finset ℕ} {p q : ℕ} (hT : T ⊆ Icc p q)
    (hnc : ∀ l ∈ T, l + 1 ∉ T) : 2 * T.card ≤ q + 2 - p := by
  have hdisj : Disjoint T (T.map ⟨(· + 1), add_left_injective 1⟩) := by
    rw [Finset.disjoint_left]
    intro l hl hl'
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hl'
    obtain ⟨l', hl', rfl⟩ := hl'
    exact hnc l' hl' hl
  have hsub : T ∪ T.map ⟨(· + 1), add_left_injective 1⟩ ⊆ Icc p (q + 1) := by
    intro l hl
    rcases Finset.mem_union.1 hl with hl | hl
    · have := hT hl
      simp only [Finset.mem_Icc] at this ⊢
      omega
    · simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hl
      obtain ⟨l', hl', rfl⟩ := hl
      have := hT hl'
      simp only [Finset.mem_Icc] at this ⊢
      omega
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Nat.card_Icc] at this
  omega

/-- **(44)** for a family indexed by a finite set. -/
theorem count_eleven_finset {κ : Type*} [DecidableEq κ] {I : Finset ℕ}
    (hI : ∃ p p', I = Icc p p') {Y : Finset κ} (hY : Y.Nonempty) (O : κ → Finset ℕ)
    (hOI : ∀ k ∈ Y, O k ⊆ I) (hcard : ∀ k ∈ Y, (O k).card = 3)
    (hdisj : ∀ k ∈ Y, ∀ k' ∈ Y, k ≠ k' → Disjoint (O k) (O k'))
    (hspan : ∀ k ∈ Y, ∃ l₁ ∈ O k, ∃ l₃ ∈ O k, l₁ + 16 ≤ l₃)
    (hnc : ∀ l ∈ Y.biUnion O, l + 1 ∉ Y.biUnion O) :
    15 ≤ Y.card + (I \ Y.biUnion O).card ∧
      3 * Y.card ≤ (I \ Y.biUnion O).card + 1 ∧
      I.card = 3 * Y.card + (I \ Y.biUnion O).card ∧
      11 ≤ (I \ Y.biUnion O).card := by
  obtain ⟨p, p', rfl⟩ := hI
  set U := Y.biUnion O with hUdef
  have hUI : U ⊆ Icc p p' := Finset.biUnion_subset.2 hOI
  have hUcard : U.card = 3 * Y.card := by
    rw [hUdef, Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const,
      smul_eq_mul, mul_comm]
  have hIcard : (Icc p p').card = 3 * Y.card + (Icc p p' \ U).card := by
    rw [← hUcard, add_comm, Finset.card_sdiff_add_card_eq_card hUI]
  obtain ⟨k₀, hk₀⟩ := hY
  obtain ⟨l₁, hl₁, l₃, hl₃, h13⟩ := hspan k₀ hk₀
  have hp1 := Finset.mem_Icc.1 (hOI _ hk₀ hl₁)
  have hp3 := Finset.mem_Icc.1 (hOI _ hk₀ hl₃)
  have h2 := two_mul_card_le_of_noncons hUI hnc
  have hne : ∀ k ∈ Y, (O k).Nonempty := fun k hk =>
    Finset.card_pos.1 (by rw [hcard k hk]; exact Nat.succ_pos 2)
  -- the minima of the sets
  let mn : κ → ℕ := fun k => if hk : (O k).Nonempty then (O k).min' hk else 0
  have hmn_mem : ∀ k ∈ Y, mn k ∈ O k := fun k hk => by
    simp only [mn, hne k hk, ↓reduceDIte]; exact Finset.min'_mem _ _
  have hmn_le : ∀ k ∈ Y, ∀ l ∈ O k, mn k ≤ l := fun k hk l hl => by
    simp only [mn, hne k hk, ↓reduceDIte]; exact Finset.min'_le _ _ hl
  have hmn_inj : Set.InjOn mn Y := by
    intro k hk k' hk' h
    by_contra hkk
    exact Finset.disjoint_left.1 (hdisj k hk k' hk' hkk) (hmn_mem k hk)
      (h ▸ hmn_mem k' hk')
  have hM : Y.image mn ⊆ Icc p (p' - 16) := by
    intro l hl
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
    obtain ⟨m₁, hm₁, m₃, hm₃, h13'⟩ := hspan k hk
    have h1 := Finset.mem_Icc.1 (hOI k hk (hmn_mem k hk))
    have h3 := Finset.mem_Icc.1 (hOI k hk hm₃)
    have hle := hmn_le k hk m₁ hm₁
    simp only [Finset.mem_Icc]
    omega
  have hMU : Y.image mn ⊆ U := by
    intro l hl
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hl
    exact Finset.mem_biUnion.2 ⟨k, hk, hmn_mem k hk⟩
  have h1 := two_mul_card_le_of_noncons hM (fun l hl hl' => hnc l (hMU hl) (hMU hl'))
  rw [Finset.card_image_of_injOn hmn_inj] at h1
  rw [Nat.card_Icc] at hIcard
  rw [hUcard] at h2
  refine ⟨by omega, by omega, by rw [Nat.card_Icc]; omega, by omega⟩

/-- **(44)** The counting argument: let `I` be an interval of integers containing a union `N'` of
`n' ≥ 1` disjoint sets of three integers, each of span at least `16`, and suppose that `N'`
contains no two consecutive integers. With `r = |I ∖ N'|` one gets `15 - r ≤ n' ≤ (r + 1)/3`,
hence `r ≥ 11` (the case `r = 11` forces `n' = 4` and `|I| = 23`, as used for type (U5)). -/
theorem count_eleven {I : Finset ℕ} (hI : ∃ p p', I = Icc p p') {n' : ℕ} (hn' : 1 ≤ n')
    (O : Fin n' → Finset ℕ) (hOI : ∀ k, O k ⊆ I) (hcard : ∀ k, (O k).card = 3)
    (hdisj : ∀ k k', k ≠ k' → Disjoint (O k) (O k'))
    (hspan : ∀ k, ∃ l₁ ∈ O k, ∃ l₃ ∈ O k, l₁ + 16 ≤ l₃)
    (hnc : ∀ l ∈ Finset.univ.biUnion O, l + 1 ∉ Finset.univ.biUnion O) :
    15 ≤ n' + (I \ Finset.univ.biUnion O).card ∧
      3 * n' ≤ (I \ Finset.univ.biUnion O).card + 1 ∧
      I.card = 3 * n' + (I \ Finset.univ.biUnion O).card ∧
      11 ≤ (I \ Finset.univ.biUnion O).card := by
  have h := count_eleven_finset hI (Y := (Finset.univ : Finset (Fin n')))
    ⟨⟨0, hn'⟩, Finset.mem_univ _⟩ O (fun k _ => hOI k) (fun k _ => hcard k)
    (fun k _ k' _ hk => hdisj k k' hk) (fun k _ => hspan k) hnc
  rwa [Finset.card_univ, Fintype.card_fin] at h

/-! ### Own positions and occupied positions -/

theorem AP_subset_Ao : S.AP ⊆ S.Ao := by
  intro v hv
  have h0 : N G S.A (S.s 0) ⊆ S.Ao := S.N_subset 0 (Nat.zero_le _)
  have hm : N G S.A (S.s S.m) ⊆ S.Ao := S.N_subset S.m le_rfl
  rw [S.N_zero] at h0
  rw [S.N_last] at hm
  simp only [AP, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · exact h0 (by simp)
  · exact h0 (by simp)
  · exact hm (by simp)
  · exact hm (by simp)

theorem a_mem_AP : S.a ∈ S.AP := by simp [AP]
theorem a'_mem_AP : S.a' ∈ S.AP := by simp [AP]
theorem b_mem_AP : S.b ∈ S.AP := by simp [AP]
theorem b'_mem_AP : S.b' ∈ S.AP := by simp [AP]

theorem s7_m_ne_zero : S.m ≠ 0 := by have := S.one_le_m; omega

theorem s7_anc_zero : S.anc 0 = S.a := by simp [anc]

theorem s7_anc_last : S.anc S.m = S.b := by simp [anc, S.s7_m_ne_zero]

theorem anc_inner {l : ℕ} (h0 : 0 < l) (hm : l < S.m) : S.anc l = S.ancIn l := by
  simp [anc, Nat.pos_iff_ne_zero.1 h0, Nat.ne_of_lt hm]

theorem isOwn_zero : S.IsOwn 0 := by
  rw [IsOwn, S.s7_anc_zero]; exact S.a_mem_AP

theorem isOwn_last : S.IsOwn S.m := by
  rw [IsOwn, S.s7_anc_last]; exact S.b_mem_AP

theorem occupies_anc {l : ℕ} (hl : l ≤ S.m) : S.Occupies (S.anc l) l := ⟨hl, S.anc_mem_N hl⟩

/-- An anchor outside `A_P` occupies only inner positions, and those as their anchor. -/
theorem occupies_inner_of_not_AP {y : V} (hy : y ∉ S.AP) {l : ℕ} (h : S.Occupies y l) :
    0 < l ∧ l < S.m ∧ S.anc l = y := by
  have hlm := h.1
  rcases Nat.eq_zero_or_pos l with rfl | h0
  · rcases S.occupies_zero_iff.1 h with rfl | rfl
    · exact absurd S.a_mem_AP hy
    · exact absurd S.a'_mem_AP hy
  rcases Nat.lt_or_ge l S.m with hm | hm
  · exact ⟨h0, hm, ((S.occupies_iff_anc h0 hm).1 h).symm⟩
  · have : l = S.m := le_antisymm hlm hm
    subst this
    rcases S.occupies_last_iff.1 h with rfl | rfl
    · exact absurd S.b_mem_AP hy
    · exact absurd S.b'_mem_AP hy

theorem not_isOwn_of_occupies {y : V} (hy : y ∉ S.AP) {l : ℕ} (h : S.Occupies y l) :
    ¬ S.IsOwn l := by
  obtain ⟨-, -, he⟩ := S.occupies_inner_of_not_AP hy h
  rw [IsOwn, he]; exact hy

theorem not_occupies_of_isOwn {y : V} (hy : y ∉ S.AP) {l : ℕ} (hl : S.IsOwn l) :
    ¬ S.Occupies y l := fun h => S.not_isOwn_of_occupies hy h hl

theorem eq_of_occupies {y y' : V} (hy : y ∉ S.AP) {l : ℕ} (h : S.Occupies y l)
    (h' : S.Occupies y' l) : y = y' := by
  obtain ⟨h0, hm, he⟩ := S.occupies_inner_of_not_AP hy h
  rw [← he]; exact ((S.occupies_iff_anc h0 hm).1 h').symm

theorem mem_occIn {O : Finset ℕ} {y : V} {l : ℕ} : l ∈ S.occIn O y ↔ l ∈ O ∧ S.Occupies y l := by
  unfold occIn; exact Finset.mem_filter

theorem mem_partSet {i j l : ℕ} : l ∈ S.partSet i j ↔ (i ≤ l ∧ l ≤ j) ∧ S.c i j l ≠ 0 := by
  unfold partSet; simp [Finset.mem_filter, Finset.mem_Icc]

theorem s7_mem_oppPartSet {i j l : ℕ} :
    l ∈ S.oppPartSet i j ↔ (i < l ∧ l < j) ∧ S.weight 0 1 i j l ≠ 0 := by
  unfold oppPartSet; simp [Finset.mem_filter, Finset.mem_Ioo]

theorem FormsTriple.card_eq {O : Finset ℕ} {e : ℝ} (h : S.FormsTriple O e) : O.card = 3 := by
  obtain ⟨l₁, l₂, l₃, h12, h23, rfl, -, -⟩ := h
  rw [Finset.card_insert_of_notMem (by simp; omega), Finset.card_pair (by omega)]

theorem s7_pairSign_cases (i j : ℕ) : S.pairSign i j = 1 ∨ S.pairSign i j = -1 := S.σ_cases _

/-- The non-own participating positions are the union of the occupied sets of their anchors. -/
theorem biUnion_occIn_eq (P : Finset ℕ) (hPm : ∀ l ∈ P, l ≤ S.m) :
    ((P.filter (fun l => ¬ S.IsOwn l)).image S.anc).biUnion (S.occIn P) =
      P.filter (fun l => ¬ S.IsOwn l) := by
  ext l
  simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨y, ⟨l₀, ⟨hl₀, hown₀⟩, rfl⟩, hl⟩
    obtain ⟨hlP, hocc⟩ := S.mem_occIn.1 hl
    exact ⟨hlP, S.not_isOwn_of_occupies hown₀ hocc⟩
  · rintro ⟨hlP, hown⟩
    exact ⟨S.anc l, ⟨l, ⟨hlP, hown⟩, rfl⟩, S.mem_occIn.2 ⟨hlP, S.occupies_anc (hPm l hlP)⟩⟩

/-- The count (44) applied to forward triples of anchors outside `A_P`. -/
theorem triple_family_count {P I : Finset ℕ} {σ₀ : ℝ} (hσ₀ : σ₀ = 1 ∨ σ₀ = -1)
    (hI : ∃ p p', I = Icc p p') (hIm : ∀ l ∈ I, l ≤ S.m)
    {Y : Finset V} (hY : Y.Nonempty) (hYAP : ∀ y ∈ Y, y ∉ S.AP)
    (hsub : ∀ y ∈ Y, S.occIn P y ⊆ I) (htri : ∀ y ∈ Y, S.FormsTriple (S.occIn P y) σ₀)
    (hunif : ∀ l ∈ I, ∀ l' ∈ I, ∀ k, l ≤ k → k < l' → S.σ k = σ₀)
    (hnc : ∀ l ∈ Y.biUnion (S.occIn P), l + 1 ∉ Y.biUnion (S.occIn P)) :
    15 ≤ Y.card + (I \ Y.biUnion (S.occIn P)).card ∧
      3 * Y.card ≤ (I \ Y.biUnion (S.occIn P)).card + 1 ∧
      I.card = 3 * Y.card + (I \ Y.biUnion (S.occIn P)).card ∧
      11 ≤ (I \ Y.biUnion (S.occIn P)).card := by
  refine count_eleven_finset hI hY (S.occIn P) hsub (fun y hy => (htri y hy).card_eq)
    ?_ ?_ hnc
  · intro y hy y' hy' hne
    rw [Finset.disjoint_left]
    intro l hl hl'
    exact hne (S.eq_of_occupies (hYAP y hy) (S.mem_occIn.1 hl).2 (S.mem_occIn.1 hl').2)
  · intro y hy
    obtain ⟨l₁, l₂, l₃, h12, h23, hO, hT⟩ := htri y hy
    have hT' := htri y hy
    have m₁ : l₁ ∈ S.occIn P y := by rw [hO]; simp
    have m₂ : l₂ ∈ S.occIn P y := by rw [hO]; simp
    have m₃ : l₃ ∈ S.occIn P y := by rw [hO]; simp
    have i₁ := hsub y hy m₁
    have i₃ := hsub y hy m₃
    have hσl : S.σ l₁ = σ₀ := hunif l₁ i₁ l₃ i₃ l₁ le_rfl (by omega)
    have hg := (S.triple_gaps hσ₀ h12 h23 hO hT' (hIm l₃ i₃)
      (fun k hk hk' => by rw [hσl]; exact hunif l₁ i₁ l₃ i₃ k hk hk')).2.2 y
      (S.mem_occIn.1 m₁).2 (S.mem_occIn.1 m₂).2 (S.mem_occIn.1 m₃).2 hσl.symm
    exact ⟨l₁, m₁, l₃, m₃, by omega⟩

/-- At most ten participating positions of an interval are own. -/
theorem card_sdiff_nonOwn_le {P I : Finset ℕ} (hIP : ∀ l ∈ I, l ∈ P) (hIm : ∀ l ∈ I, l ≤ S.m) :
    (I \ P.filter (fun l => ¬ S.IsOwn l)).card ≤ 10 := by
  have hsub : I \ P.filter (fun l => ¬ S.IsOwn l) ⊆ (Ioo 0 S.m).filter S.IsOwn ∪ {0, S.m} := by
    intro l hl
    obtain ⟨hlI, hlN⟩ := Finset.mem_sdiff.1 hl
    have hown : S.IsOwn l := by
      by_contra hno; exact hlN (Finset.mem_filter.2 ⟨hIP l hlI, hno⟩)
    have hlm := hIm l hlI
    rcases Nat.eq_zero_or_pos l with rfl | h0
    · simp
    rcases Nat.lt_or_ge l S.m with hm | hm
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨h0, hm⟩, hown⟩)
    · have : l = S.m := le_antisymm hlm hm
      simp [this]
  calc _ ≤ _ := Finset.card_le_card hsub
    _ ≤ ((Ioo 0 S.m).filter S.IsOwn).card + ({0, S.m} : Finset ℕ).card := Finset.card_union_le _ _
    _ ≤ 8 + 2 := Nat.add_le_add S.card_own_inner_le (Finset.card_le_two)

/-- At most eight participating positions of an interval without terminals are own. -/
theorem card_sdiff_nonOwn_le_inner {P I : Finset ℕ} (hIP : ∀ l ∈ I, l ∈ P)
    (hI : ∀ l ∈ I, 0 < l ∧ l < S.m) :
    (I \ P.filter (fun l => ¬ S.IsOwn l)).card ≤ 8 := by
  have hsub : I \ P.filter (fun l => ¬ S.IsOwn l) ⊆ (Ioo 0 S.m).filter S.IsOwn := by
    intro l hl
    obtain ⟨hlI, hlN⟩ := Finset.mem_sdiff.1 hl
    have hown : S.IsOwn l := by
      by_contra hno; exact hlN (Finset.mem_filter.2 ⟨hIP l hlI, hno⟩)
    exact Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 (hI l hlI), hown⟩
  exact (Finset.card_le_card hsub).trans S.card_own_inner_le


/-! ### Proposition 7.4 -/

/-- **Proposition 7.4**, for unit and coincident pairs. Let `i < j` be a degenerate pair, with
`i, j` own if it is coincident. If some participating position is not own, then for generic
parameters there is a flex `q` with `Φ_ij(q) ≠ 0` and `U_y = 0` for all `y ∈ A_P`. -/
theorem foreign {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β)
    (hown : S.IsCoincident i j → S.IsOwn i ∧ S.IsOwn j)
    (hN : ∃ l ∈ S.partSet i j, ¬ S.IsOwn l) :
    Generic (fun x => ∃ q ∈ flexSpace G (S.p0 x), S.Phi i j α β x q ≠ 0 ∧
      ∀ y ∈ S.AP, q y = 0) := by
  classical
  have hPm : ∀ l ∈ S.partSet i j, l ≤ S.m := fun l hl =>
    ((S.mem_partSet.1 hl).1.2).trans h.le_m
  have hcoc : ∀ y, y ∉ S.AP → S.IsCoincident i j → ¬ S.Occupies y i ∧ ¬ S.Occupies y j :=
    fun y hy hc =>
      ⟨S.not_occupies_of_isOwn hy (hown hc).1, S.not_occupies_of_isOwn hy (hown hc).2⟩
  -- an antipodal pair or a reverse triple: Lemma 6.8
  by_cases hAR : ∃ y, y ∉ S.AP ∧ (S.FormsAntipodal (S.occIn (S.partSet i j) y) ∨
      S.FormsTriple (S.occIn (S.partSet i j) y) (-S.pairSign i j))
  · obtain ⟨y, hy, hyAR⟩ := hAR
    refine (S.oneAnchor_nonzero h hy (hcoc y hy) hyAR).mono ?_
    rintro x ⟨q, hq, hΦ⟩
    exact ⟨q, hq.1, hΦ, fun z hz => hq.2.2 z (S.AP_subset_Ao hz) (fun hzy => hy (hzy ▸ hz))⟩
  simp only [not_exists, not_and, not_or] at hAR
  have hfwd : ∀ y, y ∉ S.AP → (S.occIn (S.partSet i j) y).Nonempty →
      S.FormsTriple (S.occIn (S.partSet i j) y) (S.pairSign i j) := by
    intro y hy hne
    rcases (S.oneAnchor_shape h hy hne (hcoc y hy)).2 with h1 | h1 | h1
    · exact absurd h1 (hAR y hy).1
    · exact h1
    · exact absurd h1 (hAR y hy).2
  set P := S.partSet i j with hP
  set Nn := P.filter (fun l => ¬ S.IsOwn l) with hNn
  have hNnP : ∀ l ∈ Nn, l ∈ P := fun l hl => (Finset.mem_filter.1 hl).1
  have hNnown : ∀ l ∈ Nn, ¬ S.IsOwn l := fun l hl => (Finset.mem_filter.1 hl).2
  have hocc_Nn : ∀ y, y ∉ S.AP → S.occIn P y ⊆ Nn := fun y hy l hl =>
    Finset.mem_filter.2 ⟨(S.mem_occIn.1 hl).1, S.not_isOwn_of_occupies hy (S.mem_occIn.1 hl).2⟩
  have hl_occ : ∀ l ∈ Nn, l ∈ S.occIn P (S.anc l) := fun l hl =>
    S.mem_occIn.2 ⟨hNnP l hl, S.occupies_anc (hPm l (hNnP l hl))⟩
  -- two anchors at consecutive positions: Lemma 6.10
  have two : ∀ l, l ∈ Nn → l + 1 ∈ Nn →
      ¬ (i ∈ S.occIn P (S.anc l) ∪ S.occIn P (S.anc (l + 1)) ∧
        j ∈ S.occIn P (S.anc l) ∪ S.occIn P (S.anc (l + 1))) →
      Generic (fun x => ∃ q ∈ flexSpace G (S.p0 x), S.Phi i j α β x q ≠ 0 ∧
        ∀ y ∈ S.AP, q y = 0) := by
    intro l hl hl1 hij'
    have hy : S.anc l ∉ S.AP := hNnown l hl
    have hy' : S.anc (l + 1) ∉ S.AP := hNnown (l + 1) hl1
    have hne : S.anc l ≠ S.anc (l + 1) := by
      intro he
      have h1 := S.occupies_anc (hPm l (hNnP l hl))
      have h2 := S.occupies_anc (hPm (l + 1) (hNnP (l + 1) hl1))
      rw [← he] at h2
      have := S.gap_three h1 h2 (Nat.lt_succ_self l)
      omega
    have hc : S.IsCoincident i j →
        i ∉ S.occIn P (S.anc l) ∪ S.occIn P (S.anc (l + 1)) ∧
          j ∉ S.occIn P (S.anc l) ∪ S.occIn P (S.anc (l + 1)) := by
      intro hci
      obtain ⟨hi, hj⟩ := hown hci
      constructor
      · intro hm
        rcases Finset.mem_union.1 hm with hm | hm
        · exact hNnown i (hocc_Nn _ hy hm) hi
        · exact hNnown i (hocc_Nn _ hy' hm) hi
      · intro hm
        rcases Finset.mem_union.1 hm with hm | hm
        · exact hNnown j (hocc_Nn _ hy hm) hj
        · exact hNnown j (hocc_Nn _ hy' hm) hj
    refine (S.twoAnchors_nonzero h hne hy hy' (hfwd _ hy ⟨l, hl_occ l hl⟩)
      (hfwd _ hy' ⟨l + 1, hl_occ (l + 1) hl1⟩) hc (fun _ => hij')
      (Or.inr ⟨l, hl_occ l hl, l + 1, hl_occ (l + 1) hl1, Or.inr rfl⟩)).mono ?_
    rintro x ⟨q, hq, hΦ, hrest⟩
    exact ⟨q, hq, hΦ, fun z hz => hrest z (S.AP_subset_Ao hz) (fun hzy => hy (hzy ▸ hz))
      (fun hzy => hy' (hzy ▸ hz))⟩
  -- the type of the pair and the interval `I`
  obtain ⟨T, hT⟩ := (S.pairList_iff h.two_le h.le_m).1 h.kind.symm
  obtain ⟨hIP, hIunif, hIout⟩ := S.intervalI_spec h.two_le h.le_m hT
  have hIcc : ∃ p p', intervalI T i j = Icc p p' := by cases T <;> exact ⟨_, _, rfl⟩
  have hIm : ∀ l ∈ intervalI T i j, l ≤ S.m := fun l hl => hPm l (hIP l hl)
  have hsub : ∀ y, y ∉ S.AP → S.occIn P y ⊆ intervalI T i j := by
    intro y hy l hl
    by_contra hlI
    have h0 := hIout l (S.mem_occIn.1 hl).1 hlI
    subst h0
    exact S.not_isOwn_of_occupies hy (S.mem_occIn.1 hl).2 S.isOwn_zero
  obtain ⟨l₀, hl₀P, hl₀⟩ := hN
  have hl₀N : l₀ ∈ Nn := Finset.mem_filter.2 ⟨hl₀P, hl₀⟩
  set Y := Nn.image S.anc with hY
  have hYAP : ∀ y ∈ Y, y ∉ S.AP := by
    intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    exact hNnown l hl
  have hYne : Y.Nonempty := ⟨_, Finset.mem_image_of_mem _ hl₀N⟩
  have hYN : Y.biUnion (S.occIn P) = Nn := S.biUnion_occIn_eq P hPm
  have hYtri : ∀ y ∈ Y, S.FormsTriple (S.occIn P y) (S.pairSign i j) := by
    intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    exact hfwd _ (hNnown l hl) ⟨l, hl_occ l hl⟩
  have hσ := S.s7_pairSign_cases i j
  -- (44) with `N' = N`: two consecutive elements
  have hcons : ∃ l ∈ Nn, l + 1 ∈ Nn := by
    by_contra hnc
    simp only [not_exists, not_and] at hnc
    have hcount := S.triple_family_count hσ hIcc hIm hYne hYAP
      (fun y hy => hsub y (hYAP y hy)) hYtri hIunif (by rw [hYN]; exact hnc)
    have hr : (intervalI T i j \ Nn).card ≤ 10 := S.card_sdiff_nonOwn_le hIP hIm
    rw [hYN] at hcount
    omega
  by_cases hiN : i ∈ Nn ∧ j ∈ Nn
  swap
  · obtain ⟨l, hl, hl1⟩ := hcons
    refine two l hl hl1 (fun ⟨hi, hj⟩ => hiN ⟨?_, ?_⟩)
    · rcases Finset.mem_union.1 hi with hm | hm
      · exact hocc_Nn _ (hNnown l hl) hm
      · exact hocc_Nn _ (hNnown _ hl1) hm
    · rcases Finset.mem_union.1 hj with hm | hm
      · exact hocc_Nn _ (hNnown l hl) hm
      · exact hocc_Nn _ (hNnown _ hl1) hm
  obtain ⟨hiN, hjN⟩ := hiN
  -- then the pair has type (U5)
  have hU5 : T = .U5 := by
    cases T with
    | U0 => exact absurd (hown (S.pairList_U0 h.two_le h.le_m hT).1).1 (hNnown i hiN)
    | U1 =>
      exact absurd (S.pairList_U1 h.two_le h.le_m hT).2.2.2.1
        (S.mem_partSet.1 (hNnP i hiN)).2
    | U5 => rfl
    | T1 =>
      have := (S.pairList_T1 h.two_le h.le_m hT).1
      exact absurd (this ▸ S.isOwn_zero) (hNnown i hiN)
    | T2 =>
      have := (S.pairList_T2 h.two_le h.le_m hT).1
      exact absurd (this ▸ S.isOwn_zero) (hNnown i hiN)
    | T3 =>
      have := (S.pairList_T3 h.two_le h.le_m hT).1
      exact absurd (this ▸ S.isOwn_zero) (hNnown i hiN)
  subst hU5
  by_cases hex : ∃ l ∈ Nn, l + 1 ∈ Nn ∧
      ¬ (i ∈ S.occIn P (S.anc l) ∪ S.occIn P (S.anc (l + 1)) ∧
        j ∈ S.occIn P (S.anc l) ∪ S.occIn P (S.anc (l + 1)))
  · obtain ⟨l, hl, hl1, hij'⟩ := hex
    exact two l hl hl1 hij'
  have hex' : ∀ l ∈ Nn, l + 1 ∈ Nn →
      (i ∈ S.occIn P (S.anc l) ∪ S.occIn P (S.anc (l + 1)) ∧
        j ∈ S.occIn P (S.anc l) ∪ S.occIn P (S.anc (l + 1))) := by
    intro l hl hl1
    by_contra hc
    exact hex ⟨l, hl, hl1, hc⟩
  exfalso
  have hi_in := S.occupies_inner_of_not_AP (hNnown i hiN) (S.occupies_anc (hPm i (hNnP i hiN)))
  have hj_in := S.occupies_inner_of_not_AP (hNnown j hjN) (S.occupies_anc (hPm j (hNnP j hjN)))
  have h65 : (j - i) % 6 = 5 := hT.2
  -- the triples of `i` and `j` are different
  have hij_ne : S.anc i ≠ S.anc j := by
    intro he
    have hy := hNnown i hiN
    have hT'' := hYtri (S.anc i) (Finset.mem_image_of_mem _ hiN)
    obtain ⟨l₁, l₂, l₃, h12, h23, hO, -⟩ := hYtri (S.anc i) (Finset.mem_image_of_mem _ hiN)
    have hiO : i ∈ S.occIn P (S.anc i) := hl_occ i hiN
    have hjO : j ∈ S.occIn P (S.anc i) := he ▸ hl_occ j hjN
    have hsubI := hsub _ hy
    have m₁ : l₁ ∈ S.occIn P (S.anc i) := by rw [hO]; simp
    have m₃ : l₃ ∈ S.occIn P (S.anc i) := by rw [hO]; simp
    have b₁ := Finset.mem_Icc.1 (hsubI m₁)
    have b₃ := Finset.mem_Icc.1 (hsubI m₃)
    have hσl : S.σ l₁ = S.pairSign i j :=
      hIunif l₁ (hsubI m₁) l₃ (hsubI m₃) l₁ le_rfl (by omega)
    have hg := (S.triple_gaps hσ h12 h23 hO hT'' (hIm l₃ (hsubI m₃))
      (fun k hk hk' => by rw [hσl]; exact hIunif l₁ (hsubI m₁) l₃ (hsubI m₃) k hk hk')).1
      hσl.symm
    rw [hO] at hiO hjO
    simp only [Finset.mem_insert, Finset.mem_singleton] at hiO hjO
    rcases hiO with rfl | rfl | rfl <;> rcases hjO with rfl | rfl | rfl <;> omega
  -- `N' = N ∖ O_i` has no two consecutive elements
  set Y' := Y.erase (S.anc i) with hY'
  have hY'N : Y'.biUnion (S.occIn P) = Nn \ S.occIn P (S.anc i) := by
    ext l
    simp only [hY', Finset.mem_biUnion, Finset.mem_erase, Finset.mem_sdiff]
    constructor
    · rintro ⟨y, ⟨hyi, hyY⟩, hl⟩
      refine ⟨by rw [← hYN]; exact Finset.mem_biUnion.2 ⟨y, hyY, hl⟩, fun hl' => hyi ?_⟩
      exact S.eq_of_occupies (hYAP y hyY) (S.mem_occIn.1 hl).2 (S.mem_occIn.1 hl').2
    · rintro ⟨hl, hl'⟩
      exact ⟨S.anc l, ⟨fun he => hl' (he ▸ hl_occ l hl), Finset.mem_image_of_mem _ hl⟩,
        hl_occ l hl⟩
  have hnc' : ∀ l ∈ Nn \ S.occIn P (S.anc i), l + 1 ∉ Nn \ S.occIn P (S.anc i) := by
    intro l hl hl1
    obtain ⟨hl, hlO⟩ := Finset.mem_sdiff.1 hl
    obtain ⟨hl1, hl1O⟩ := Finset.mem_sdiff.1 hl1
    obtain ⟨hiU, -⟩ := hex' l hl hl1
    rcases Finset.mem_union.1 hiU with hm | hm
    · have : S.anc l = S.anc i := S.eq_of_occupies (hNnown l hl) (S.mem_occIn.1 hm).2
        (S.occupies_anc (hPm i (hNnP i hiN)))
      exact hlO (this ▸ hl_occ l hl)
    · have : S.anc (l + 1) = S.anc i := S.eq_of_occupies (hNnown _ hl1) (S.mem_occIn.1 hm).2
        (S.occupies_anc (hPm i (hNnP i hiN)))
      exact hl1O (this ▸ hl_occ (l + 1) hl1)
  have hY'ne : Y'.Nonempty :=
    ⟨S.anc j, Finset.mem_erase.2 ⟨fun he => hij_ne he.symm, Finset.mem_image_of_mem _ hjN⟩⟩
  have hY'Y : ∀ y ∈ Y', y ∈ Y := fun y hy => Finset.mem_of_mem_erase hy
  have hcount := S.triple_family_count hσ hIcc hIm hY'ne (fun y hy => hYAP y (hY'Y y hy))
    (fun y hy => hsub y (hYAP y (hY'Y y hy))) (fun y hy => hYtri y (hY'Y y hy)) hIunif
    (by rw [hY'N]; exact hnc')
  rw [hY'N] at hcount
  -- `r ≤ 8 + 3`
  have hIi : ∀ l ∈ intervalI .U5 i j, 0 < l ∧ l < S.m := by
    intro l hl
    simp only [intervalI, Finset.mem_Icc] at hl
    omega
  have hr8 : (intervalI .U5 i j \ Nn).card ≤ 8 := S.card_sdiff_nonOwn_le_inner hIP hIi
  have hOi3 : (S.occIn P (S.anc i)).card = 3 :=
    (hYtri _ (Finset.mem_image_of_mem _ hiN)).card_eq
  have hr11 : (intervalI .U5 i j \ (Nn \ S.occIn P (S.anc i))).card ≤ 11 := by
    have hs : intervalI .U5 i j \ (Nn \ S.occIn P (S.anc i)) ⊆
        (intervalI .U5 i j \ Nn) ∪ S.occIn P (S.anc i) := by
      intro l hl
      obtain ⟨hlI, hlN⟩ := Finset.mem_sdiff.1 hl
      by_cases hlO : l ∈ S.occIn P (S.anc i)
      · exact Finset.mem_union_right _ hlO
      · exact Finset.mem_union_left _
          (Finset.mem_sdiff.2 ⟨hlI, fun h' => hlN (Finset.mem_sdiff.2 ⟨h', hlO⟩)⟩)
    calc _ ≤ _ := Finset.card_le_card hs
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ 8 + 3 := by rw [hOi3]; exact Nat.add_le_add_right hr8 3
  have hIcard : (intervalI .U5 i j).card = j + 1 - i := by
    simp only [intervalI, Nat.card_Icc]
  rw [hIcard] at hcount
  omega

/-- **Proposition 7.4**, for degenerate opposite pairs. -/
theorem foreign_opp {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β)
    (hN : ∃ l ∈ S.oppPartSet i j, ¬ S.IsOwn l) :
    Generic (fun x => ∃ q ∈ flexSpace G (S.p0 x), S.PhiOpp i j x q ≠ 0 ∧
      ∀ y ∈ S.AP, q y = 0) := by
  classical
  have hPm : ∀ l ∈ S.oppPartSet i j, l ≤ S.m := fun l hl =>
    ((S.s7_mem_oppPartSet.1 hl).1.2).le.trans h.le_m
  -- an antipodal pair or a reverse triple
  by_cases hAR : ∃ y, y ∉ S.AP ∧ (S.FormsAntipodal (S.occIn (S.oppPartSet i j) y) ∨
      S.FormsTriple (S.occIn (S.oppPartSet i j) y) (-S.pairSign i j))
  · obtain ⟨y, hy, hyAR⟩ := hAR
    refine (S.opp_oneAnchor_nonzero h hy hyAR).mono ?_
    rintro x ⟨q, hq, hΦ⟩
    exact ⟨q, hq.1, hΦ, fun z hz => hq.2.2 z (S.AP_subset_Ao hz) (fun hzy => hy (hzy ▸ hz))⟩
  simp only [not_exists, not_and, not_or] at hAR
  have hfwd : ∀ y, y ∉ S.AP → (S.occIn (S.oppPartSet i j) y).Nonempty →
      S.FormsTriple (S.occIn (S.oppPartSet i j) y) (S.pairSign i j) := by
    intro y hy hne
    rcases (S.opp_oneAnchor_shape h hy hne).2 with h1 | h1 | h1
    · exact absurd h1 (hAR y hy).1
    · exact h1
    · exact absurd h1 (hAR y hy).2
  set P := S.oppPartSet i j with hP
  set Nn := P.filter (fun l => ¬ S.IsOwn l) with hNn
  have hNnP : ∀ l ∈ Nn, l ∈ P := fun l hl => (Finset.mem_filter.1 hl).1
  have hNnown : ∀ l ∈ Nn, ¬ S.IsOwn l := fun l hl => (Finset.mem_filter.1 hl).2
  have hl_occ : ∀ l ∈ Nn, l ∈ S.occIn P (S.anc l) := fun l hl =>
    S.mem_occIn.2 ⟨hNnP l hl, S.occupies_anc (hPm l (hNnP l hl))⟩
  obtain ⟨hIP, hIunif, hIall⟩ := S.oppIntervalI_spec h.oppPair
  have hIcc : ∃ p p', S.oppIntervalI i j = Icc p p' := by
    unfold oppIntervalI; split_ifs <;> exact ⟨_, _, rfl⟩
  have hIm : ∀ l ∈ S.oppIntervalI i j, l ≤ S.m := fun l hl => hPm l (hIP l hl)
  obtain ⟨l₀, hl₀P, hl₀⟩ := hN
  have hl₀N : l₀ ∈ Nn := Finset.mem_filter.2 ⟨hl₀P, hl₀⟩
  set Y := Nn.image S.anc with hY
  have hYAP : ∀ y ∈ Y, y ∉ S.AP := by
    intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    exact hNnown l hl
  have hYne : Y.Nonempty := ⟨_, Finset.mem_image_of_mem _ hl₀N⟩
  have hYN : Y.biUnion (S.occIn P) = Nn := S.biUnion_occIn_eq P hPm
  have hYtri : ∀ y ∈ Y, S.FormsTriple (S.occIn P y) (S.pairSign i j) := by
    intro y hy
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    exact hfwd _ (hNnown l hl) ⟨l, hl_occ l hl⟩
  have hσ := S.s7_pairSign_cases i j
  have hcons : ∃ l ∈ Nn, l + 1 ∈ Nn := by
    by_contra hnc
    simp only [not_exists, not_and] at hnc
    have hcount := S.triple_family_count hσ hIcc hIm hYne hYAP
      (fun y _ l hl => hIall l (S.mem_occIn.1 hl).1) hYtri hIunif (by rw [hYN]; exact hnc)
    have hr : (S.oppIntervalI i j \ Nn).card ≤ 10 := S.card_sdiff_nonOwn_le hIP hIm
    rw [hYN] at hcount
    omega
  obtain ⟨l, hl, hl1⟩ := hcons
  have hy : S.anc l ∉ S.AP := hNnown l hl
  have hy' : S.anc (l + 1) ∉ S.AP := hNnown (l + 1) hl1
  have hne : S.anc l ≠ S.anc (l + 1) := by
    intro he
    have h1 := S.occupies_anc (hPm l (hNnP l hl))
    have h2 := S.occupies_anc (hPm (l + 1) (hNnP (l + 1) hl1))
    rw [← he] at h2
    have := S.gap_three h1 h2 (Nat.lt_succ_self l)
    omega
  refine (S.opp_twoAnchors_nonzero h hne hy hy' (hfwd _ hy ⟨l, hl_occ l hl⟩)
    (hfwd _ hy' ⟨l + 1, hl_occ (l + 1) hl1⟩)
    (Or.inr ⟨l, hl_occ l hl, l + 1, hl_occ (l + 1) hl1, Or.inr rfl⟩)).mono ?_
  rintro x ⟨q, hq, hΦ, hrest⟩
  exact ⟨q, hq, hΦ, fun z hz => hrest z (S.AP_subset_Ao hz) (fun hzy => hy (hzy ▸ hz))
    (fun hzy => hy' (hzy ▸ hz))⟩

end DenseSetting

end FaithfulUnitDistance
