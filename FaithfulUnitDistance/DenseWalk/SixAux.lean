module

public import FaithfulUnitDistance.DenseWalk.Foreign

@[expose] public section

/-!
# Auxiliary facts for Section 7.3

* The steps of the walk: `s7_stepRot s` is `ω` for `s = 1` and `conj ω` otherwise; along steps of one
  sign, `u_{p+k} = u_p ζ^k` (`u0_add`); `ζ^k = A_k + B_k ζ` with integer coefficients
  (`hex_pow`), so sums of hexagon directions are decided by two integers (`hex_sum`,
  `eq_zero_of_add_mul_eq_zero`).
* The walk with a turn: `u₂ = u₀` and `u_{2+k} = u₀ ζ^k` (`turn_u0`).
* An anchor adjacent to a terminal of `P` occupies at most two inner positions, and it is saturated
  if it occupies two (`card_inner_le_two`).
* The components of the load of a pair (`pairLoad_apply`) and the span criterion in the form used
  in Lemma 7.5.
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-! ### Steps of the walk -/

/-- The rotation of a step with sign `s`. -/
noncomputable def s7_stepRot (s : ℝ) : ℂ := if s = 1 then ω else conj ω

theorem stepRot_sq (s : ℝ) : s7_stepRot s ^ 2 = s7_stepRot s - 1 := by
  unfold s7_stepRot
  split_ifs
  · exact ω_sq
  · rw [← map_pow, ω_sq, map_sub, map_one]

theorem stepRot_im_ne (s : ℝ) : (s7_stepRot s).im ≠ 0 := by
  have h3 := sqrt3_pos
  unfold s7_stepRot
  split_ifs
  · rw [ω_im]; linarith
  · rw [Complex.conj_im, ω_im]; linarith

theorem norm_stepRot (s : ℝ) : ‖s7_stepRot s‖ = 1 := by
  unfold s7_stepRot
  split_ifs
  · exact norm_ω
  · simpa using norm_ω

theorem stepRot_neg_mul {s : ℝ} (hs : s = 1 ∨ s = -1) : s7_stepRot (-s) * s7_stepRot s = 1 := by
  rcases hs with rfl | rfl
  · have : ((-1 : ℝ) = 1) = False := by norm_num
    simp only [s7_stepRot, this, ite_false, ite_true]
    rw [mul_comm]; exact ω_mul_conj
  · have : ((-1 : ℝ) = 1) = False := by norm_num
    simp only [s7_stepRot, neg_neg, this, ite_false, ite_true]
    exact ω_mul_conj

theorem u0_succ' (l : ℕ) : S.u0 (l + 1) = S.u0 l * s7_stepRot (S.σ l) := S.u0_succ l

/-- Along steps of one sign, `u_{p+k} = u_p ζ^k`. -/
theorem u0_add {p n : ℕ} (hunif : ∀ k, p ≤ k → k < p + n → S.σ k = S.σ p) :
    ∀ k ≤ n, S.u0 (p + k) = S.u0 p * s7_stepRot (S.σ p) ^ k := by
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, S.u0_succ', ih (by omega), hunif (p + k) (by omega) (by omega), pow_succ,
      mul_assoc]

/-- The coefficient of `1` in `ζ^k = A_k + B_k ζ` for a primitive sixth root of unity `ζ`. -/
def hexA : ℕ → ℤ
  | 0 => 1 | 1 => 0 | 2 => -1 | 3 => -1 | 4 => 0 | 5 => 1 | _ => 0

/-- The coefficient of `ζ` in `ζ^k = A_k + B_k ζ`. -/
def hexB : ℕ → ℤ
  | 0 => 0 | 1 => 1 | 2 => 1 | 3 => 0 | 4 => -1 | 5 => -1 | _ => 0

theorem hex_pow {ζ : ℂ} (hζ : ζ ^ 2 = ζ - 1) {k : ℕ} (hk : k < 6) :
    ζ ^ k = (hexA k : ℂ) + (hexB k : ℂ) * ζ := by
  interval_cases k <;> simp only [hexA, hexB] <;> push_cast
  · ring
  · ring
  · linear_combination hζ
  · linear_combination (ζ + 1) * hζ
  · linear_combination (ζ ^ 2 + ζ) * hζ
  · linear_combination (ζ ^ 3 + ζ ^ 2 - 1) * hζ

theorem hex_sum {ζ : ℂ} (hζ : ζ ^ 2 = ζ - 1) {D : Finset ℕ} (hD : D ⊆ range 6) :
    ∑ k ∈ D, ζ ^ k = ((∑ k ∈ D, hexA k : ℤ) : ℂ) + ((∑ k ∈ D, hexB k : ℤ) : ℂ) * ζ := by
  rw [Finset.sum_congr rfl (fun k hk => hex_pow hζ (Finset.mem_range.1 (hD hk))),
    Finset.sum_add_distrib, ← Finset.sum_mul]
  push_cast
  rfl

theorem eq_zero_of_add_mul_eq_zero {ζ : ℂ} (hζ : ζ.im ≠ 0) {A B : ℝ}
    (h : (A : ℂ) + (B : ℂ) * ζ = 0) : A = 0 ∧ B = 0 := by
  have him := congrArg Complex.im h
  have hre := congrArg Complex.re h
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, zero_add,
    zero_mul, add_zero, Complex.zero_im, Complex.add_re, Complex.mul_re, sub_zero,
    Complex.zero_re] at him hre
  have hB : B = 0 := by
    rcases mul_eq_zero.1 him with h' | h'
    · exact h'
    · exact absurd h' hζ
  subst hB
  simpa using hre

/-- Sums of hexagon directions: `∑_{k ∈ D} u_{p+k} = u_p (A_D + B_D ζ)`. -/
theorem sum_u0_add {p n : ℕ} (hn : 5 ≤ n) (hunif : ∀ k, p ≤ k → k < p + n → S.σ k = S.σ p)
    {D : Finset ℕ} (hD : D ⊆ range 6) :
    ∑ k ∈ D, S.u0 (p + k) = S.u0 p * (((∑ k ∈ D, hexA k : ℤ) : ℂ) +
      ((∑ k ∈ D, hexB k : ℤ) : ℂ) * s7_stepRot (S.σ p)) := by
  rw [← hex_sum (stepRot_sq _) hD, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  exact S.u0_add hunif k (by have := Finset.mem_range.1 (hD hk); omega)

theorem s7_u0_ne_zero (l : ℕ) : S.u0 l ≠ 0 := by
  intro h; have := S.norm_u0 l; rw [h, norm_zero] at this; exact zero_ne_one this

/-- A sum of hexagon directions vanishes iff both integer coefficients vanish. -/
theorem sum_u0_add_eq_zero_iff {p n : ℕ} (hn : 5 ≤ n)
    (hunif : ∀ k, p ≤ k → k < p + n → S.σ k = S.σ p) {D : Finset ℕ} (hD : D ⊆ range 6) :
    ∑ k ∈ D, S.u0 (p + k) = 0 ↔ (∑ k ∈ D, hexA k = 0 ∧ ∑ k ∈ D, hexB k = 0) := by
  rw [S.sum_u0_add hn hunif hD, mul_eq_zero, or_iff_right (S.s7_u0_ne_zero p)]
  constructor
  · intro h
    have := eq_zero_of_add_mul_eq_zero (stepRot_im_ne (S.σ p))
      (A := ((∑ k ∈ D, hexA k : ℤ) : ℝ)) (B := ((∑ k ∈ D, hexB k : ℤ) : ℝ)) (by
        rw [← h]; push_cast; rfl)
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; simp

/-! ### The walk with a turn -/

/-- In the walk with a turn, `u₂ = u₀` and `u_{2+k} = u₀ ζ^k` with the sign of the pair. -/
theorem turn_u0 {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (h : ¬ S.IsUniform i j) :
    3 ∣ S.m ∧ i = 0 ∧ 3 ≤ S.m ∧ (∀ k, 1 ≤ k → k < S.m → S.σ k = S.pairSign i j) ∧
      S.σ 0 = -S.pairSign i j ∧ S.u0 2 = S.u0 0 ∧
      ∀ k, 2 + k ≤ S.m → S.u0 (2 + k) = S.u0 0 * s7_stepRot (S.pairSign i j) ^ k := by
  obtain ⟨h3, hi0, hσ, hσ0⟩ := S.not_isUniform hij hj h
  have hm3 : 3 ≤ S.m := by
    obtain ⟨q, hq⟩ := h3
    have := S.one_le_m
    rcases q with _ | q
    · omega
    · rw [hq]; omega
  have hps : S.pairSign i j = 1 ∨ S.pairSign i j = -1 := S.s7_pairSign_cases i j
  have hu2 : S.u0 2 = S.u0 0 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, S.u0_succ', show (1 : ℕ) = 0 + 1 from rfl, S.u0_succ',
      hσ0, hσ 1 le_rfl (by omega), mul_assoc, stepRot_neg_mul hps, mul_one]
  refine ⟨h3, hi0, hm3, hσ, hσ0, hu2, fun k hk => ?_⟩
  have hunif : ∀ k', 2 ≤ k' → k' < 2 + k → S.σ k' = S.σ 2 := fun k' h1 h2 => by
    rw [hσ k' (by omega) (by omega), hσ 2 (by omega) (by omega)]
  rw [S.u0_add hunif k le_rfl, hu2, hσ 2 (by omega) (by omega)]

/-! ### Inner positions of the anchors of a terminal -/

/-- An anchor of a terminal of `P` occupies at most two inner positions, and it is saturated if it
occupies two of them. -/
theorem card_inner_le_two {y : V} {t : ℕ} (ht : t = 0 ∨ t = S.m) (hy : y ∈ N G S.A (S.s t))
    {L : Finset ℕ} (hL : ∀ l ∈ L, 0 < l ∧ l < S.m ∧ S.anc l = y) :
    L.card ≤ 2 ∧ (L.card = 2 → S.IsSaturated y) := by
  have hadj_t : G.Adj y (S.s t) :=
    ((G.mem_neighborFinset _ _).1 (Finset.mem_filter.1 hy).1).symm
  have htm : t ≤ S.m := by rcases ht with rfl | rfl <;> omega
  have hdeg : (G.neighborFinset y).card = 3 := by
    rw [G.card_neighborFinset_eq_degree]; exact S.cubic.cubic y
  have himg : L.image S.s ⊆ (G.neighborFinset y).erase (S.s t) := by
    intro v hv
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨h0, hm, he⟩ := hL l hl
    refine Finset.mem_erase.2 ⟨fun heq => ?_, ?_⟩
    · have := S.s_injOn l hm.le t htm heq
      rcases ht with rfl | rfl <;> omega
    · rw [G.mem_neighborFinset]
      have := S.anc_mem_N hm.le
      rw [he] at this
      exact ((G.mem_neighborFinset _ _).1 (Finset.mem_filter.1 this).1).symm
  have hinj : Set.InjOn S.s L := fun l hl l' hl' h =>
    S.s_injOn l (hL l hl).2.1.le l' (hL l' hl').2.1.le h
  have hcard : (L.image S.s).card = L.card := Finset.card_image_of_injOn hinj
  have herase : ((G.neighborFinset y).erase (S.s t)).card = 2 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).2 hadj_t), hdeg]
  have hle := Finset.card_le_card himg
  rw [hcard, herase] at hle
  refine ⟨hle, fun h2 => ?_⟩
  have heq : L.image S.s = (G.neighborFinset y).erase (S.s t) :=
    Finset.eq_of_subset_of_card_le himg (by rw [herase, hcard, h2])
  intro v hv
  by_cases hvt : v = S.s t
  · exact ⟨t, htm, hvt.symm⟩
  · have : v ∈ L.image S.s := heq ▸ Finset.mem_erase.2 ⟨hvt, (G.mem_neighborFinset _ _).2 hv⟩
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 this
    exact ⟨l, (hL l hl).2.1.le, rfl⟩

/-- The anchors of a terminal of `P` occupy at most four inner positions. -/
theorem card_inner_pair_le_four {t : ℕ} (ht : t = 0 ∨ t = S.m) {y₁ y₂ : V}
    (hN : N G S.A (S.s t) = {y₁, y₂}) {L : Finset ℕ}
    (hL : ∀ l ∈ L, 0 < l ∧ l < S.m ∧ (S.anc l = y₁ ∨ S.anc l = y₂)) : L.card ≤ 4 := by
  have h1 := S.card_inner_le_two ht (y := y₁) (by rw [hN]; simp) (L := L.filter (S.anc · = y₁))
    (fun l hl => ⟨(hL l (Finset.mem_filter.1 hl).1).1, (hL l (Finset.mem_filter.1 hl).1).2.1,
      (Finset.mem_filter.1 hl).2⟩)
  have h2 := S.card_inner_le_two ht (y := y₂) (by rw [hN]; simp) (L := L.filter (S.anc · = y₂))
    (fun l hl => ⟨(hL l (Finset.mem_filter.1 hl).1).1, (hL l (Finset.mem_filter.1 hl).1).2.1,
      (Finset.mem_filter.1 hl).2⟩)
  have hsub : L ⊆ L.filter (S.anc · = y₁) ∪ L.filter (S.anc · = y₂) := by
    intro l hl
    rcases (hL l hl).2.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hl, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hl, h⟩)
  calc L.card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ 2 + 2 := Nat.add_le_add h1.1 h2.1

/-! ### Loads and the span criterion -/

/-- The component of the load of a pair at an anchor. -/
theorem pairLoad_apply (i j : ℕ) (y : V) :
    S.pairLoad i j y = ∑ l ∈ Icc i j, if S.anc l = y then S.c i j l • S.u0 l else 0 := by
  unfold pairLoad
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl (fun l _ => ?_)
  simp only [Pi.smul_apply, single, Pi.single_apply]
  split_ifs with h1 h2 h2 <;> simp_all

theorem DegenPair.load_mem {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) :
    S.pairLoad i j ∈ S.rowSpan := by
  rw [h.load]
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

/-- The span criterion for disjoint pairs, at one anchor of `s₀`. -/
theorem span_at_a (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {W : V → ℂ}
    (hW : W ∈ S.rowSpan) {y : V} (hy : y ∈ ({S.a, S.a'} : Finset V)) :
    ∃ r : ℝ, W y = r • S.u0 0 := by
  obtain ⟨-, hsa, -, ⟨r, hr⟩, -⟩ := (S.span_criterion_disjoint hd W).1 hW
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact ⟨r, hr⟩
  · refine ⟨-r, ?_⟩
    rw [eq_neg_of_add_eq_zero_right hsa, hr, neg_smul]

/-- The span criterion for disjoint pairs, at one anchor of `sₘ`. -/
theorem span_at_b (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {W : V → ℂ}
    (hW : W ∈ S.rowSpan) {y : V} (hy : y ∈ ({S.b, S.b'} : Finset V)) :
    ∃ r : ℝ, W y = r • S.u0 S.m := by
  obtain ⟨-, -, hsb, -, ⟨r, hr⟩⟩ := (S.span_criterion_disjoint hd W).1 hW
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact ⟨r, hr⟩
  · refine ⟨-r, ?_⟩
    rw [eq_neg_of_add_eq_zero_right hsb, hr, neg_smul]

/-- If `c • w = r • u` for unit vectors `u, w` and `c = ±1`, then `u = ±w`. -/
theorem eq_or_eq_neg_of_smul_eq {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) {c r : ℝ}
    (hc : c = 1 ∨ c = -1) (h : c • w = r • u) : u = w ∨ u = -w := by
  have hn : |r| = 1 := by
    have := congrArg norm h
    rw [norm_smul, norm_smul, hu, hw, Real.norm_eq_abs, Real.norm_eq_abs] at this
    have hc' : |c| = 1 := by rcases hc with rfl | rfl <;> simp
    rw [hc'] at this
    linarith
  rcases abs_eq (zero_le_one) |>.1 hn with rfl | rfl <;> rcases hc with rfl | rfl
  · left; rw [one_smul, one_smul] at h; exact h.symm
  · right; rw [neg_one_smul, one_smul] at h; exact h.symm
  · right; rw [one_smul, neg_one_smul] at h; rw [h, neg_neg]
  · left; rw [neg_one_smul, neg_one_smul] at h; exact (neg_inj.1 h).symm

/-! ### Occupation with disjoint pairs -/

theorem occupies_pair_iff (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) {C : Finset V}
    (hC : C = {S.a, S.a'} ∨ C = {S.b, S.b'}) {l : ℕ} (hl : l ≤ S.m) :
    (∃ y ∈ C, S.Occupies y l) ↔ S.anc l ∈ C := by
  constructor
  · rintro ⟨y, hy, hocc⟩
    rcases Nat.eq_zero_or_pos l with rfl | h0
    · rw [S.s7_anc_zero]
      have := S.occupies_zero_iff.1 hocc
      rcases hC with rfl | rfl
      · simp
      · exfalso
        exact Finset.disjoint_left.1 hd (by rcases this with rfl | rfl <;> simp) hy
    rcases Nat.lt_or_ge l S.m with hm | hm
    · rwa [← (S.occupies_iff_anc h0 hm).1 hocc]
    · have hlm : l = S.m := le_antisymm hl hm
      subst hlm
      rw [S.s7_anc_last]
      have := S.occupies_last_iff.1 hocc
      rcases hC with rfl | rfl
      · exfalso
        exact Finset.disjoint_left.1 hd hy (by rcases this with rfl | rfl <;> simp)
      · simp
  · intro h
    exact ⟨S.anc l, h, S.occupies_anc hl⟩

end DenseSetting

end FaithfulUnitDistance
