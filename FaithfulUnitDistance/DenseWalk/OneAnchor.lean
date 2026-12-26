module

public import FaithfulUnitDistance.DenseWalk.SecondOrder

@[expose] public section

/-!
# Moving one anchor (Section 6.4: Lemmas 6.8 and 6.9)

For a degenerate pair `i < j` and an anchor `y ∉ A_P`, `O = occIn (partSet i j) y` is the set of
participating positions occupied by `y`; `c = -τσ` is their common weight.

## Lean route

* For a motion `q` of `y ∉ A_P`, `X_l = u_l · U_{a_l}` and `T_l = J u_l · U_{a_l}` vanish unless
  `a_l = y` (`motion_X`, `motion_T`); the `α`, `β` terms of (30) vanish since `y ∉ A_P`, and
  consecutive products `X_l X_{l+1}` vanish by (24) (`Phi_motion`). The sum over `[i, j]` reduces to
  `O` (`sum_Icc_motion`).
* `X_i X_j = 0` for a unit pair (`unit_not_both`) follows the paper: types (U0), (T1)–(T3) are
  excluded by `i ≠ 0`; for (U1) `|O| ≤ 1` contradicts `Σ_O u_l = 0`; for (U5) `i, j ∈ O`, and the
  remaining at most one vector of `O` would be `-(u_i + u_j)`, of length `√3`.
* (36), in difference form, is `Y_step`: `Y_p - Y_r = (σ/√3)(X_p + X_r)` when `X` vanishes strictly between `p` and
  `r`; the positions between two elements of `O` occupied by `y` participate (`weight_inner`), so
  they lie in `O` (`mem_O_of_between`).
* The triple computation is the polynomial identity `triple_algebra`
  (`Σ F = (σe - 1)(X₁² + T₁²)`, with `X₂ + i T₂ = ω̄^e (X₁ + i T₁)` etc.), which replaces the
  paper's computation with roots of unity.
* For the last assertion of Lemma 6.8 in case (i) with a neighbour `t ∈ T` of `y`, the velocity
  is `v = J p₀(t)`; it lies in `V_y` because `y` has no other neighbour in `T` (its neighbours are
  `s_l`, `s_{l'}` and `t`). Then `Φ_ij = ⅔ c g`, where `g` is an explicit trigonometric polynomial
  in the difference of the phase `ψ` of `t` (field `T_phase`) and the phase `φ` of `P`, non-zero at
  `ψ - φ = 0` or `π/2`.
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)


/-! ### Rotations -/

theorem rot_re (θ : ℝ) : (rot θ).re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ

theorem rot_im (θ : ℝ) : (rot θ).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ

theorem conj_rot_mul_rot (a b : ℝ) : conj (rot a) * rot b = rot (b - a) := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, rot_re, rot_im, Real.cos_sub]
    ring
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, rot_re, rot_im, Real.sin_sub]
    ring

/-- `Rot(±120°)`. -/
theorem rot_third {e : ℝ} (he : e = 1 ∨ e = -1) :
    (rot (e * (2 * Real.pi / 3))).re = -1 / 2 ∧
      (rot (e * (2 * Real.pi / 3))).im = e * Real.sqrt 3 / 2 := by
  have h1 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have hc : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [h1, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
  have hs : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [h1, Real.sin_pi_sub, Real.sin_pi_div_three]
  rw [rot_re, rot_im]
  rcases he with rfl | rfl
  · rw [one_mul, hc, hs]; constructor <;> ring
  · rw [neg_one_mul, Real.cos_neg, Real.sin_neg, hc, hs]; constructor <;> ring

theorem pairSign_ne_zero (i j : ℕ) : S.pairSign i j ≠ 0 := by
  rcases S.pairSign_cases i j with h | h <;> rw [h] <;> norm_num

/-! ### The participating positions occupied by an anchor -/

theorem mem_occIn_partSet {i j l : ℕ} {y : V} :
    l ∈ S.occIn (S.partSet i j) y ↔ i ≤ l ∧ l ≤ j ∧ S.c i j l ≠ 0 ∧ S.Occupies y l := by
  simp only [occIn, partSet, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- The value of the load of a pair at an anchor `y ∉ A_P`. -/
theorem pairLoad_apply_occ {i j : ℕ} (hj : j ≤ S.m) {y : V} (hy : y ∉ S.AP) :
    S.pairLoad i j y = ∑ l ∈ S.occIn (S.partSet i j) y, (S.c i j l : ℂ) * S.u0 l := by
  have hsub : S.occIn (S.partSet i j) y ⊆ Icc i j := fun l hl => by
    obtain ⟨h1, h2, -, -⟩ := (S.mem_occIn_partSet).1 hl
    exact Finset.mem_Icc.2 ⟨h1, h2⟩
  rw [pairLoad, Finset.sum_apply, ← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun l hl => ?_
    have hanc := S.anc_eq_of_occupies hy ((S.mem_occIn_partSet).1 hl).2.2.2
    simp [single, hanc, Complex.real_smul]
  · intro l hl hlO
    have hl' := Finset.mem_Icc.1 hl
    by_cases hc : S.c i j l = 0
    · simp [hc]
    · have hno : y ≠ S.anc l := fun h' => hlO ((S.mem_occIn_partSet).2
        ⟨hl'.1, hl'.2, hc, S.occupies_of_anc (hl'.2.trans hj) h'.symm⟩)
      simp [single, Pi.single_apply, hno]

/-- The weights on `O` and the vanishing of `Σ_O u_l` (degeneracy gives `W_y = 0`). -/
theorem occ_props {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y : V} (hy : y ∉ S.AP)
    (hc : S.IsCoincident i j → ¬ S.Occupies y i ∧ ¬ S.Occupies y j) :
    (∀ l ∈ S.occIn (S.partSet i j) y, S.c i j l = -(S.τ i j * S.pairSign i j)) ∧
      ∑ l ∈ S.occIn (S.partSet i j) y, S.u0 l = 0 := by
  have hw : ∀ l ∈ S.occIn (S.partSet i j) y, S.c i j l = -(S.τ i j * S.pairSign i j) := by
    intro l hl
    obtain ⟨hil, hlj, hcl, hol⟩ := (S.mem_occIn_partSet).1 hl
    have hl0 : l ≠ 0 := by rintro rfl; exact S.not_occupies_zero hy hol
    rcases S.pairList_weight h.two_le h.le_m h.kind.symm ⟨hil, hlj, hcl⟩ hl0 with
      ⟨hco, hlij, -⟩ | ⟨-, hcw⟩
    · exfalso
      obtain ⟨h1, h2⟩ := hc hco
      rcases hlij with rfl | rfl
      · exact h1 hol
      · exact h2 hol
    · exact hcw
  refine ⟨hw, ?_⟩
  have hr0 : S.row0 ∈ S.rowSpan := Submodule.subset_span (by simp)
  have hrm : S.rowm ∈ S.rowSpan := Submodule.subset_span (by simp)
  have hmem : S.pairLoad i j ∈ S.rowSpan := by
    rw [h.load]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hr0) (Submodule.smul_mem _ _ hrm)
  have h0 := S.rowSpan_apply_eq_zero hmem hy
  rw [S.pairLoad_apply_occ h.le_m hy, Finset.sum_congr rfl (fun l hl => by rw [hw l hl]),
    ← Finset.mul_sum] at h0
  exact (mul_eq_zero.1 h0).resolve_left
    (Complex.ofReal_ne_zero.2 (neg_ne_zero.2 (S.τσ_ne_zero i j)))

theorem sum_u0_ne_zero_of_card_le_one {O : Finset ℕ} (hne : O.Nonempty) (h1 : O.card ≤ 1) :
    ∑ l ∈ O, S.u0 l ≠ 0 := by
  obtain ⟨l, rfl⟩ := (Finset.card_eq_one (s := O)).1 (by have := Finset.card_pos.2 hne; omega)
  rw [Finset.sum_singleton]; exact S.so_u0_ne_zero l

/-- For a unit pair, `y ∉ A_P` cannot occupy both `i` and `j` (proof of Lemma 6.8). -/
theorem unit_not_both {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) (hu : S.IsUnitPair i j)
    {y : V} (hy : y ∉ S.AP) (hocc : (S.occIn (S.partSet i j) y).Nonempty)
    (hi : S.anc i = y) (hj : S.anc j = y) : False := by
  have hij := h.two_le
  have hjm := h.le_m
  have oi := S.occupies_of_anc (by omega : i ≤ S.m) hi
  have oj := S.occupies_of_anc hjm hj
  have hi0 : i ≠ 0 := by rintro rfl; exact S.not_occupies_zero hy oi
  have hsum := (S.occ_props h hy (fun hc' => absurd hc' (S.so_not_coincident_of_unit hu))).2
  have h3 := S.card_le_three_of_occupies (O := S.occIn (S.partSet i j) y)
    (fun l hl => ((S.mem_occIn_partSet).1 hl).2.2.2)
  obtain ⟨T, hT⟩ := (S.pairList_iff hij hjm).1 (Or.inr hu)
  cases T with
  | U0 => exact S.so_not_coincident_of_unit hu (S.pairList_U0 hij hjm hT).1
  | T1 => exact hi0 (S.pairList_T1 hij hjm hT).1
  | T2 => exact hi0 (S.pairList_T2 hij hjm hT).1
  | T3 => exact hi0 (S.pairList_T3 hij hjm hT).1
  | U1 =>
    obtain ⟨-, -, -, hci, hcj, -⟩ := S.pairList_U1 hij hjm hT
    have hiO : i ∉ S.occIn (S.partSet i j) y := fun hl => ((S.mem_occIn_partSet).1 hl).2.2.1 hci
    have hjO : j ∉ S.occIn (S.partSet i j) y := fun hl => ((S.mem_occIn_partSet).1 hl).2.2.1 hcj
    have hcard := S.card_le_three_of_occupies (O := insert i (insert j (S.occIn (S.partSet i j) y)))
      (by
        intro l hl
        simp only [Finset.mem_insert] at hl
        rcases hl with rfl | rfl | hl
        · exact oi
        · exact oj
        · exact ((S.mem_occIn_partSet).1 hl).2.2.2)
    rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, not_or]; exact ⟨by omega, hiO⟩),
      Finset.card_insert_of_notMem hjO] at hcard
    exact S.sum_u0_ne_zero_of_card_le_one hocc (by omega) hsum
  | U5 =>
    obtain ⟨-, -, -, hc1⟩ := S.pairList_U5 hij hjm hT
    have hiO : i ∈ S.occIn (S.partSet i j) y :=
      (S.mem_occIn_partSet).2 ⟨le_rfl, by omega, by rw [hc1 i le_rfl (by omega)]; norm_num, oi⟩
    have hjO : j ∈ S.occIn (S.partSet i j) y :=
      (S.mem_occIn_partSet).2 ⟨by omega, le_rfl, by rw [hc1 j (by omega) le_rfl]; norm_num, oj⟩
    have hiO' : i ∈ (S.occIn (S.partSet i j) y).erase j := Finset.mem_erase.2 ⟨by omega, hiO⟩
    have hR1 : (((S.occIn (S.partSet i j) y).erase j).erase i).card ≤ 1 := by
      rw [Finset.card_erase_of_mem hiO', Finset.card_erase_of_mem hjO]; omega
    rw [← Finset.add_sum_erase _ _ hjO, ← Finset.add_sum_erase _ _ hiO'] at hsum
    have hnorm : ‖S.u0 i + S.u0 j‖ ^ 2 = 3 := by
      have h1 := norm_sub_sq_real (S.u0 i) (S.u0 j)
      have h2 := norm_add_sq_real (S.u0 i) (S.u0 j)
      simp only [S.norm_u0, one_pow] at h1 h2
      have hu' : ‖S.u0 i - S.u0 j‖ = 1 := hu
      rw [hu', one_pow] at h1
      linarith
    have hR : ∑ l ∈ ((S.occIn (S.partSet i j) y).erase j).erase i, S.u0 l =
        -(S.u0 i + S.u0 j) := by linear_combination hsum
    rcases Finset.eq_empty_or_nonempty (((S.occIn (S.partSet i j) y).erase j).erase i) with
      hR0 | hRne
    · rw [hR0, Finset.sum_empty] at hR
      have : ‖S.u0 i + S.u0 j‖ = 0 := by rw [← norm_neg, ← hR, norm_zero]
      rw [this] at hnorm; norm_num at hnorm
    · obtain ⟨l, hl⟩ := (Finset.card_eq_one (s := ((S.occIn (S.partSet i j) y).erase j).erase i)).1
        (by have := Finset.card_pos.2 hRne; omega)
      rw [hl, Finset.sum_singleton] at hR
      have h1 := S.norm_u0 l
      rw [hR, norm_neg] at h1
      rw [h1] at hnorm; norm_num at hnorm

/-! ### Motions -/

theorem motion_q_anc {x : ι → ℝ} {y : V} {v : ℂ} {q : V → ℂ} (hq : S.IsMotion x y v q) {l : ℕ}
    (hl : l ≤ S.m) : q (S.anc l) = if S.anc l = y then v else 0 := by
  by_cases h : S.anc l = y
  · rw [ite_eq_left h, h]; exact hq.2.1
  · rw [ite_eq_right h]; exact hq.2.2 _ (S.anc_mem_Ao hl) h

theorem motion_X {x : ι → ℝ} {y : V} {v : ℂ} {q : V → ℂ} (hq : S.IsMotion x y v q) {l : ℕ}
    (hl : l ≤ S.m) : S.X x q l = if S.anc l = y then ⟪S.u x l, v⟫_ℝ else 0 := by
  rw [S.flex_spoke x hq.1 hl (S.anc_mem_N hl), S.motion_q_anc hq hl]
  by_cases h : S.anc l = y
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, inner_zero_right]

theorem motion_T {x : ι → ℝ} {y : V} {v : ℂ} {q : V → ℂ} (hq : S.IsMotion x y v q) {l : ℕ}
    (hl : l ≤ S.m) :
    S.T x q l = if S.anc l = y then ⟪Complex.I * S.u x l, v⟫_ℝ else 0 := by
  unfold T
  rw [S.motion_q_anc hq hl]
  by_cases h : S.anc l = y
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h, inner_zero_right]

theorem motion_XX {x : ι → ℝ} {y : V} {v : ℂ} {q : V → ℂ} (hy : y ∉ S.AP)
    (hq : S.IsMotion x y v q) {l : ℕ} (hl : l < S.m) : S.X x q l * S.X x q (l + 1) = 0 := by
  rw [S.motion_X hq (l := l) hl.le, S.motion_X hq (l := l + 1) hl]
  by_cases h1 : S.anc l = y
  · by_cases h2 : S.anc (l + 1) = y
    · exfalso
      have := S.gap_three (S.occupies_of_anc hl.le h1) (S.occupies_of_anc hl h2)
        (Nat.lt_succ_self l)
      omega
    · rw [ite_eq_right h2, mul_zero]
  · rw [ite_eq_right h1, zero_mul]

/-- `Φ_ij` on a motion of `y ∉ A_P` (first step of the proof of Lemma 6.8). -/
theorem Phi_motion {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y : V} (hy : y ∉ S.AP)
    {x : ι → ℝ} {v : ℂ} {q : V → ℂ} (hq : S.IsMotion x y v q)
    (hκ : S.κ i j * S.X x q i * S.X x q j = 0) :
    S.Phi i j α β x q = ∑ l ∈ Icc i j, S.c i j l *
      (S.X x q l ^ 2 / 3 + 2 * S.Y x q l * S.T x q l - S.T x q l ^ 2) := by
  obtain ⟨hya, hya', hyb, hyb'⟩ := S.not_mem_AP hy
  have hT0 : S.T x q 0 = 0 := by
    rw [S.motion_T hq (l := 0) (Nat.zero_le _), S.anc_zero, ite_eq_right (Ne.symm hya)]
  have hTm : S.T x q S.m = 0 := by
    rw [S.motion_T hq (l := S.m) le_rfl, S.anc_last, ite_eq_right (Ne.symm hyb)]
  have hT0' : S.T0' x q = 0 := by
    unfold T0'; rw [hq.2.2 _ S.so_a'_mem_Ao (Ne.symm hya'), inner_zero_right]
  have hTm' : S.Tm' x q = 0 := by
    unfold Tm'; rw [hq.2.2 _ S.so_b'_mem_Ao (Ne.symm hyb'), inner_zero_right]
  have hXX : ∑ l ∈ Ico i j, S.σ l * S.X x q l * S.X x q (l + 1) = 0 :=
    Finset.sum_eq_zero fun l hl => by
      have := Finset.mem_Ico.1 hl
      have := h.le_m
      rw [mul_assoc, S.motion_XX hy hq (by omega), mul_zero]
  unfold Phi PhiGen
  rw [hXX, hT0, hT0', hTm, hTm', hκ]
  simp only [DenseSetting.c]
  ring

/-- `κ X_i X_j = 0` for a motion of `y ∉ A_P` (proof of Lemma 6.8). -/
theorem kappa_XX {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y : V} (hy : y ∉ S.AP)
    (hocc : (S.occIn (S.partSet i j) y).Nonempty) {x : ι → ℝ} {v : ℂ} {q : V → ℂ}
    (hq : S.IsMotion x y v q) : S.κ i j * S.X x q i * S.X x q j = 0 := by
  have hij := h.two_le
  have hjm := h.le_m
  rcases h.kind with hu | hcoin
  · by_cases hi : S.anc i = y
    · by_cases hj : S.anc j = y
      · exact (S.unit_not_both h hu hy hocc hi hj).elim
      · rw [S.motion_X hq (l := j) hjm, ite_eq_right hj, mul_zero]
    · rw [S.motion_X hq (l := i) (by omega), ite_eq_right hi, mul_zero, zero_mul]
  · rw [S.so_κ_of_coincident hcoin, zero_mul, zero_mul]

/-- The sum over `[i, j]` in `Φ_ij` reduces to `O` for a motion of `y ∉ A_P`. -/
theorem sum_Icc_motion {i j : ℕ} (hj : j ≤ S.m) {y : V} (hy : y ∉ S.AP) {x : ι → ℝ} {v : ℂ}
    {q : V → ℂ} (hq : S.IsMotion x y v q) :
    ∑ l ∈ Icc i j, S.c i j l *
        (S.X x q l ^ 2 / 3 + 2 * S.Y x q l * S.T x q l - S.T x q l ^ 2) =
      ∑ l ∈ S.occIn (S.partSet i j) y, S.c i j l *
        (S.X x q l ^ 2 / 3 + 2 * S.Y x q l * S.T x q l - S.T x q l ^ 2) := by
  symm
  apply Finset.sum_subset
  · intro l hl
    obtain ⟨h1, h2, -, -⟩ := (S.mem_occIn_partSet).1 hl
    exact Finset.mem_Icc.2 ⟨h1, h2⟩
  · intro l hl hlO
    have hl' := Finset.mem_Icc.1 hl
    have hlm : l ≤ S.m := hl'.2.trans hj
    by_cases hc : S.c i j l = 0
    · rw [hc, zero_mul]
    · have hno : S.anc l ≠ y := fun h' => hlO ((S.mem_occIn_partSet).2
        ⟨hl'.1, hl'.2, hc, S.occupies_of_anc hlm h'⟩)
      rw [S.motion_X hq hlm, S.motion_T hq hlm, ite_eq_right hno, ite_eq_right hno]
      ring

/-- Positions strictly between two positions of a pair, occupied by `y`, participate. -/
theorem mem_O_of_between {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) {y : V} {p k r : ℕ}
    (hpk : p < k) (hkr : k < r) (hip : i ≤ p) (hrj : r ≤ j) (hp0 : p ≠ 0) (hk : S.anc k = y) :
    k ∈ S.occIn (S.partSet i j) y := by
  refine (S.mem_occIn_partSet).2 ⟨by omega, by omega, ?_, S.occupies_of_anc (by omega) hk⟩
  rw [S.weight_inner hij hj (by omega) (by omega) (by omega)]
  exact neg_ne_zero.2 (S.τσ_ne_zero i j)

theorem sum_Ico_add_of_zero (Z : ℕ → ℝ) (p : ℕ) : ∀ n : ℕ,
    (∀ k, p < k → k < p + n + 1 → Z k = 0) →
    ∑ k ∈ Ico p (p + n + 1), (Z k + Z (k + 1)) = Z p + Z (p + n + 1)
  | 0, _ => by
    rw [show p + 0 + 1 = p + 1 by ring, Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self,
      Finset.sum_empty, zero_add]
  | n + 1, hZ => by
    rw [show p + (n + 1) + 1 = p + n + 1 + 1 by ring, Finset.sum_Ico_succ_top (by omega),
      sum_Ico_add_of_zero Z p n (fun k h1 h2 => hZ k h1 (by omega)),
      hZ (p + n + 1) (by omega) (by omega)]
    ring

/-- **(36)**, difference form: along a stretch of the pair on which `X` vanishes strictly between `p` and `r`,
`Y_p - Y_r = (σ/√3)(X_p + X_r)`. -/
theorem Y_step {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (x : ι → ℝ) {q : V → ℂ}
    (hq : q ∈ flexSpace G (S.p0 x)) {p r : ℕ} (hpr : p < r) (hip : i ≤ p) (hrj : r ≤ j)
    (hp0 : p ≠ 0) (hX : ∀ k, p < k → k < r → S.X x q k = 0) :
    S.Y x q p - S.Y x q r = S.pairSign i j * Real.sqrt 3 / 3 * (S.X x q p + S.X x q r) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = p + n + 1 := ⟨r - p - 1, by omega⟩
  have hstep : ∀ k ∈ Ico p (p + n + 1), S.Y x q k - S.Y x q (k + 1) =
      S.pairSign i j * Real.sqrt 3 / 3 * (S.X x q k + S.X x q (k + 1)) := by
    intro k hk
    have hk' := Finset.mem_Ico.1 hk
    have hf := S.flex_path x hq (l := k) (by omega)
    rw [S.sign_eq hij hj (k := k) (by omega) (by omega) (by omega)] at hf
    have hσ := S.pairSign_sq i j
    have hr := sqrt3_sq
    linear_combination (-(S.pairSign i j) * Real.sqrt 3 / 3) * hf -
      ((S.Y x q k - S.Y x q (k + 1)) * S.pairSign i j ^ 2 / 3) * hr -
      (S.Y x q k - S.Y x q (k + 1)) * hσ
  rw [← sum_Ico_telescope (S.Y x q) (by omega : p ≤ p + n + 1), Finset.sum_congr rfl hstep,
    ← Finset.mul_sum, sum_Ico_add_of_zero (S.X x q) p n hX]

/-- The algebra of a triple (proof of Lemma 6.8 (ii), (iii)). -/
theorem triple_algebra (sg e r X1 T1 X2 T2 X3 T3 Y1 Y2 Y3 : ℝ) (hσ : sg ^ 2 = 1) (he : e ^ 2 = 1)
    (hr : r ^ 2 = 3) (hX2 : X2 = -X1 / 2 + e * r / 2 * T1) (hT2 : T2 = -T1 / 2 - e * r / 2 * X1)
    (hX3 : X3 = -X2 / 2 + e * r / 2 * T2) (hT3 : T3 = -T2 / 2 - e * r / 2 * X2)
    (hY2 : Y1 - Y2 = sg * r / 3 * (X1 + X2)) (hY3 : Y2 - Y3 = sg * r / 3 * (X2 + X3)) :
    (X1 ^ 2 / 3 + 2 * Y1 * T1 - T1 ^ 2) + (X2 ^ 2 / 3 + 2 * Y2 * T2 - T2 ^ 2) +
      (X3 ^ 2 / 3 + 2 * Y3 * T3 - T3 ^ 2) = (sg * e - 1) * (X1 ^ 2 + T1 ^ 2) := by
  have hY2' : Y2 = Y1 - sg * r / 3 * (X1 + X2) := by linear_combination (-1 : ℝ) * hY2
  have hY3' : Y3 = Y2 - sg * r / 3 * (X2 + X3) := by linear_combination (-1 : ℝ) * hY3
  subst hY3' hY2' hX3 hT3 hX2 hT2
  linear_combination
    (-r ^ 2 * (3 * T1 ^ 2 * e ^ 2 * r ^ 2 - 4 * T1 ^ 2 * e * r ^ 2 * sg + 3 * T1 ^ 2 * r ^ 2 -
      14 * T1 ^ 2 + 2 * T1 * X1 * e ^ 2 * r ^ 3 * sg - 16 * T1 * X1 * e * r +
      2 * T1 * X1 * r ^ 3 * sg - 4 * T1 * X1 * r * sg + 24 * T1 * Y1 - X1 ^ 2 * e ^ 2 * r ^ 2 -
      4 * X1 ^ 2 * e * r ^ 2 * sg - X1 ^ 2 * r ^ 2 + 26 * X1 ^ 2) / 48) * he +
    (-(-4 * T1 ^ 2 * e * r ^ 2 * sg - 16 * T1 ^ 2 * e * sg + 3 * T1 ^ 2 * r ^ 2 - 5 * T1 ^ 2 -
      16 * T1 * X1 * e * r + 2 * T1 * X1 * r ^ 3 * sg + 2 * T1 * X1 * r * sg + 24 * T1 * Y1 -
      4 * X1 ^ 2 * e * r ^ 2 * sg - 16 * X1 ^ 2 * e * sg - X1 ^ 2 * r ^ 2 + 23 * X1 ^ 2) / 48) * hr

/-- **Lemma 6.8**, first assertion: the participating positions occupied by `y` all have the
weight `c = -τσ`, and they form an antipodal pair or a triple. -/
theorem oneAnchor_shape {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y : V} (hy : y ∉ S.AP)
    (hocc : (S.occIn (S.partSet i j) y).Nonempty)
    (hc : S.IsCoincident i j → ¬ S.Occupies y i ∧ ¬ S.Occupies y j) :
    (∀ l ∈ S.occIn (S.partSet i j) y, S.c i j l = -(S.τ i j * S.pairSign i j)) ∧
      (S.FormsAntipodal (S.occIn (S.partSet i j) y) ∨
        S.FormsTriple (S.occIn (S.partSet i j) y) (S.pairSign i j) ∨
        S.FormsTriple (S.occIn (S.partSet i j) y) (-S.pairSign i j)) := by
  obtain ⟨hw, hsum⟩ := S.occ_props h hy hc
  refine ⟨hw, ?_⟩
  have h3 := S.card_le_three_of_occupies (O := S.occIn (S.partSet i j) y)
    (fun l hl => ((S.mem_occIn_partSet).1 hl).2.2.2)
  rcases S.antipodal_or_triple_of_sum_eq_zero _ hocc h3 hsum with hA | hT | hT
  · exact Or.inl hA
  · rcases S.pairSign_cases i j with hs | hs
    · exact Or.inr (Or.inl (by rw [hs]; exact hT))
    · exact Or.inr (Or.inr (by rw [hs, neg_neg]; exact hT))
  · rcases S.pairSign_cases i j with hs | hs
    · exact Or.inr (Or.inr (by rw [hs]; exact hT))
    · exact Or.inr (Or.inl (by rw [hs]; exact hT))

/-- **Lemma 6.8 (i)**: an antipodal pair; `l` is either of its two positions. -/
theorem oneAnchor_antipodal {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y : V}
    (hy : y ∉ S.AP) (hc : S.IsCoincident i j → ¬ S.Occupies y i ∧ ¬ S.Occupies y j)
    (hA : S.FormsAntipodal (S.occIn (S.partSet i j) y)) (x : ι → ℝ) {v : ℂ} {q : V → ℂ}
    (hq : S.IsMotion x y v q) {l : ℕ} (hl : l ∈ S.occIn (S.partSet i j) y) :
    S.Phi i j α β x q = 2 / 3 * (-(S.τ i j * S.pairSign i j)) *
      (⟪S.u x l, v⟫_ℝ ^ 2 - 3 * ⟪Complex.I * S.u x l, v⟫_ℝ ^ 2) := by
  have hij := h.two_le
  have hjm := h.le_m
  obtain ⟨hw, -⟩ := S.oneAnchor_shape h hy ⟨l, hl⟩ hc
  obtain ⟨l₀, l₀', hlt, hO, hu'⟩ := hA
  have mem0 : l₀ ∈ S.occIn (S.partSet i j) y := by rw [hO]; simp
  have mem1 : l₀' ∈ S.occIn (S.partSet i j) y := by rw [hO]; simp
  obtain ⟨hi0, hj0, -, ho0⟩ := (S.mem_occIn_partSet).1 mem0
  obtain ⟨hi1, hj1, -, ho1⟩ := (S.mem_occIn_partSet).1 mem1
  have hl00 : l₀ ≠ 0 := by rintro rfl; exact S.not_occupies_zero hy ho0
  have ha0 := S.anc_eq_of_occupies hy ho0
  have ha1 := S.anc_eq_of_occupies hy ho1
  have hu1 : S.u x l₀' = -S.u x l₀ := by simp only [DenseSetting.u]; rw [hu']; ring
  have hX0 : S.X x q l₀ = ⟪S.u x l₀, v⟫_ℝ := by
    rw [S.motion_X hq (l := l₀) (by omega), ite_eq_left ha0]
  have hX1 : S.X x q l₀' = -⟪S.u x l₀, v⟫_ℝ := by
    rw [S.motion_X hq (l := l₀') (by omega), ite_eq_left ha1, hu1, inner_neg_left]
  have hT0 : S.T x q l₀ = ⟪Complex.I * S.u x l₀, v⟫_ℝ := by
    rw [S.motion_T hq (l := l₀) (by omega), ite_eq_left ha0]
  have hT1 : S.T x q l₀' = -⟪Complex.I * S.u x l₀, v⟫_ℝ := by
    rw [S.motion_T hq (l := l₀') (by omega), ite_eq_left ha1, hu1, mul_neg, inner_neg_left]
  have hY := S.Y_step hij hjm x hq.1 hlt hi0 hj1 hl00 (fun k h1 h2 => by
    by_cases hk : S.anc k = y
    · exfalso
      have hmem := S.mem_O_of_between hij hjm h1 h2 hi0 hj1 hl00 hk
      rw [hO] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    · rw [S.motion_X hq (l := k) (by omega), ite_eq_right hk])
  have hκ := S.kappa_XX h hy ⟨l, hl⟩ hq
  have hsq : ⟪S.u x l, v⟫_ℝ ^ 2 = ⟪S.u x l₀, v⟫_ℝ ^ 2 ∧
      ⟪Complex.I * S.u x l, v⟫_ℝ ^ 2 = ⟪Complex.I * S.u x l₀, v⟫_ℝ ^ 2 := by
    have hl' := hl
    rw [hO] at hl'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl'
    rcases hl' with rfl | rfl
    · exact ⟨rfl, rfl⟩
    · rw [hu1, mul_neg, inner_neg_left, inner_neg_left, neg_sq, neg_sq]
      exact ⟨rfl, rfl⟩
  rw [S.Phi_motion h hy hq hκ, S.sum_Icc_motion hjm hy hq, hO, Finset.sum_pair hlt.ne,
    hw l₀ mem0, hw l₀' mem1, hsq.1, hsq.2, hX0, hX1, hT0, hT1]
  rw [hX0, hX1] at hY
  linear_combination (-2 * (S.τ i j * S.pairSign i j) * ⟪Complex.I * S.u x l₀, v⟫_ℝ) * hY

/-- The triple formula of the proof of Lemma 6.8: `Φ_ij(q) = c (σ e - 1) |v|²` for a triple of
orientation `e`. -/
theorem triple_formula {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y : V} (hy : y ∉ S.AP)
    (hc : S.IsCoincident i j → ¬ S.Occupies y i ∧ ¬ S.Occupies y j) {e : ℝ}
    (he : e = 1 ∨ e = -1) (hT : S.FormsTriple (S.occIn (S.partSet i j) y) e) (x : ι → ℝ)
    {v : ℂ} {q : V → ℂ} (hq : S.IsMotion x y v q) :
    S.Phi i j α β x q = -(S.τ i j * S.pairSign i j) * ((S.pairSign i j * e - 1) * ‖v‖ ^ 2) := by
  have hij := h.two_le
  have hjm := h.le_m
  obtain ⟨l₁, l₂, l₃, h12, h23, hO, hu2, hu3⟩ := hT
  have mem1 : l₁ ∈ S.occIn (S.partSet i j) y := by rw [hO]; simp
  have mem2 : l₂ ∈ S.occIn (S.partSet i j) y := by rw [hO]; simp
  have mem3 : l₃ ∈ S.occIn (S.partSet i j) y := by rw [hO]; simp
  obtain ⟨hw, -⟩ := S.oneAnchor_shape h hy ⟨l₁, mem1⟩ hc
  obtain ⟨hi1, -, -, ho1⟩ := (S.mem_occIn_partSet).1 mem1
  obtain ⟨-, -, -, ho2⟩ := (S.mem_occIn_partSet).1 mem2
  obtain ⟨-, hj3, -, ho3⟩ := (S.mem_occIn_partSet).1 mem3
  have hl10 : l₁ ≠ 0 := by rintro rfl; exact S.not_occupies_zero hy ho1
  have ha1 := S.anc_eq_of_occupies hy ho1
  have ha2 := S.anc_eq_of_occupies hy ho2
  have ha3 := S.anc_eq_of_occupies hy ho3
  have hm1 : l₁ ≤ S.m := by omega
  have hm2 : l₂ ≤ S.m := by omega
  have hm3 : l₃ ≤ S.m := by omega
  obtain ⟨hρre, hρim⟩ := rot_third he
  have hu2' : S.u x l₂ = S.u x l₁ * rot (e * (2 * Real.pi / 3)) := by
    simp only [DenseSetting.u]; rw [hu2]; ring
  have hu3' : S.u x l₃ = S.u x l₂ * rot (e * (2 * Real.pi / 3)) := by
    simp only [DenseSetting.u]; rw [hu3]; ring
  have hX2 : S.X x q l₂ = -S.X x q l₁ / 2 + e * Real.sqrt 3 / 2 * S.T x q l₁ := by
    rw [S.motion_X hq hm2, S.motion_X hq hm1, S.motion_T hq hm1, ite_eq_left ha2, ite_eq_left ha1,
      ite_eq_left ha1, hu2', inner_mul_right_eq, hρre, hρim]
    ring
  have hT2 : S.T x q l₂ = -S.T x q l₁ / 2 - e * Real.sqrt 3 / 2 * S.X x q l₁ := by
    rw [S.motion_T hq hm2, S.motion_T hq hm1, S.motion_X hq hm1, ite_eq_left ha2, ite_eq_left ha1,
      ite_eq_left ha1, hu2', inner_I_mul_right_eq, hρre, hρim]
    ring
  have hX3 : S.X x q l₃ = -S.X x q l₂ / 2 + e * Real.sqrt 3 / 2 * S.T x q l₂ := by
    rw [S.motion_X hq hm3, S.motion_X hq hm2, S.motion_T hq hm2, ite_eq_left ha3, ite_eq_left ha2,
      ite_eq_left ha2, hu3', inner_mul_right_eq, hρre, hρim]
    ring
  have hT3 : S.T x q l₃ = -S.T x q l₂ / 2 - e * Real.sqrt 3 / 2 * S.X x q l₂ := by
    rw [S.motion_T hq hm3, S.motion_T hq hm2, S.motion_X hq hm2, ite_eq_left ha3, ite_eq_left ha2,
      ite_eq_left ha2, hu3', inner_I_mul_right_eq, hρre, hρim]
    ring
  have hY2 := S.Y_step hij hjm x hq.1 h12 hi1 (by omega) hl10 (fun k k1 k2 => by
    by_cases hk : S.anc k = y
    · exfalso
      have hmem := S.mem_O_of_between hij hjm k1 k2 hi1 (by omega) hl10 hk
      rw [hO] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    · rw [S.motion_X hq (l := k) (by omega), ite_eq_right hk])
  have hY3 := S.Y_step hij hjm x hq.1 h23 (by omega) hj3 (by omega) (fun k k1 k2 => by
    by_cases hk : S.anc k = y
    · exfalso
      have hmem := S.mem_O_of_between hij hjm k1 k2 (by omega) hj3 (by omega) hk
      rw [hO] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    · rw [S.motion_X hq (l := k) (by omega), ite_eq_right hk])
  have hv : ‖v‖ ^ 2 = S.X x q l₁ ^ 2 + S.T x q l₁ ^ 2 := by
    rw [so_norm_sq_eq_inner_sq (S.norm_u x l₁) v, S.motion_X hq hm1, S.motion_T hq hm1,
      ite_eq_left ha1, ite_eq_left ha1]
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have key := triple_algebra (S.pairSign i j) e (Real.sqrt 3) _ _ _ _ _ _ _ _ _
    (S.pairSign_sq i j) he2 sqrt3_sq hX2 hT2 hX3 hT3 hY2 hY3
  have hκ := S.kappa_XX h hy ⟨l₁, mem1⟩ hq
  rw [S.Phi_motion h hy hq hκ, S.sum_Icc_motion hjm hy hq, hO,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_pair h23.ne, hw l₁ mem1, hw l₂ mem2, hw l₃ mem3, hv]
  linear_combination (-(S.τ i j * S.pairSign i j)) * key

/-- **Lemma 6.8 (ii)**: a reverse triple. -/
theorem oneAnchor_reverse {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y : V}
    (hy : y ∉ S.AP) (hc : S.IsCoincident i j → ¬ S.Occupies y i ∧ ¬ S.Occupies y j)
    (hT : S.FormsTriple (S.occIn (S.partSet i j) y) (-S.pairSign i j)) (x : ι → ℝ) {v : ℂ}
    {q : V → ℂ} (hq : S.IsMotion x y v q) :
    S.Phi i j α β x q = -2 * (-(S.τ i j * S.pairSign i j)) * ‖v‖ ^ 2 := by
  have he : -S.pairSign i j = 1 ∨ -S.pairSign i j = -1 := by
    rcases S.pairSign_cases i j with hs | hs <;> rw [hs] <;> norm_num
  rw [S.triple_formula h hy hc he hT x hq]
  have := S.pairSign_sq i j
  linear_combination (S.τ i j * S.pairSign i j * ‖v‖ ^ 2) * this

/-- **Lemma 6.8 (iii)**: a forward triple. -/
theorem oneAnchor_forward {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y : V}
    (hy : y ∉ S.AP) (hc : S.IsCoincident i j → ¬ S.Occupies y i ∧ ¬ S.Occupies y j)
    (hT : S.FormsTriple (S.occIn (S.partSet i j) y) (S.pairSign i j)) (x : ι → ℝ) {v : ℂ}
    {q : V → ℂ} (hq : S.IsMotion x y v q) : S.Phi i j α β x q = 0 := by
  rw [S.triple_formula h hy hc (S.pairSign_cases i j) hT x hq]
  have := S.pairSign_sq i j
  linear_combination (-(S.τ i j * S.pairSign i j) * ‖v‖ ^ 2) * this

/-- **Lemma 6.8**, last assertion: for generic parameters `Φ_ij` is not identically zero on the
flexes if `y` forms an antipodal pair or a reverse triple. -/
theorem oneAnchor_nonzero {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y : V}
    (hy : y ∉ S.AP) (hc : S.IsCoincident i j → ¬ S.Occupies y i ∧ ¬ S.Occupies y j)
    (hAR : S.FormsAntipodal (S.occIn (S.partSet i j) y) ∨
      S.FormsTriple (S.occIn (S.partSet i j) y) (-S.pairSign i j)) :
    Generic (fun x => ∃ q, S.IsMotion x y (q y) q ∧ S.Phi i j α β x q ≠ 0) := by
  have hgen := S.extendsAt_generic.and S.loadExtAt_generic
  rcases hAR with hA | hT
  · obtain ⟨l₀, l₀', hlt, hO, hu'⟩ := hA
    have mem0 : l₀ ∈ S.occIn (S.partSet i j) y := by rw [hO]; simp
    have mem1 : l₀' ∈ S.occIn (S.partSet i j) y := by rw [hO]; simp
    obtain ⟨-, -, -, ho0⟩ := (S.mem_occIn_partSet).1 mem0
    obtain ⟨-, -, -, ho1⟩ := (S.mem_occIn_partSet).1 mem1
    have hyAo : y ∈ S.Ao := S.mem_Ao_of_occupies ho0
    have hΦ : ∀ x v q, S.IsMotion x y v q → S.Phi i j α β x q =
        2 / 3 * (-(S.τ i j * S.pairSign i j)) *
          (⟪S.u x l₀, v⟫_ℝ ^ 2 - 3 * ⟪Complex.I * S.u x l₀, v⟫_ℝ ^ 2) :=
      fun x v q hq => S.oneAnchor_antipodal h hy hc ⟨l₀, l₀', hlt, hO, hu'⟩ x hq mem0
    have hcne : -(S.τ i j * S.pairSign i j) ≠ 0 := neg_ne_zero.2 (S.τσ_ne_zero i j)
    by_cases hTn : ∃ t ∈ Tset G S.A, G.Adj y t
    · obtain ⟨t, htT, hyt⟩ := hTn
      have hinner : ∀ l', S.Occupies y l' → S.s l' ∉ Tset G S.A := by
        intro l' ho hs
        rcases (S.s_mem_Tset_iff ho.1).1 hs with h0 | h0
        · rw [h0] at ho; exact S.not_occupies_zero hy ho
        · rw [h0] at ho; exact S.not_occupies_last hy ho
      have hns : ∀ l ≤ S.m, S.s l ≠ t := by
        intro l hl hst
        have hyA : y ∈ S.A := S.Ao_subset hyAo
        have ho : S.Occupies y l := ⟨hl, Finset.mem_filter.2
          ⟨(G.mem_neighborFinset _ _).2 (by rw [hst]; exact hyt.symm), hyA⟩⟩
        exact hinner l ho (by rw [hst]; exact htT)
      obtain ⟨ψ, hψ, c₀, hc₀, hp0t⟩ := S.T_phase t htT hns
      have huniq : ∀ t' ∈ Tset G S.A, G.Adj y t' → t' = t := by
        intro t' ht' hyt'
        by_contra hne
        have h0 : S.s l₀ ≠ S.s l₀' := fun h' => hlt.ne (S.s_injOn _ ho0.1 _ ho1.1 h')
        have h1 : S.s l₀ ≠ t := fun h' => hinner l₀ ho0 (by rw [h']; exact htT)
        have h2 : S.s l₀ ≠ t' := fun h' => hinner l₀ ho0 (by rw [h']; exact ht')
        have h3 : S.s l₀' ≠ t := fun h' => hinner l₀' ho1 (by rw [h']; exact htT)
        have h4 : S.s l₀' ≠ t' := fun h' => hinner l₀' ho1 (by rw [h']; exact ht')
        have hsub : ({S.s l₀, S.s l₀', t, t'} : Finset V) ⊆ G.neighborFinset y := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [mem_neighborFinset]
          rcases hz with hz | hz | hz | hz <;> rw [hz]
          · exact (mem_N_adj ho0.2).symm
          · exact (mem_N_adj ho1.2).symm
          · exact hyt
          · exact hyt'
        have hcard := Finset.card_le_card hsub
        rw [card_neighborFinset_eq_degree, S.cubic.cubic y,
          Finset.card_insert_of_notMem (by simp [h0, h1, h2]),
          Finset.card_insert_of_notMem (by simp [h3, h4]), Finset.card_pair (Ne.symm hne)] at hcard
        omega
      set w : ℂ := conj (S.u0 l₀) * c₀ with hw
      have hwn : w.re ^ 2 + w.im ^ 2 = 1 := by
        have h1 : ‖w‖ = 1 := by rw [hw, norm_mul, Complex.norm_conj, S.norm_u0, hc₀, one_mul]
        have h2 := congrArg (· ^ 2) h1
        simp only [Complex.sq_norm, Complex.normSq_apply, one_pow] at h2
        linear_combination h2
      set g : (ι → ℝ) → ℝ := fun x =>
        (Real.cos (x ψ - x S.φ) * w.im + Real.sin (x ψ - x S.φ) * w.re) ^ 2 -
          3 * (Real.cos (x ψ - x S.φ) * w.re - Real.sin (x ψ - x S.φ) * w.im) ^ 2 with hg
      have hfg : ∀ x : ι → ℝ, ⟪S.u x l₀, Complex.I * S.p0 x t⟫_ℝ ^ 2 -
          3 * ⟪Complex.I * S.u x l₀, Complex.I * S.p0 x t⟫_ℝ ^ 2 = g x := by
        intro x
        have hz : conj (S.u x l₀) * S.p0 x t = rot (x ψ - x S.φ) * w := by
          rw [hp0t x, hw, S.u_def, map_mul, ← conj_rot_mul_rot]; ring
        rw [inner_eq_re (S.u x l₀), inner_I_eq_im (S.u x l₀), mul_left_comm (conj (S.u x l₀)), hz]
        simp only [hg, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, rot_re, rot_im]
        ring
      have hθ : AnalyticOnNhd ℝ (fun x : ι → ℝ => x ψ - x S.φ) Set.univ :=
        (analyticOnNhd_coord ψ).sub (analyticOnNhd_coord S.φ)
      have hC := AnalyticOnNhd.real_cos hθ
      have hS := AnalyticOnNhd.real_sin hθ
      have ha1 : AnalyticOnNhd ℝ (fun x : ι → ℝ =>
          Real.cos (x ψ - x S.φ) * w.im + Real.sin (x ψ - x S.φ) * w.re) Set.univ :=
        (hC.mul analyticOnNhd_const).add (hS.mul analyticOnNhd_const)
      have ha2 : AnalyticOnNhd ℝ (fun x : ι → ℝ =>
          Real.cos (x ψ - x S.φ) * w.re - Real.sin (x ψ - x S.φ) * w.im) Set.univ :=
        (hC.mul analyticOnNhd_const).sub (hS.mul analyticOnNhd_const)
      have hgan : AnalyticOnNhd ℝ g Set.univ :=
        (ha1.pow 2).sub (analyticOnNhd_const.mul (ha2.pow 2))
      have hgne : ∃ x, g x ≠ 0 := by
        classical
        by_contra hcon
        push_neg at hcon
        have e0 : w.im ^ 2 - 3 * w.re ^ 2 = 0 := by
          have := hcon 0
          simp only [hg, Pi.zero_apply, sub_self, Real.cos_zero, Real.sin_zero] at this
          linear_combination this
        have e1 : w.re ^ 2 - 3 * w.im ^ 2 = 0 := by
          have := hcon (Pi.single ψ (Real.pi / 2))
          simp only [hg, Pi.single_eq_same, Pi.single_eq_of_ne' hψ, sub_zero, Real.cos_pi_div_two,
            Real.sin_pi_div_two] at this
          linear_combination this
        linarith
      refine (hgen.and (Generic.of_analytic hgan hgne)).mono fun x hx => ?_
      obtain ⟨⟨hx1, hx2⟩, hgx⟩ := hx
      have hv : Complex.I * S.p0 x t ∈ S.velSpace x y := by
        simp only [velSpace, Set.mem_setOf_eq]
        intro t' ht' hyt'
        rw [huniq t' ht' hyt']
        exact inner_self_I _
      obtain ⟨q, hq, -⟩ := S.exists_motion hx1 hx2 hyAo hv 0
      refine ⟨q, by rw [hq.2.1]; exact hq, ?_⟩
      rw [hΦ x _ q hq, hfg x]
      exact mul_ne_zero (mul_ne_zero (by norm_num) hcne) hgx
    · push_neg at hTn
      refine hgen.mono fun x hx => ?_
      obtain ⟨hx1, hx2⟩ := hx
      have hv : Complex.I * S.u x l₀ ∈ S.velSpace x y := by
        simp only [velSpace, Set.mem_setOf_eq]
        intro t ht hyt
        exact absurd hyt (hTn t ht)
      obtain ⟨q, hq, -⟩ := S.exists_motion hx1 hx2 hyAo hv 0
      refine ⟨q, by rw [hq.2.1]; exact hq, ?_⟩
      rw [hΦ x _ q hq, inner_self_I, inner_I_I (S.norm_u x l₀)]
      intro h0
      apply S.τσ_ne_zero i j
      linear_combination h0 / 2
  · obtain ⟨l₁, l₂, l₃, h12, h23, hO, hu2, hu3⟩ := hT
    have mem1 : l₁ ∈ S.occIn (S.partSet i j) y := by rw [hO]; simp
    have mem2 : l₂ ∈ S.occIn (S.partSet i j) y := by rw [hO]; simp
    have mem3 : l₃ ∈ S.occIn (S.partSet i j) y := by rw [hO]; simp
    obtain ⟨-, -, -, o1⟩ := (S.mem_occIn_partSet).1 mem1
    obtain ⟨-, -, -, o2⟩ := (S.mem_occIn_partSet).1 mem2
    obtain ⟨-, -, -, o3⟩ := (S.mem_occIn_partSet).1 mem3
    have hl10 : l₁ ≠ 0 := by rintro rfl; exact S.not_occupies_zero hy o1
    have hl3m : l₃ < S.m := lt_of_le_of_ne o3.1 (fun h' => S.not_occupies_last hy (h' ▸ o3))
    have hfree : S.IsFree y :=
      S.isFree_of_three h12 h23 (Nat.pos_of_ne_zero hl10) hl3m o1 o2 o3
    have hyAo : y ∈ S.Ao := S.mem_Ao_of_occupies o1
    refine hgen.mono fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := hx
    have hv : (1 : ℂ) ∈ S.velSpace x y := by
      rw [S.velSpace_eq_univ_of_isFree x hfree]; exact Set.mem_univ _
    obtain ⟨q, hq, -⟩ := S.exists_motion hx1 hx2 hyAo hv 0
    refine ⟨q, by rw [hq.2.1]; exact hq, ?_⟩
    rw [S.oneAnchor_reverse h hy hc ⟨l₁, l₂, l₃, h12, h23, hO, hu2, hu3⟩ x hq, norm_one]
    intro h0
    apply S.τσ_ne_zero i j
    linear_combination h0 / 2

/-- **Lemma 6.9**, first assertion: a uniform coincident pair with `a_i = a_j = y ∉ A_P` and
`W_y ≠ 0` is separated to first order: for generic parameters some flex has
`q_{s_i} ≠ q_{s_j}`. -/
theorem sameAnchor_ne {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (hU0 : S.HasType i j .U0)
    {y : V} (hy : y ∉ S.AP) (hi : S.anc i = y) (hj' : S.anc j = y) (hW : S.pairLoad i j y ≠ 0) :
    Generic (fun x => ∃ q ∈ flexSpace G (S.p0 x), q (S.s i) ≠ q (S.s j)) := by
  obtain ⟨hcoin, -, -, -⟩ := S.pairList_U0 hij hj hU0
  have hspan : S.pairLoad i j ∉ S.rowSpan := fun hmem => hW (S.rowSpan_apply_eq_zero hmem hy)
  have hsupp : ∀ v, v ∉ S.Ao → S.pairLoad i j v = 0 := by
    intro v hv
    rw [pairLoad, Finset.sum_apply]
    refine Finset.sum_eq_zero fun l hl => ?_
    have hl' := Finset.mem_Icc.1 hl
    have hne : v ≠ S.anc l := fun h' => hv (h' ▸ S.anc_mem_Ao (by omega))
    simp [single, Pi.single_apply, hne]
  refine (S.generic_exists_flex_pairing_ne hsupp hspan).mono fun x hx => ?_
  obtain ⟨q, hq, hne⟩ := hx
  refine ⟨q, hq, fun heq => hne ?_⟩
  obtain ⟨-, -, h3, h4⟩ := S.firstOrder_coincident hij hj hcoin x hq
  rw [← h4, ← h3]
  have : S.Y x q i - S.Y x q j = 0 := by
    unfold Y; rw [heq, S.u_eq_of_coincident x hcoin, sub_self]
  rw [this, mul_zero]

/-- **Lemma 6.9**, second assertion: if `W_y = 0`, then `y` occupies a third position `l`,
`i < l < j`, with `u_l = -u_i`, and `y` is free. -/
theorem sameAnchor_third {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (hU0 : S.HasType i j .U0)
    {y : V} (hy : y ∉ S.AP) (hi : S.anc i = y) (hj' : S.anc j = y) (hW : S.pairLoad i j y = 0) :
    (∃ l, i < l ∧ l < j ∧ S.anc l = y ∧ S.u0 l = -S.u0 i) ∧ S.IsFree y := by
  obtain ⟨hcoin, hci, hcj, hcl⟩ := S.pairList_U0 hij hj hU0
  have hco : S.u0 i = S.u0 j := hcoin
  have hσ0 := S.pairSign_ne_zero i j
  have oi := S.occupies_of_anc (by omega : i ≤ S.m) hi
  have oj := S.occupies_of_anc hj hj'
  have hi0 : i ≠ 0 := by rintro rfl; exact S.not_occupies_zero hy oi
  have hjm : j ≠ S.m := fun h' => S.not_occupies_last hy (h' ▸ oj)
  have hiO : i ∈ S.occIn (S.partSet i j) y := (S.mem_occIn_partSet).2
    ⟨le_rfl, by omega, by rw [hci]; exact div_ne_zero (neg_ne_zero.2 hσ0) two_ne_zero, oi⟩
  have hjO : j ∈ S.occIn (S.partSet i j) y := (S.mem_occIn_partSet).2
    ⟨by omega, le_rfl, by rw [hcj]; exact div_ne_zero (neg_ne_zero.2 hσ0) two_ne_zero, oj⟩
  have hiO' : i ∈ (S.occIn (S.partSet i j) y).erase j := Finset.mem_erase.2 ⟨by omega, hiO⟩
  have h3 := S.card_le_three_of_occupies (O := S.occIn (S.partSet i j) y)
    (fun l hl => ((S.mem_occIn_partSet).1 hl).2.2.2)
  have hR1 : (((S.occIn (S.partSet i j) y).erase j).erase i).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hiO', Finset.card_erase_of_mem hjO]; omega
  have hW' := hW
  rw [S.pairLoad_apply_occ hj hy, ← Finset.add_sum_erase _ _ hjO, ← Finset.add_sum_erase _ _ hiO',
    hci, hcj, ← hco] at hW'
  rcases Finset.eq_empty_or_nonempty (((S.occIn (S.partSet i j) y).erase j).erase i) with
    hR0 | hRne
  · exfalso
    rw [hR0, Finset.sum_empty] at hW'
    push_cast at hW'
    apply S.so_u0_ne_zero i
    have h2 : (S.pairSign i j : ℂ) * S.u0 i = 0 := by linear_combination (-1 : ℂ) * hW'
    exact (mul_eq_zero.1 h2).resolve_left (Complex.ofReal_ne_zero.2 hσ0)
  · obtain ⟨l, hl⟩ := (Finset.card_eq_one (s := ((S.occIn (S.partSet i j) y).erase j).erase i)).1
      (by have := Finset.card_pos.2 hRne; omega)
    have hlR : l ∈ ((S.occIn (S.partSet i j) y).erase j).erase i := by
      rw [hl]; exact Finset.mem_singleton_self l
    have hli : l ≠ i := Finset.ne_of_mem_erase hlR
    have hlR' := Finset.mem_of_mem_erase hlR
    have hlj : l ≠ j := Finset.ne_of_mem_erase hlR'
    obtain ⟨hil, hlj', -, hol⟩ := (S.mem_occIn_partSet).1 (Finset.mem_of_mem_erase hlR')
    have hal := S.anc_eq_of_occupies hy hol
    rw [hl, Finset.sum_singleton, hcl l (by omega) (by omega)] at hW'
    push_cast at hW'
    refine ⟨⟨l, by omega, by omega, hal, ?_⟩, S.isFree_of_three (by omega : i < l)
      (by omega : l < j) (Nat.pos_of_ne_zero hi0) (lt_of_le_of_ne hj hjm) oi hol oj⟩
    have h2 : (S.pairSign i j : ℂ) * (S.u0 i + S.u0 l) = 0 := by
      linear_combination (-1 : ℂ) * hW'
    have h4 := (mul_eq_zero.1 h2).resolve_left (Complex.ofReal_ne_zero.2 hσ0)
    linear_combination h4

/-- **Lemma 6.9**, the second-order form: if `W_y = 0` and the pair is degenerate, then
`Φ_ij(q) = -⅔σ((u_i · v)² - 3(J u_i · v)²)` for every motion `q` of `y` with velocity `v`. -/
theorem sameAnchor_Phi {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) (hU0 : S.HasType i j .U0)
    {y : V} (hy : y ∉ S.AP) (hi : S.anc i = y) (hj' : S.anc j = y) (hW : S.pairLoad i j y = 0)
    (x : ι → ℝ) {v : ℂ} {q : V → ℂ} (hq : S.IsMotion x y v q) :
    S.Phi i j α β x q = -(2 / 3) * S.pairSign i j *
      (⟪S.u x i, v⟫_ℝ ^ 2 - 3 * ⟪Complex.I * S.u x i, v⟫_ℝ ^ 2) := by
  have hij := h.two_le
  have hjm := h.le_m
  obtain ⟨⟨l, hil, hlj, hal, hul⟩, -⟩ := S.sameAnchor_third hij hjm hU0 hy hi hj' hW
  obtain ⟨hcoin, hci, hcj, hcl⟩ := S.pairList_U0 hij hjm hU0
  have hσ0 := S.pairSign_ne_zero i j
  have oi := S.occupies_of_anc (by omega : i ≤ S.m) hi
  have oj := S.occupies_of_anc hjm hj'
  have ol := S.occupies_of_anc (by omega : l ≤ S.m) hal
  have hi0 : i ≠ 0 := by rintro rfl; exact S.not_occupies_zero hy oi
  have hiO : i ∈ S.occIn (S.partSet i j) y := (S.mem_occIn_partSet).2
    ⟨le_rfl, by omega, by rw [hci]; exact div_ne_zero (neg_ne_zero.2 hσ0) two_ne_zero, oi⟩
  have hjO : j ∈ S.occIn (S.partSet i j) y := (S.mem_occIn_partSet).2
    ⟨by omega, le_rfl, by rw [hcj]; exact div_ne_zero (neg_ne_zero.2 hσ0) two_ne_zero, oj⟩
  have hlO : l ∈ S.occIn (S.partSet i j) y := (S.mem_occIn_partSet).2
    ⟨by omega, by omega, by rw [hcl l hil hlj]; exact neg_ne_zero.2 hσ0, ol⟩
  have hOeq : S.occIn (S.partSet i j) y = {i, l, j} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with hk | hk | hk <;> rw [hk]
      · exact hiO
      · exact hlO
      · exact hjO
    · rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
        Finset.card_pair (by omega)]
      exact S.card_le_three_of_occupies (fun k hk => ((S.mem_occIn_partSet).1 hk).2.2.2)
  have hκ : S.κ i j * S.X x q i * S.X x q j = 0 := by
    rw [S.so_κ_of_coincident hcoin, zero_mul, zero_mul]
  have hul' : S.u x l = -S.u x i := by simp only [DenseSetting.u]; rw [hul]; ring
  have huj : S.u x j = S.u x i := S.u_eq_of_coincident x hcoin
  have hXi : S.X x q i = ⟪S.u x i, v⟫_ℝ := by
    rw [S.motion_X hq (l := i) (by omega), ite_eq_left hi]
  have hXl : S.X x q l = -⟪S.u x i, v⟫_ℝ := by
    rw [S.motion_X hq (l := l) (by omega), ite_eq_left hal, hul', inner_neg_left]
  have hXj : S.X x q j = ⟪S.u x i, v⟫_ℝ := by
    rw [S.motion_X hq (l := j) hjm, ite_eq_left hj', huj]
  have hTi : S.T x q i = ⟪Complex.I * S.u x i, v⟫_ℝ := by
    rw [S.motion_T hq (l := i) (by omega), ite_eq_left hi]
  have hTl : S.T x q l = -⟪Complex.I * S.u x i, v⟫_ℝ := by
    rw [S.motion_T hq (l := l) (by omega), ite_eq_left hal, hul', mul_neg, inner_neg_left]
  have hTj : S.T x q j = ⟪Complex.I * S.u x i, v⟫_ℝ := by
    rw [S.motion_T hq (l := j) hjm, ite_eq_left hj', huj]
  have hY1 := S.Y_step hij hjm x hq.1 hil le_rfl (by omega) hi0 (fun k k1 k2 => by
    by_cases hk : S.anc k = y
    · exfalso
      have hmem := S.mem_O_of_between hij hjm k1 k2 le_rfl (by omega) hi0 hk
      rw [hOeq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    · rw [S.motion_X hq (l := k) (by omega), ite_eq_right hk])
  have hY2 := S.Y_step hij hjm x hq.1 hlj (by omega) le_rfl (by omega) (fun k k1 k2 => by
    by_cases hk : S.anc k = y
    · exfalso
      have hmem := S.mem_O_of_between hij hjm k1 k2 (by omega) le_rfl (by omega) hk
      rw [hOeq] at hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      omega
    · rw [S.motion_X hq (l := k) (by omega), ite_eq_right hk])
  rw [S.Phi_motion h hy hq hκ, S.sum_Icc_motion hjm hy hq, hOeq,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_pair (by omega), hci, hcj, hcl l hil hlj, hXi, hXl, hXj, hTi, hTl, hTj]
  rw [hXi, hXl] at hY1
  rw [hXl, hXj] at hY2
  linear_combination (-(S.pairSign i j) * ⟪Complex.I * S.u x i, v⟫_ℝ) * hY1 +
    (S.pairSign i j * ⟪Complex.I * S.u x i, v⟫_ℝ) * hY2

/-- **Lemma 6.9**, last assertion: in that case `Φ_ij` is not identically zero on the flexes, for
generic parameters. -/
theorem sameAnchor_nonzero {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β)
    (hU0 : S.HasType i j .U0) {y : V} (hy : y ∉ S.AP) (hi : S.anc i = y) (hj' : S.anc j = y)
    (hW : S.pairLoad i j y = 0) :
    Generic (fun x => ∃ q ∈ flexSpace G (S.p0 x), S.Phi i j α β x q ≠ 0) := by
  obtain ⟨-, hfree⟩ := S.sameAnchor_third h.two_le h.le_m hU0 hy hi hj' hW
  have hyAo : y ∈ S.Ao := by
    rw [← hi]; exact S.anc_mem_Ao (by have := h.two_le; have := h.le_m; omega)
  refine (S.extendsAt_generic.and S.loadExtAt_generic).mono fun x hx => ?_
  obtain ⟨hx1, hx2⟩ := hx
  have hv : Complex.I * S.u x i ∈ S.velSpace x y := by
    rw [S.velSpace_eq_univ_of_isFree x hfree]; exact Set.mem_univ _
  obtain ⟨q, hq, -⟩ := S.exists_motion hx1 hx2 hyAo hv 0
  refine ⟨q, hq.1, ?_⟩
  rw [S.sameAnchor_Phi h hU0 hy hi hj' hW x hq, inner_self_I, inner_I_I (S.norm_u x i)]
  intro h0
  apply S.pairSign_ne_zero i j
  linear_combination h0 / 2

end DenseSetting

end FaithfulUnitDistance
