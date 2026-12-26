module

public import FaithfulUnitDistance.DenseWalk.Own
public import FaithfulUnitDistance.DenseWalk.AnalyticAux

@[expose] public section

/-!
# Opposite pairs, and sites against anchors (Section 7.4: Lemma 7.7, (49))

* `opp_needs` is (49): if all participating positions of a degenerate opposite pair are own, an
  anchor `w` of the terminal `t` of the pair that is not adjacent to the other terminal occupies a
  participating position.
* `DWM.DegenOpp.false_of_own`: a degenerate opposite pair has a participating position that is not
  own (the second and third paragraphs of the proof of Lemma 7.7).
* `opposite` is Lemma 7.7.

The helpers of this file and of `DenseWalk.Main` are in the namespace `DenseSetting.DWM`.

## Lean route

(49) is proved as in the paper, by comparing the `J u_t`-component of `Z_w`: on the one hand
`Z = αρ₀ + βρₘ` and `w` is an anchor of `t` only, so `Z_w ∈ ℝ u_t`; on the other hand the positions
`i`, `j` contribute multiples of `u_t`, the positions strictly between contribute nothing (they are
not occupied by `w` or do not participate), and the last term of (42) contributes
`(√3/2) J u_i = ±(√3/2) J u_t`. The scalar product with `J u_i` gives `0 = √3/2`. The hypothesis
that all participating positions are own is not needed for (49) itself.

The case analysis of the proof of Lemma 7.7 (`j - i = 3`; `i = 0`, `j = 5` across the turn; the
count of own inner positions otherwise) follows the paper; the list of opposite pairs is
`oppList`. In the count we bound the set consisting of the participating positions and `l` by
`card_own_inner_le` (at most eight own inner positions).

For the analytic part, the function of Lemma 7.7 is `κ ℓ` with `κ = ∓ 2/√3` and `ℓ` the functional
(40). If `Z ∉ span(ρ₀, ρₘ)`, (C3) and (C1) (`generic_exists_flex_pairing_ne`) give a flex `q` with
`ℓ(q) ≠ 0`, and the analytic curve with velocity `q` (`exists_analytic_curve`) has
`(ℓ ∘ γ)'(0) = ℓ(q) ≠ 0`. If `Z` is in the span, the pair is degenerate; Proposition 7.4
(`foreign_opp`) and Lemma 7.3 (`oppForm`) give a curve with `(ℓ ∘ γ)''(0) ≠ 0`. In both cases
`curve_not_eventually_eq` shows that the function is not constant near `p₀` on `M`.
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

namespace DWM

/-! ### Helpers -/

theorem anc_zero : S.anc 0 = S.a := by simp [DenseSetting.anc]

theorem m_ne_zero : S.m ≠ 0 := by have := S.one_le_m; omega

theorem anc_last : S.anc S.m = S.b := by simp [DenseSetting.anc, m_ne_zero S]

theorem a_mem_N : S.a ∈ N G S.A (S.s 0) := by rw [S.N_zero]; simp

theorem a'_mem_N : S.a' ∈ N G S.A (S.s 0) := by rw [S.N_zero]; simp

theorem b_mem_N : S.b ∈ N G S.A (S.s S.m) := by rw [S.N_last]; simp

theorem b'_mem_N : S.b' ∈ N G S.A (S.s S.m) := by rw [S.N_last]; simp

theorem mem_Ao_of_mem_N {l : ℕ} (hl : l ≤ S.m) {y : V} (hy : y ∈ N G S.A (S.s l)) : y ∈ S.Ao :=
  S.N_subset l hl hy

theorem occupies_of_adj {l : ℕ} (hl : l ≤ S.m) {y : V} (hyA : y ∈ S.A) (h : G.Adj (S.s l) y) :
    S.Occupies y l :=
  ⟨hl, mem_N.2 ⟨h, hyA⟩⟩

theorem isOwn_iff {l : ℕ} :
    S.IsOwn l ↔ S.anc l = S.a ∨ S.anc l = S.a' ∨ S.anc l = S.b ∨ S.anc l = S.b' := by
  simp [DenseSetting.IsOwn, DenseSetting.AP]

theorem u0_ne_zero (l : ℕ) : S.u0 l ≠ 0 := by
  intro h0
  have := S.norm_u0 l
  rw [h0, norm_zero] at this
  exact zero_ne_one this

/-- Consecutive directions differ. -/
theorem u0_succ_ne (l : ℕ) : S.u0 (l + 1) ≠ S.u0 l := by
  rw [S.u0_succ]
  intro h
  have hc : (if S.σ l = 1 then ω else conj ω) = 1 :=
    mul_left_cancel₀ (DWM.u0_ne_zero S l) (h.trans (mul_one _).symm)
  split_ifs at hc
  · have := congrArg Complex.re hc
    rw [ω_re] at this
    norm_num at this
  · have := congrArg Complex.re hc
    rw [Complex.conj_re, ω_re] at this
    norm_num at this

/-- An anchor of `s₀` that is not an anchor of `sₘ` (no `4`-cycle). -/
theorem exists_zero_not_last : ∃ w, (w = S.a ∨ w = S.a') ∧ w ≠ S.b ∧ w ≠ S.b' := by
  by_contra! H
  have hsub : ({S.a, S.a'} : Finset V) ⊆ ({S.a, S.a'} : Finset V) ∩ {S.b, S.b'} := by
    intro v hv
    rw [Finset.mem_inter]
    refine ⟨hv, ?_⟩
    have hv' : v = S.a ∨ v = S.a' := by simpa using hv
    by_cases hvb : v = S.b
    · simp [hvb]
    · simp [H v hv' hvb]
  have := (Finset.card_le_card hsub).trans S.card_pairs_inter_le
  rw [Finset.card_pair S.a_ne] at this
  omega

/-- An anchor of `sₘ` that is not an anchor of `s₀`. -/
theorem exists_last_not_zero : ∃ w, (w = S.b ∨ w = S.b') ∧ w ≠ S.a ∧ w ≠ S.a' := by
  by_contra! H
  have hsub : ({S.b, S.b'} : Finset V) ⊆ ({S.a, S.a'} : Finset V) ∩ {S.b, S.b'} := by
    intro v hv
    rw [Finset.mem_inter]
    refine ⟨?_, hv⟩
    have hv' : v = S.b ∨ v = S.b' := by simpa using hv
    by_cases hva : v = S.a
    · simp [hva]
    · simp [H v hv' hva]
  have := (Finset.card_le_card hsub).trans S.card_pairs_inter_le
  rw [Finset.card_pair S.b_ne] at this
  omega

theorem oppX_zero : S.oppX 0 = S.a := by simp [DenseSetting.oppX]

theorem oppX'_zero : S.oppX' 0 = S.a' := by simp [DenseSetting.oppX']

theorem oppX_pos {i : ℕ} (hi : i ≠ 0) : S.oppX i = S.b := by simp [DenseSetting.oppX, hi]

theorem oppX'_pos {i : ℕ} (hi : i ≠ 0) : S.oppX' i = S.b' := by simp [DenseSetting.oppX', hi]

theorem oppX_ne (i : ℕ) : S.oppX i ≠ S.oppX' i := by
  by_cases hi : i = 0
  · rw [hi, DWM.oppX_zero, DWM.oppX'_zero]; exact S.a_ne
  · rw [DWM.oppX_pos S hi, DWM.oppX'_pos S hi]; exact S.b_ne

theorem oppX_mem_Ao (i : ℕ) : S.oppX i ∈ S.Ao ∧ S.oppX' i ∈ S.Ao := by
  by_cases hi : i = 0
  · rw [hi, DWM.oppX_zero, DWM.oppX'_zero]
    exact ⟨DWM.mem_Ao_of_mem_N S (Nat.zero_le _) (DWM.a_mem_N S),
      DWM.mem_Ao_of_mem_N S (Nat.zero_le _) (DWM.a'_mem_N S)⟩
  · rw [DWM.oppX_pos S hi, DWM.oppX'_pos S hi]
    exact ⟨DWM.mem_Ao_of_mem_N S le_rfl (DWM.b_mem_N S), DWM.mem_Ao_of_mem_N S le_rfl (DWM.b'_mem_N S)⟩

theorem pairSign_ne_zero (i j : ℕ) : S.pairSign i j ≠ 0 := by
  rcases S.σ_cases (j - 1) with h | h <;> simp [DenseSetting.pairSign, h]

omit [Fintype V] in
theorem single_apply_eq (y : V) (z : ℂ) : single y z y = z := by simp [single]

omit [Fintype V] in
theorem single_apply_ne {y v : V} (h : v ≠ y) (z : ℂ) : single y z v = 0 := by
  simp [single, h]

/-- The load `Z` of an opposite pair is supported on `A°`. -/
theorem oppLoad_supp {i j : ℕ} (hj : j ≤ S.m) : ∀ v, v ∉ S.Ao → S.oppLoad i j v = 0 := by
  intro v hv
  have hx := DWM.oppX_mem_Ao S i
  have h1 : v ≠ S.oppX i := fun h => hv (h ▸ hx.1)
  have h2 : v ≠ S.oppX' i := fun h => hv (h ▸ hx.2)
  simp only [DenseSetting.oppLoad, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    DWM.single_apply_ne h1, DWM.single_apply_ne h2, add_zero, smul_zero]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' : k ≤ S.m := by rw [Finset.mem_Icc] at hk; omega
  have h3 : v ≠ S.anc k := fun h => hv (h ▸ S.anc_mem_Ao hk')
  rw [DWM.single_apply_ne h3, smul_zero]

/-- The function of Lemma 7.7 vanishes at `p₀`. -/
theorem opp_value_zero {i j : ℕ} (h : S.OppPair i j) (x : ι → ℝ) :
    ⟪Complex.I * S.u x (S.oppTerm i j), S.p0 x (S.s i) + S.p0 x (S.s j) - S.p0 x (S.oppX i) -
      S.p0 x (S.oppX' i)⟫_ℝ = 0 := by
  have hx := DWM.oppX_mem_Ao S i
  rw [S.p0_s x (show i ≤ S.m by have := h.lt; have := h.le_m; omega), S.p0_s x h.le_m,
    S.Ao_zero x _ hx.1,
    S.Ao_zero x _ hx.2]
  have : S.u x j = -S.u x i := by simp only [DenseSetting.u, h.opp, mul_neg]
  rw [this]
  simp

end DWM

/-- **(49)** In the proof of Lemma 7.7: if all participating positions of a degenerate opposite
pair are own, an anchor `w` of `t` that is not adjacent to the other terminal of `P` occupies a
participating position `k`, `i < k < j`. -/
theorem opp_needs {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β)
    (hown : ∀ k ∈ S.oppPartSet i j, S.IsOwn k) {w : V}
    (hw : w = S.oppX i ∨ w = S.oppX' i)
    (hw' : ¬ S.Occupies w (if i = 0 then S.m else 0)) :
    ∃ k ∈ S.oppPartSet i j, S.Occupies w k := by
  by_contra hno
  push_neg at hno
  have hu : ‖S.u0 i‖ = 1 := S.norm_u0 i
  have hji : S.u0 j = -S.u0 i := h.opp
  -- the `J u_i`-component of `Z_w`, computed from `Z = αρ₀ + βρₘ`
  have h1 : ⟪Complex.I * S.u0 i, S.oppLoad i j w⟫_ℝ = 0 := by
    rw [h.load]
    simp only [Pi.add_apply, Pi.smul_apply, inner_add_right, real_inner_smul_right,
      DenseSetting.row0, DenseSetting.rowm, termRow, Pi.sub_apply, inner_sub_right]
    by_cases hi : i = 0
    · subst hi
      have hwm : w ≠ S.b ∧ w ≠ S.b' := by
        rw [if_pos rfl, S.occupies_last_iff] at hw'
        push_neg at hw'
        exact hw'
      rw [DWM.single_apply_ne hwm.1, DWM.single_apply_ne hwm.2]
      rcases hw with rfl | rfl
      · rw [DWM.oppX_zero, DWM.single_apply_eq, DWM.single_apply_ne S.a_ne]
        simp only [innerI_self_eq_zero, inner_zero_right, mul_zero, sub_zero, add_zero]
      · rw [DWM.oppX'_zero, DWM.single_apply_eq, DWM.single_apply_ne S.a_ne.symm]
        simp only [innerI_self_eq_zero, inner_zero_right, mul_zero, sub_zero, add_zero]
    · have hjm : j = S.m := (h.shape.resolve_left (fun h' => hi h'.1)).2
      have hwa : w ≠ S.a ∧ w ≠ S.a' := by
        rw [if_neg hi, S.occupies_zero_iff] at hw'
        push_neg at hw'
        exact hw'
      rw [DWM.single_apply_ne hwa.1, DWM.single_apply_ne hwa.2, ← hjm, hji]
      rcases hw with rfl | rfl
      · rw [DWM.oppX_pos S hi, DWM.single_apply_eq, DWM.single_apply_ne S.b_ne]
        simp only [innerI_self_eq_zero, inner_zero_right, mul_zero, sub_zero, add_zero, neg_zero,
          inner_neg_right]
      · rw [DWM.oppX'_pos S hi, DWM.single_apply_eq, DWM.single_apply_ne S.b_ne.symm]
        simp only [innerI_self_eq_zero, inner_zero_right, mul_zero, sub_zero, add_zero, neg_zero,
          inner_neg_right]
  -- the same component computed from the definition (42)
  have hterm : ∀ k ∈ Icc i j,
      ⟪Complex.I * S.u0 i, (S.weight 0 1 i j k • single (S.anc k) (S.u0 k)) w⟫_ℝ = 0 := by
    intro k hk
    rw [Pi.smul_apply, real_inner_smul_right]
    rw [Finset.mem_Icc] at hk
    by_cases hki : k = i
    · rw [hki]
      by_cases hwa : w = S.anc i
      · rw [hwa, DWM.single_apply_eq, innerI_self_eq_zero, mul_zero]
      · rw [DWM.single_apply_ne hwa, inner_zero_right, mul_zero]
    by_cases hkj : k = j
    · rw [hkj]
      by_cases hwa : w = S.anc j
      · rw [hwa, DWM.single_apply_eq, hji, inner_neg_right, innerI_self_eq_zero, neg_zero,
          mul_zero]
      · rw [DWM.single_apply_ne hwa, inner_zero_right, mul_zero]
    have hk' : i < k ∧ k < j := ⟨by omega, by omega⟩
    by_cases hwt : S.weight 0 1 i j k = 0
    · rw [hwt, zero_mul]
    · have hmem : k ∈ S.oppPartSet i j := by
        simp only [DenseSetting.oppPartSet, Finset.mem_filter, Finset.mem_Ioo]
        exact ⟨hk', hwt⟩
      have hnocc := hno k hmem
      have hkm : k < S.m := by have := h.le_m; omega
      rw [S.occupies_iff_anc (by omega) hkm] at hnocc
      rw [DWM.single_apply_ne hnocc, inner_zero_right, mul_zero]
  have h2 : ⟪Complex.I * S.u0 i, S.oppLoad i j w⟫_ℝ = Real.sqrt 3 / 2 := by
    have hsplit : S.oppLoad i j w =
        (∑ k ∈ Icc i j, (S.weight 0 1 i j k • single (S.anc k) (S.u0 k)) w) +
          (Real.sqrt 3 / 2) • (single (S.oppX i) (Complex.I * S.u0 i) w +
            single (S.oppX' i) (Complex.I * S.u0 i) w) := by
      simp only [DenseSetting.oppLoad, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    rw [hsplit, inner_add_right, inner_sum, Finset.sum_eq_zero hterm, zero_add,
      real_inner_smul_right, inner_add_right]
    have hxx := DWM.oppX_ne S i
    rcases hw with rfl | rfl
    · rw [DWM.single_apply_eq, DWM.single_apply_ne hxx, inner_zero_right, add_zero,
        innerI_innerI_eq_sq, hu, one_pow, mul_one]
    · rw [DWM.single_apply_eq, DWM.single_apply_ne hxx.symm, inner_zero_right, zero_add,
        innerI_innerI_eq_sq, hu, one_pow, mul_one]
  have : Real.sqrt 3 / 2 ≠ 0 := by positivity
  exact this (h2.symm.trans h1)

namespace DWM

/-- The case `i = 0`, `j = 5` across the turn in the proof of Lemma 7.7. -/
theorem DegenOpp.false_of_own_five {α β : ℝ} (h : S.DegenOpp 0 5 α β)
    (hown : ∀ k ∈ S.oppPartSet 0 5, S.IsOwn k)
    (hwt : ∀ k, 1 < k → k < 5 → S.weight 0 1 0 5 k = -S.pairSign 0 5)
    (hw1 : S.weight 0 1 0 5 1 = 0) : False := by
  have h5m : 5 < S.m := (h.shape.resolve_right (by omega)).2
  have hpart : ∀ k, k ∈ S.oppPartSet 0 5 ↔ k = 2 ∨ k = 3 ∨ k = 4 := by
    intro k
    simp only [DenseSetting.oppPartSet, Finset.mem_filter, Finset.mem_Ioo]
    constructor
    · rintro ⟨⟨hk0, hk5⟩, hwk⟩
      have : k ≠ 1 := by rintro rfl; exact hwk hw1
      omega
    · intro hk
      have hk' : 1 < k ∧ k < 5 := by omega
      exact ⟨⟨by omega, hk'.2⟩, by
        rw [hwt k hk'.1 hk'.2]; exact neg_ne_zero.2 (DWM.pairSign_ne_zero S _ _)⟩
  have hocc : ∀ y k, 0 < k → k < S.m → (S.Occupies y k ↔ y = S.anc k) :=
    fun y k h0 hm => S.occupies_iff_anc h0 hm
  have hna2 := S.near_zero (l := 2) (Or.inr rfl) (by omega)
  -- an anchor of `s₀` not adjacent to `sₘ` occupies `3` or `4`
  have h34 : ∀ y, (y = S.a ∨ y = S.a') → ¬ S.Occupies y S.m →
      S.Occupies y 3 ∨ S.Occupies y 4 := by
    intro y hy hym
    have hy' : y = S.oppX 0 ∨ y = S.oppX' 0 := by rw [DWM.oppX_zero, DWM.oppX'_zero]; exact hy
    obtain ⟨k, hk, hyk⟩ := S.opp_needs h hown hy' (by rw [if_pos rfl]; exact hym)
    rcases (hpart k).1 hk with rfl | rfl | rfl
    · exfalso
      rw [hocc y 2 (by norm_num) (by omega)] at hyk
      rcases hy with hy | hy
      · exact hna2.1 (hyk.symm.trans hy)
      · exact hna2.2 (hyk.symm.trans hy)
    · exact Or.inl hyk
    · exact Or.inr hyk
  -- an anchor occupying `3` or `4` does not occupy `5`
  have hno5 : ∀ y, (S.Occupies y 3 ∨ S.Occupies y 4) → ¬ S.Occupies y 5 := by
    rintro y (hy | hy) hy5
    · have := S.gap_three hy hy5 (by norm_num); omega
    · have := S.gap_three hy hy5 (by norm_num); omega
  obtain ⟨w, hw, hwb, hwb'⟩ := DWM.exists_zero_not_last S
  have hwm : ¬ S.Occupies w S.m := by
    rw [S.occupies_last_iff]; push_neg; exact ⟨hwb, hwb'⟩
  have hw5 := hno5 w (h34 w hw hwm)
  obtain ⟨w', hw', hpair⟩ : ∃ w', (w' = S.a ∨ w' = S.a') ∧
      ∀ y, (y = S.a ∨ y = S.a') → y = w ∨ y = w' := by
    rcases hw with rfl | rfl
    · exact ⟨S.a', Or.inr rfl, fun y hy => hy⟩
    · exact ⟨S.a, Or.inl rfl, fun y hy => hy.symm⟩
  -- the other anchor `w'` of `s₀` is adjacent to `s₅`
  have hadj5 : S.Occupies S.a 5 ∨ S.Occupies S.a' 5 := by
    have hA : G.Adj (S.s 5) S.a ∨ G.Adj (S.s 5) S.a' := by
      simpa [DenseSetting.oppInner, DWM.oppX_zero, DWM.oppX'_zero] using h.adj
    have haA : S.a ∈ S.A := (mem_N.1 (DWM.a_mem_N S)).2
    have ha'A : S.a' ∈ S.A := (mem_N.1 (DWM.a'_mem_N S)).2
    rcases hA with hA | hA
    · exact Or.inl (DWM.occupies_of_adj S (by omega) haA hA)
    · exact Or.inr (DWM.occupies_of_adj S (by omega) ha'A hA)
  have hw'5 : S.Occupies w' 5 := by
    rcases hadj5 with h' | h'
    · rcases hpair S.a (Or.inl rfl) with h'' | h''
      · rw [h''] at h'; exact absurd h' hw5
      · rwa [h''] at h'
    · rcases hpair S.a' (Or.inr rfl) with h'' | h''
      · rw [h''] at h'; exact absurd h' hw5
      · rwa [h''] at h'
  by_cases hd : w' = S.b ∨ w' = S.b'
  · -- `w'` is the common anchor of the two anchor pairs
    have ho2 := (DWM.isOwn_iff S).1 (hown 2 ((hpart 2).2 (Or.inl rfl)))
    have hb2 : S.anc 2 = S.b ∨ S.anc 2 = S.b' := by
      rcases ho2 with h' | h' | h' | h'
      · exact absurd h' hna2.1
      · exact absurd h' hna2.2
      · exact Or.inl h'
      · exact Or.inr h'
    have h2w' : S.anc 2 ≠ w' := by
      intro he
      rcases hw' with h' | h'
      · exact hna2.1 (he.trans h')
      · exact hna2.2 (he.trans h')
    have hbb : ∀ y, (y = S.b ∨ y = S.b') → y = w' ∨ y = S.anc 2 := by
      intro y hy
      rcases hd with h1 | h1 <;> rcases hb2 with h2 | h2 <;> rcases hy with h3 | h3
      all_goals first
        | exact Or.inl (h3.trans h1.symm)
        | exact Or.inr (h3.trans h2.symm)
        | exact absurd (h2.trans h1.symm) h2w'
    have h2occ : S.Occupies (S.anc 2) 2 := (hocc _ 2 (by norm_num) (by omega)).2 rfl
    have hk : ∀ k, (k = 3 ∨ k = 4) → S.anc k = w := by
      intro k hk
      have hok := (DWM.isOwn_iff S).1 (hown k ((hpart k).2 (by omega)))
      have hk_occ : S.Occupies (S.anc k) k := (hocc _ k (by omega) (by omega)).2 rfl
      have hne5 : S.anc k ≠ w' := by
        intro he
        rw [he] at hk_occ
        have := S.gap_three hk_occ hw'5 (by omega)
        omega
      have hne2 : S.anc k ≠ S.anc 2 := by
        intro he
        rw [he] at hk_occ
        have := S.gap_three h2occ hk_occ (by omega)
        omega
      rcases hok with h' | h' | h' | h'
      · rcases hpair _ (Or.inl h') with h'' | h''
        · exact h''
        · exact absurd h'' hne5
      · rcases hpair _ (Or.inr h') with h'' | h''
        · exact h''
        · exact absurd h'' hne5
      · rcases hbb _ (Or.inl h') with h'' | h''
        · exact absurd h'' hne5
        · exact absurd h'' hne2
      · rcases hbb _ (Or.inr h') with h'' | h''
        · exact absurd h'' hne5
        · exact absurd h'' hne2
    have o3 : S.Occupies w 3 := (hocc w 3 (by norm_num) (by omega)).2 (hk 3 (Or.inl rfl)).symm
    have o4 : S.Occupies w 4 := (hocc w 4 (by norm_num) (by omega)).2 (hk 4 (Or.inr rfl)).symm
    have := S.gap_three o3 o4 (by norm_num)
    omega
  · -- disjoint anchor pairs: (49) for `w'`
    have hw'm : ¬ S.Occupies w' S.m := by rw [S.occupies_last_iff]; exact hd
    exact hno5 w' (h34 w' hw' hw'm) hw'5

/-- **Lemma 7.7**, second and third paragraphs: a degenerate opposite pair has a participating
position that is not own. -/
theorem DegenOpp.false_of_own {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β)
    (hown : ∀ k ∈ S.oppPartSet i j, S.IsOwn k) : False := by
  have hjm := h.le_m
  have hij := h.lt
  -- an anchor of the terminal of the pair that is not adjacent to the other terminal
  obtain ⟨w, hw, hw'⟩ : ∃ w, (w = S.oppX i ∨ w = S.oppX' i) ∧
      ¬ S.Occupies w (if i = 0 then S.m else 0) := by
    by_cases hi : i = 0
    · obtain ⟨w, hw, hwb, hwb'⟩ := DWM.exists_zero_not_last S
      refine ⟨w, by rw [hi, DWM.oppX_zero, DWM.oppX'_zero]; exact hw, ?_⟩
      rw [if_pos hi, S.occupies_last_iff]; push_neg; exact ⟨hwb, hwb'⟩
    · obtain ⟨w, hw, hwa, hwa'⟩ := DWM.exists_last_not_zero S
      refine ⟨w, by rw [DWM.oppX_pos S hi, DWM.oppX'_pos S hi]; exact hw, ?_⟩
      rw [if_neg hi, S.occupies_zero_iff]; push_neg; exact ⟨hwa, hwa'⟩
  obtain ⟨k, hk, hwk⟩ := S.opp_needs h hown hw hw'
  have hkI : i < k ∧ k < j := by
    simp only [DenseSetting.oppPartSet, Finset.mem_filter, Finset.mem_Ioo] at hk
    exact hk.1
  have hsg := DWM.pairSign_ne_zero S i j
  have hl : S.IsOwn (oppInner i j) ∧ 0 < oppInner i j ∧ oppInner i j < S.m ∧
      (oppInner i j = i ∨ oppInner i j = j) := by
    obtain ⟨ho1, ho2⟩ := DenseSetting.DegenOpp.isOwn S h
    rcases h.shape with ⟨hi0, hjm'⟩ | ⟨hi0, hjm'⟩
    · have : oppInner i j = j := by simp [DenseSetting.oppInner, hi0]
      rw [this]
      exact ⟨ho2, by omega, hjm', Or.inr rfl⟩
    · have : oppInner i j = i := by simp [DenseSetting.oppInner, show i ≠ 0 by omega]
      rw [this]
      exact ⟨ho1, hi0, by omega, Or.inl rfl⟩
  obtain ⟨hlo, hl0, hlm, hlij⟩ := hl
  rcases S.oppList h.oppPair with ⟨hU, hmod, hwt'⟩ | ⟨hU, hi0, hmod, hw1, hwt'⟩
  · by_cases h3 : j - i = 3
    · by_cases hi : i = 0
      · have hwt0 : S.Occupies w 0 := by
          rw [S.occupies_zero_iff]
          rw [hi, DWM.oppX_zero, DWM.oppX'_zero] at hw
          exact hw
        have := S.gap_three hwt0 hwk (by omega)
        omega
      · have hj : j = S.m := (h.shape.resolve_left (fun h' => hi h'.1)).2
        have hwtm : S.Occupies w S.m := by
          rw [S.occupies_last_iff]
          rw [DWM.oppX_pos S hi, DWM.oppX'_pos S hi] at hw
          exact hw
        have := S.gap_three hwk hwtm (by omega)
        omega
    · have h9 : 9 ≤ j - i := by omega
      have hsub : insert (oppInner i j) (Ioo i j) ⊆ (Ioo 0 S.m).filter S.IsOwn := by
        intro k hk
        rw [Finset.mem_insert] at hk
        rw [Finset.mem_filter, Finset.mem_Ioo]
        rcases hk with hk | hk
        · rw [hk]
          exact ⟨⟨hl0, hlm⟩, hlo⟩
        · rw [Finset.mem_Ioo] at hk
          refine ⟨⟨by omega, by omega⟩, hown k ?_⟩
          simp only [DenseSetting.oppPartSet, Finset.mem_filter, Finset.mem_Ioo]
          exact ⟨hk, by rw [hwt' k hk.1 hk.2]; exact neg_ne_zero.2 hsg⟩
      have hcard : (insert (oppInner i j) (Ioo i j)).card = j - i := by
        rw [Finset.card_insert_of_notMem (by rw [Finset.mem_Ioo]; omega), Nat.card_Ioo]
        omega
      have := (Finset.card_le_card hsub).trans S.card_own_inner_le
      omega
  · subst hi0
    by_cases h5 : j = 5
    · subst h5
      exact DWM.DegenOpp.false_of_own_five S h hown hwt' hw1
    · have h11 : 11 ≤ j := by omega
      have hjm' : j < S.m := (h.shape.resolve_right (by omega)).2
      have hsub : insert j (Ioo 1 j) ⊆ (Ioo 0 S.m).filter S.IsOwn := by
        intro k hk
        rw [Finset.mem_insert] at hk
        rw [Finset.mem_filter, Finset.mem_Ioo]
        rcases hk with hkj | hk
        · rw [hkj]
          have : oppInner 0 j = j := by simp [DenseSetting.oppInner]
          rw [this] at hlo
          exact ⟨⟨by omega, hjm'⟩, hlo⟩
        · rw [Finset.mem_Ioo] at hk
          refine ⟨⟨by omega, by omega⟩, hown k ?_⟩
          simp only [DenseSetting.oppPartSet, Finset.mem_filter, Finset.mem_Ioo]
          exact ⟨⟨by omega, hk.2⟩, by rw [hwt' k hk.1 hk.2]; exact neg_ne_zero.2 hsg⟩
      have hcard : (insert j (Ioo 1 j)).card = j - 1 := by
        rw [Finset.card_insert_of_notMem (by rw [Finset.mem_Ioo]; omega), Nat.card_Ioo]
        omega
      have := (Finset.card_le_card hsub).trans S.card_own_inner_le
      omega

end DWM

/-- **Lemma 7.7.** Let `s_l` be an inner site and `t ∈ {s₀, sₘ}` a terminal with anchors `x, x'`
such that `u_l = -u_t` and `s_l` is adjacent to `x` or `x'` (that is, `(i, j)` is an opposite pair
with `s_l` adjacent to an anchor of `t`). For generic parameters the function
`p ↦ J u_t · (p(s_l) + p(t) - p(x) - p(x'))` is not constant on any neighbourhood of `p₀` in `M`
(its value at `p₀` is `0`). -/
theorem opposite {i j : ℕ} (h : S.OppPair i j)
    (hadj : G.Adj (S.s (oppInner i j)) (S.oppX i) ∨ G.Adj (S.s (oppInner i j)) (S.oppX' i)) :
    Generic (fun x => ¬ ∀ᶠ p in 𝓝[unitSet G] (S.p0 x),
      ⟪Complex.I * S.u x (S.oppTerm i j),
        p (S.s i) + p (S.s j) - p (S.oppX i) - p (S.oppX' i)⟫_ℝ = 0) := by
  have hs3 : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  have hc1 : 2 / Real.sqrt 3 * (Real.sqrt 3 / 2) = 1 := by field_simp
  -- the function is `κ ℓ`
  obtain ⟨κ, hκ0, hF⟩ : ∃ κ : ℝ, κ ≠ 0 ∧ ∀ x (p : V → ℂ), ⟪Complex.I * S.u x (S.oppTerm i j),
      p (S.s i) + p (S.s j) - p (S.oppX i) - p (S.oppX' i)⟫_ℝ =
        κ * S.oppFunctional x i j p := by
    by_cases hi : i = 0
    · refine ⟨-(2 / Real.sqrt 3), neg_ne_zero.2 (div_ne_zero two_ne_zero hs3), fun x p => ?_⟩
      have ht : S.oppTerm i j = i := by simp [DenseSetting.oppTerm, hi]
      simp only [DenseSetting.oppFunctional]
      rw [ht]
      linear_combination
        (-⟪Complex.I * S.u x i, p (S.s i) + p (S.s j) - p (S.oppX i) - p (S.oppX' i)⟫_ℝ) * hc1
    · refine ⟨2 / Real.sqrt 3, div_ne_zero two_ne_zero hs3, fun x p => ?_⟩
      have hjm : j = S.m := (h.shape.resolve_left (fun h' => hi h'.1)).2
      have ht : S.oppTerm i j = S.m := by simp [DenseSetting.oppTerm, hi]
      have hum : S.u x S.m = -S.u x i := by
        simp only [DenseSetting.u, ← hjm, h.opp, mul_neg]
      simp only [DenseSetting.oppFunctional]
      rw [ht, hum, mul_neg, inner_neg_left]
      linear_combination
        (⟪Complex.I * S.u x i, p (S.s i) + p (S.s j) - p (S.oppX i) - p (S.oppX' i)⟫_ℝ) * hc1
  -- a curve along which `ℓ` has a non-zero first or second derivative
  have key : ∀ x (γ : ℝ → V → ℂ), ContDiffAt ℝ 2 γ 0 → γ 0 = S.p0 x →
      (∀ᶠ t in 𝓝 0, γ t ∈ unitSet G) →
      (deriv (fun t => S.oppFunctional x i j (γ t)) 0 ≠ 0 ∨
        deriv (deriv (fun t => S.oppFunctional x i j (γ t))) 0 ≠ 0) →
      ¬ ∀ᶠ p in 𝓝[unitSet G] (S.p0 x), ⟪Complex.I * S.u x (S.oppTerm i j),
        p (S.s i) + p (S.s j) - p (S.oppX i) - p (S.oppX' i)⟫_ℝ = 0 := by
    intro x γ hγ hγ0 hγM hd
    have hfun : (fun t => ⟪Complex.I * S.u x (S.oppTerm i j), γ t (S.s i) + γ t (S.s j) -
        γ t (S.oppX i) - γ t (S.oppX' i)⟫_ℝ) = fun t => κ * S.oppFunctional x i j (γ t) :=
      funext fun t => hF x (γ t)
    have hmain := curve_not_eventually_eq (G := G) (f := fun p : V → ℂ =>
      ⟪Complex.I * S.u x (S.oppTerm i j), p (S.s i) + p (S.s j) - p (S.oppX i) -
        p (S.oppX' i)⟫_ℝ) hγ hγ0 hγM (by
      rcases hd with hd | hd
      · left
        show deriv (fun t => ⟪Complex.I * S.u x (S.oppTerm i j), γ t (S.s i) + γ t (S.s j) -
          γ t (S.oppX i) - γ t (S.oppX' i)⟫_ℝ) 0 ≠ 0
        rw [hfun, deriv_const_mul_field']
        exact mul_ne_zero hκ0 hd
      · right
        show deriv (deriv (fun t => ⟪Complex.I * S.u x (S.oppTerm i j), γ t (S.s i) +
          γ t (S.s j) - γ t (S.oppX i) - γ t (S.oppX' i)⟫_ℝ)) 0 ≠ 0
        rw [hfun, deriv_const_mul_field', deriv_const_mul_field']
        exact mul_ne_zero hκ0 hd)
    intro hev
    apply hmain
    refine hev.mono fun p hp => ?_
    show _ = ⟪Complex.I * S.u x (S.oppTerm i j), S.p0 x (S.s i) + S.p0 x (S.s j) -
      S.p0 x (S.oppX i) - S.p0 x (S.oppX' i)⟫_ℝ
    rw [DWM.opp_value_zero S h x]
    exact hp
  by_cases hZ : S.oppLoad i j ∈ S.rowSpan
  · -- a degenerate opposite pair
    have hZ' : S.oppLoad i j ∈ Submodule.span ℝ {S.row0, S.rowm} := hZ
    obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.1 hZ'
    have hd : S.DegenOpp i j α β := ⟨h.lt, h.le_m, h.shape, h.opp, hadj, hαβ.symm⟩
    by_cases hN : ∃ k ∈ S.oppPartSet i j, ¬ S.IsOwn k
    · refine ((S.foreign_opp hd hN).and S.regular).mono ?_
      rintro x ⟨⟨q, hq, hΦ, hAP⟩, hreg⟩
      obtain ⟨γ, hγa, hγ0, hγd, hγM⟩ := exists_analytic_curve (S.unit x) hreg hq
      have hγ2 : ContDiffAt ℝ 2 γ 0 := hγa.contDiffAt
      refine key x γ hγ2 hγ0 hγM (Or.inr ?_)
      rw [S.oppForm hd x hγ2 hγ0 hγM (by rw [hγd.deriv]; exact hAP), hγd.deriv]
      exact hΦ
    · push_neg at hN
      exact (DWM.DegenOpp.false_of_own S hd hN).elim
  · -- the first-order case: by (C3) the derivative is not zero
    refine ((S.generic_exists_flex_pairing_ne (DWM.oppLoad_supp S h.le_m) hZ).and
      S.regular).mono ?_
    rintro x ⟨⟨q, hq, hne⟩, hreg⟩
    obtain ⟨γ, hγa, hγ0, hγd, hγM⟩ := exists_analytic_curve (S.unit x) hreg hq
    refine key x γ hγa.contDiffAt hγ0 hγM (Or.inl ?_)
    have hD : HasDerivAt (fun t => S.oppFunctional x i j (γ t)) (S.oppFunctional x i j q) 0 := by
      simp only [DenseSetting.oppFunctional]
      exact (hasDerivAt_inner_four _ _ _ _ _ hγd).const_mul _
    rw [hD.deriv, S.oppFunctional_flex h x hq]
    exact hne

end DenseSetting

end FaithfulUnitDistance
