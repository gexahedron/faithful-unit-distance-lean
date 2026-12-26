module

public import FaithfulUnitDistance.DenseWalk.SpanAux

@[expose] public section

/-!
# The span criterion (Lemma 6.2), radial loads (Lemma 7.2), and (C2), (C4) at the terminals

Loads are functions `V → ℂ`; `span(ρ₀, ρₘ)` is taken at phase `0` (`rowSpan`). At the parameters
`x` everything is rotated by `rot (x φ)`, and membership in the span does not depend on `x`
(the paragraph before Lemma 6.2).

Lean route. Loads are evaluated through the coordinates `termRow u a a' v = ind a a' v • u`
(`DenseWalk.SpanAux`), so a combination `α ρ₀ + β ρₘ` has the value
`(α ind_{aa'}(v)) u₀ + (β ind_{bb'}(v)) uₘ` at `v`. The two equivalences of Lemma 6.2 are
`disjoint_core` and `common_core`. For the last sentence of Lemma 6.2 we use, instead of the
paper's case distinction, the observation that `W_a + W_{a'}` is a real multiple of `uₘ` for every
`W ∈ span(ρ₀, ρₘ)` (`sum_a_of_mem`), while it equals `u₀` for `W = u₀[y] - u₀[z]`; this
contradicts (23). Lemma 7.2 compares the components outside `{y, z}`: if both coefficients are
non-zero, all of `A_P` lies in `{y, z}`, against `|A_P| ≥ 3`. (C2) and (C4) at the terminals
follow from the field `locality` ((C3)) with the loads `J u₀[a] - J u₀[a']` and `u₀[y] - u₀[z]`.
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

omit [Fintype V] in
theorem ind_swap (a a' v : V) : ind a' a v = -ind a a' v := by unfold ind; ring

omit [Fintype V] in
theorem pair_eq_cases {x x' y z : V} (hxx : x ≠ x') (h : ({x, x'} : Finset V) = {y, z}) :
    (x = y ∧ x' = z) ∨ (x = z ∧ x' = y) := by
  have hx : x ∈ ({y, z} : Finset V) := by rw [← h]; simp
  have hx' : x' ∈ ({y, z} : Finset V) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
  rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl
  · exact absurd rfl hxx
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact absurd rfl hxx

omit [Fintype V] in
/-- Lemma 6.2 for disjoint anchor pairs, for arbitrary vectors `u`, `w`. -/
theorem disjoint_core {u w : ℂ} {a a' b b' : V} (haa : a ≠ a') (hbb : b ≠ b') (h1 : a ≠ b)
    (h2 : a ≠ b') (h3 : a' ≠ b) (h4 : a' ≠ b') (W : V → ℂ) :
    (∃ α β : ℝ, α • termRow u a a' + β • termRow w b b' = W) ↔
      (∀ v, v ≠ a → v ≠ a' → v ≠ b → v ≠ b' → W v = 0) ∧ W a + W a' = 0 ∧ W b + W b' = 0 ∧
        (∃ r : ℝ, W a = r • u) ∧ ∃ r : ℝ, W b = r • w := by
  constructor
  · rintro ⟨α, β, rfl⟩
    simp only [comb_apply]
    refine ⟨fun v g1 g2 g3 g4 => ?_, ?_, ?_, ⟨α, ?_⟩, ⟨β, ?_⟩⟩
    · rw [ind_of_ne g1 g2, ind_of_ne g3 g4]; simp
    · rw [ind_self_left haa, ind_self_right haa, ind_of_ne h1 h2, ind_of_ne h3 h4]; simp
    · rw [ind_self_left hbb, ind_self_right hbb, ind_of_ne h1.symm h3.symm,
        ind_of_ne h2.symm h4.symm]; simp
    · rw [ind_self_left haa, ind_of_ne h1 h2]; simp
    · rw [ind_self_left hbb, ind_of_ne h1.symm h3.symm]; simp
  · rintro ⟨h0, ha, hb, ⟨r, hr⟩, ⟨s, hs⟩⟩
    refine ⟨r, s, funext fun v => ?_⟩
    rw [comb_apply]
    by_cases g1 : v = a
    · rw [g1, ind_self_left haa, ind_of_ne h1 h2, hr]; simp
    by_cases g2 : v = a'
    · rw [g2, ind_self_right haa, ind_of_ne h3 h4, show W a' = -W a by linear_combination ha,
        hr]; simp
    by_cases g3 : v = b
    · rw [g3, ind_of_ne h1.symm h3.symm, ind_self_left hbb, hs]; simp
    by_cases g4 : v = b'
    · rw [g4, ind_of_ne h2.symm h4.symm, ind_self_right hbb,
        show W b' = -W b by linear_combination hb, hs]; simp
    rw [ind_of_ne g1 g2, ind_of_ne g3 g4, h0 v g1 g2 g3 g4]; simp

omit [Fintype V] in
/-- Lemma 6.2 for anchor pairs `{a₁, c}`, `{b₁, c}` with a common anchor `c`. -/
theorem common_core {u w : ℂ} {a₁ b₁ c : V} (h1 : a₁ ≠ c) (h2 : b₁ ≠ c) (h3 : a₁ ≠ b₁)
    (W : V → ℂ) :
    (∃ α β : ℝ, α • termRow u a₁ c + β • termRow w b₁ c = W) ↔
      (∀ v, v ≠ a₁ → v ≠ b₁ → v ≠ c → W v = 0) ∧ W a₁ + W b₁ + W c = 0 ∧
        (∃ r : ℝ, W a₁ = r • u) ∧ ∃ r : ℝ, W b₁ = r • w := by
  constructor
  · rintro ⟨α, β, rfl⟩
    simp only [comb_apply]
    refine ⟨fun v g1 g2 g3 => ?_, ?_, ⟨α, ?_⟩, ⟨β, ?_⟩⟩
    · rw [ind_of_ne g1 g3, ind_of_ne g2 g3]; simp
    · rw [ind_self_left h1, ind_of_ne h3 h1, ind_of_ne h3.symm h2, ind_self_left h2,
        ind_self_right h1, ind_self_right h2]
      simp only [mul_one, mul_zero, mul_neg, zero_smul, add_zero, zero_add, neg_smul]
      abel
    · rw [ind_self_left h1, ind_of_ne h3 h1]; simp
    · rw [ind_of_ne h3.symm h2, ind_self_left h2]; simp
  · rintro ⟨h0, hsum, ⟨r, hr⟩, ⟨s, hs⟩⟩
    refine ⟨r, s, funext fun v => ?_⟩
    rw [comb_apply]
    by_cases g1 : v = a₁
    · rw [g1, ind_self_left h1, ind_of_ne h3 h1, hr]; simp
    by_cases g2 : v = b₁
    · rw [g2, ind_of_ne h3.symm h2, ind_self_left h2, hs]; simp
    by_cases g3 : v = c
    · rw [g3, ind_self_right h1, ind_self_right h2,
        show W c = -W a₁ - W b₁ by linear_combination hsum, hr, hs]
      simp only [mul_neg, mul_one, neg_smul, sub_eq_add_neg]
    rw [ind_of_ne g1 g3, ind_of_ne g2 g3, h0 v g1 g2 g3]; simp

/-- **Lemma 6.2**, disjoint anchor pairs. -/
theorem span_criterion_disjoint (hd : Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'})
    (W : V → ℂ) :
    W ∈ S.rowSpan ↔ (∀ v ∉ S.AP, W v = 0) ∧ W S.a + W S.a' = 0 ∧ W S.b + W S.b' = 0 ∧
      (∃ r : ℝ, W S.a = r • S.u0 0) ∧ ∃ r : ℝ, W S.b = r • S.u0 S.m := by
  rw [Finset.disjoint_left] at hd
  have g1 := hd (show S.a ∈ ({S.a, S.a'} : Finset V) by simp)
  have g2 := hd (show S.a' ∈ ({S.a, S.a'} : Finset V) by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at g1 g2
  rw [S.mem_rowSpan_iff, row0, rowm, disjoint_core S.a_ne S.b_ne g1.1 g1.2 g2.1 g2.2 W]
  have key : (∀ v, v ≠ S.a → v ≠ S.a' → v ≠ S.b → v ≠ S.b' → W v = 0) ↔
      ∀ v ∉ S.AP, W v = 0 := by
    simp only [S.mem_AP_iff, not_or]
    exact ⟨fun h v hv => h v hv.1 hv.2.1 hv.2.2.1 hv.2.2.2,
      fun h v k1 k2 k3 k4 => h v ⟨k1, k2, k3, k4⟩⟩
  rw [key]

/-- **Lemma 6.2**, a common anchor `c` (the paper names the anchors so that `a' = b' = c`; here
`a₁` and `b₁` are the other anchors of `s₀` and `sₘ`). -/
theorem span_criterion_common {c a₁ b₁ : V} (ha : ({S.a, S.a'} : Finset V) = {a₁, c})
    (hb : ({S.b, S.b'} : Finset V) = {b₁, c}) (W : V → ℂ) :
    W ∈ S.rowSpan ↔ (∀ v ∉ S.AP, W v = 0) ∧ W a₁ + W b₁ + W c = 0 ∧
      (∃ r : ℝ, W a₁ = r • S.u0 0) ∧ ∃ r : ℝ, W b₁ = r • S.u0 S.m := by
  have ha1c : a₁ ≠ c := by
    rcases pair_eq_cases S.a_ne ha with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · rw [← k1, ← k2]; exact S.a_ne
    · rw [← k1, ← k2]; exact S.a_ne.symm
  have hb1c : b₁ ≠ c := by
    rcases pair_eq_cases S.b_ne hb with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · rw [← k1, ← k2]; exact S.b_ne
    · rw [← k1, ← k2]; exact S.b_ne.symm
  have ha1b1 : a₁ ≠ b₁ := by
    intro h
    have := S.card_pairs_inter_le
    rw [ha, hb, h, Finset.inter_self, Finset.card_pair hb1c] at this
    omega
  obtain ⟨e₁, he₁, hi₁⟩ : ∃ e : ℝ, e * e = 1 ∧ ∀ v, ind S.a S.a' v = e * ind a₁ c v := by
    rcases pair_eq_cases S.a_ne ha with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact ⟨1, by norm_num, fun v => by rw [k1, k2, one_mul]⟩
    · exact ⟨-1, by norm_num, fun v => by rw [k1, k2, ind_swap]; ring⟩
  obtain ⟨e₂, he₂, hi₂⟩ : ∃ e : ℝ, e * e = 1 ∧ ∀ v, ind S.b S.b' v = e * ind b₁ c v := by
    rcases pair_eq_cases S.b_ne hb with ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact ⟨1, by norm_num, fun v => by rw [k1, k2, one_mul]⟩
    · exact ⟨-1, by norm_num, fun v => by rw [k1, k2, ind_swap]; ring⟩
  have key : W ∈ S.rowSpan ↔
      ∃ α β : ℝ, α • termRow (S.u0 0) a₁ c + β • termRow (S.u0 S.m) b₁ c = W := by
    rw [S.mem_rowSpan_iff]
    constructor
    · rintro ⟨α, β, h⟩
      refine ⟨α * e₁, β * e₂, funext fun v => ?_⟩
      rw [← h, comb_apply, S.rowComb_apply, hi₁, hi₂]
      simp only [mul_assoc]
    · rintro ⟨α, β, h⟩
      refine ⟨α * e₁, β * e₂, funext fun v => ?_⟩
      rw [← h, comb_apply, S.rowComb_apply, hi₁, hi₂,
        show α * e₁ * (e₁ * ind a₁ c v) = α * ind a₁ c v by
          linear_combination α * ind a₁ c v * he₁,
        show β * e₂ * (e₂ * ind b₁ c v) = β * ind b₁ c v by
          linear_combination β * ind b₁ c v * he₂]
  rw [key, common_core ha1c hb1c ha1b1 W]
  have hAP : ∀ v, v ∈ S.AP ↔ v = a₁ ∨ v = b₁ ∨ v = c := by
    intro v
    have e1 : (v = S.a ∨ v = S.a') ↔ (v = a₁ ∨ v = c) := by
      have := congrArg (v ∈ ·) ha
      simpa using this
    have e2 : (v = S.b ∨ v = S.b') ↔ (v = b₁ ∨ v = c) := by
      have := congrArg (v ∈ ·) hb
      simpa using this
    rw [S.mem_AP_iff]
    tauto
  have key2 : (∀ v, v ≠ a₁ → v ≠ b₁ → v ≠ c → W v = 0) ↔ ∀ v ∉ S.AP, W v = 0 := by
    simp only [hAP, not_or]
    exact ⟨fun h v hv => h v hv.1 hv.2.1 hv.2.2, fun h v k1 k2 k3 => h v ⟨k1, k2, k3⟩⟩
  rw [key2]

/-- For `W ∈ span(ρ₀, ρₘ)`, `W_a + W_{a'}` is a real multiple of `uₘ`. -/
theorem sum_a_of_mem {W : V → ℂ} (h : W ∈ S.rowSpan) :
    ∃ r : ℝ, W S.a + W S.a' = r • S.u0 S.m := by
  obtain ⟨α, β, rfl⟩ := (S.mem_rowSpan_iff W).1 h
  refine ⟨β * (ind S.b S.b' S.a + ind S.b S.b' S.a'), ?_⟩
  rw [S.rowComb_apply, S.rowComb_apply, ind_self_left S.a_ne, ind_self_right S.a_ne]
  simp only [Complex.real_smul]
  push_cast
  ring

/-- For `W ∈ span(ρ₀, ρₘ)`, `W_b + W_{b'}` is a real multiple of `u₀`. -/
theorem sum_b_of_mem {W : V → ℂ} (h : W ∈ S.rowSpan) :
    ∃ r : ℝ, W S.b + W S.b' = r • S.u0 0 := by
  obtain ⟨α, β, rfl⟩ := (S.mem_rowSpan_iff W).1 h
  refine ⟨α * (ind S.a S.a' S.b + ind S.a S.a' S.b'), ?_⟩
  rw [S.rowComb_apply, S.rowComb_apply, ind_self_left S.b_ne, ind_self_right S.b_ne]
  simp only [Complex.real_smul]
  push_cast
  ring

omit [Fintype V] in
theorem ind_sum_pair {a a' y z : V} (haa : a ≠ a') (hy : y ∈ ({a, a'} : Finset V))
    (hz : z ∉ ({a, a'} : Finset V)) : ind y z a + ind y z a' = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy hz
  rcases hy with rfl | rfl
  · simp [ind, haa.symm, Ne.symm hz.1, Ne.symm hz.2]
  · simp [ind, haa, Ne.symm hz.1, Ne.symm hz.2]

/-- **Lemma 6.2**, last assertion, for the terminal `s₀`: if `y` is an anchor of `s₀` and `z` is
not, then `u₀[y] - u₀[z] ∉ span(ρ₀, ρₘ)`. -/
theorem termRow_not_mem_rowSpan_zero {y z : V} (hy : y ∈ ({S.a, S.a'} : Finset V))
    (hz : z ∉ ({S.a, S.a'} : Finset V)) : termRow (S.u0 0) y z ∉ S.rowSpan := by
  intro h
  obtain ⟨r, hr⟩ := S.sum_a_of_mem h
  rw [termRow_apply, termRow_apply, ← add_smul, ind_sum_pair S.a_ne hy hz] at hr
  exact one_ne_zero (S.terminals_eq hr).1

/-- **Lemma 6.2**, last assertion, for the terminal `sₘ`. -/
theorem termRow_not_mem_rowSpan_last {y z : V} (hy : y ∈ ({S.b, S.b'} : Finset V))
    (hz : z ∉ ({S.b, S.b'} : Finset V)) : termRow (S.u0 S.m) y z ∉ S.rowSpan := by
  intro h
  obtain ⟨r, hr⟩ := S.sum_b_of_mem h
  rw [termRow_apply, termRow_apply, ← add_smul, ind_sum_pair S.b_ne hy hz] at hr
  exact one_ne_zero (S.terminals_eq hr.symm).2

/-- **Lemma 7.2** (radial loads). If `u_l[y] - u_l[z] ∈ span(ρ₀, ρₘ)` for anchors `y ≠ z`, then
`{y, z}` is the anchor pair of a terminal `t ∈ {s₀, sₘ}` and `u_l = ±u_t`. -/
theorem radial (l : ℕ) {y z : V} (hyz : y ≠ z) (h : termRow (S.u0 l) y z ∈ S.rowSpan) :
    (({y, z} : Finset V) = {S.a, S.a'} ∧ (S.u0 l = S.u0 0 ∨ S.u0 l = -S.u0 0)) ∨
      (({y, z} : Finset V) = {S.b, S.b'} ∧ (S.u0 l = S.u0 S.m ∨ S.u0 l = -S.u0 S.m)) := by
  obtain ⟨α, β, hW⟩ := (S.mem_rowSpan_iff _).1 h
  have hv : ∀ v, (α * ind S.a S.a' v) • S.u0 0 + (β * ind S.b S.b' v) • S.u0 S.m =
      ind y z v • S.u0 l := by
    intro v; rw [← S.rowComb_apply, hW, termRow_apply]
  have hu := S.u0_ne_zero l
  have hout : ∀ v, v ≠ y → v ≠ z → α * ind S.a S.a' v = 0 ∧ β * ind S.b S.b' v = 0 := by
    intro v k1 k2
    have := hv v
    rw [ind_of_ne k1 k2, zero_smul] at this
    exact S.terminals_linIndep this
  have hyv := hv y
  rw [ind_self_left hyz, one_smul] at hyv
  -- a real multiple of a unit vector of norm one
  have pm : ∀ (r : ℝ) (w : ℂ), ‖w‖ = 1 → r • w = S.u0 l → S.u0 l = w ∨ S.u0 l = -w := by
    intro r w hw hrw
    have hn : ‖r • w‖ = 1 := by rw [hrw, S.norm_u0]
    rw [norm_smul, hw, mul_one, Real.norm_eq_abs] at hn
    rcases abs_eq zero_le_one |>.1 hn with k | k
    · left; rw [← hrw, k, one_smul]
    · right; rw [← hrw, k, neg_one_smul]
  have pair_eq : ∀ {p p' : V}, p ≠ p' → (p = y ∨ p = z) → (p' = y ∨ p' = z) →
      ({y, z} : Finset V) = {p, p'} := by
    intro p p' hpp hp hp'
    rcases hp with hp | hp <;> rcases hp' with hp' | hp'
    · exact absurd (hp.trans hp'.symm) hpp
    · rw [hp, hp']
    · rw [hp, hp', Finset.pair_comm]
    · exact absurd (hp.trans hp'.symm) hpp
  by_cases hα : α = 0
  · have hβ : β ≠ 0 := by
      rintro rfl
      rw [hα] at hyv
      simp only [zero_mul, zero_smul, add_zero] at hyv
      exact hu hyv.symm
    right
    have hb : S.b = y ∨ S.b = z := by
      by_contra! hb'
      have := (hout S.b hb'.1 hb'.2).2
      rw [ind_self_left S.b_ne, mul_one] at this
      exact hβ this
    have hb' : S.b' = y ∨ S.b' = z := by
      by_contra! hb'
      have := (hout S.b' hb'.1 hb'.2).2
      rw [ind_self_right S.b_ne] at this
      exact hβ (by linarith)
    refine ⟨pair_eq S.b_ne hb hb', ?_⟩
    rw [hα, zero_mul, zero_smul, zero_add] at hyv
    exact pm _ _ (S.norm_u0 S.m) hyv
  by_cases hβ : β = 0
  · left
    have ha : S.a = y ∨ S.a = z := by
      by_contra! ha'
      have := (hout S.a ha'.1 ha'.2).1
      rw [ind_self_left S.a_ne, mul_one] at this
      exact hα this
    have ha' : S.a' = y ∨ S.a' = z := by
      by_contra! ha'
      have := (hout S.a' ha'.1 ha'.2).1
      rw [ind_self_right S.a_ne] at this
      exact hα (by linarith)
    refine ⟨pair_eq S.a_ne ha ha', ?_⟩
    rw [hβ, zero_mul, zero_smul, add_zero] at hyv
    exact pm _ _ (S.norm_u0 0) hyv
  exfalso
  have hsub : S.AP ⊆ {y, z} := by
    intro v hvAP
    by_contra hvyz
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hvyz
    obtain ⟨k1, k2⟩ := hout v hvyz.1 hvyz.2
    have k1' : ind S.a S.a' v = 0 := (mul_eq_zero.1 k1).resolve_left hα
    have k2' : ind S.b S.b' v = 0 := (mul_eq_zero.1 k2).resolve_left hβ
    rw [S.mem_AP_iff] at hvAP
    rcases hvAP with rfl | rfl | rfl | rfl
    · rw [ind_self_left S.a_ne] at k1'; norm_num at k1'
    · rw [ind_self_right S.a_ne] at k1'; norm_num at k1'
    · rw [ind_self_left S.b_ne] at k2'; norm_num at k2'
    · rw [ind_self_right S.b_ne] at k2'; norm_num at k2'
  have c1 := Finset.card_le_card hsub
  have c2 := S.three_le_card_AP
  have c3 : ({y, z} : Finset V).card ≤ 2 := Finset.card_le_two
  omega

/-- The span criterion in rotated form: `rot φ · w ∈ span(ρ₀(x), ρₘ(x))` iff `w ∈ rowSpan`. -/
theorem rotLoad_mem_span_iff (x : ι → ℝ) (w : V → ℂ) :
    S.rotLoad x w ∈ Submodule.span ℝ {termRow (S.u x 0) S.a S.a', termRow (S.u x S.m) S.b S.b'} ↔
      w ∈ S.rowSpan := by
  exact S.rot_mem_span_iff (x S.φ) w

/-- (C2) for the two anchors of `s₀`, derived from (C3) with the load `J u₀[a] - J u₀[a']`
(used in the proof of Theorem 7.1, sites against anchors). -/
theorem generic_exists_ne_zero : Generic (fun x => ∃ U ∈ S.K x, U S.a ≠ U S.a') := by
  have hw : ∀ v, v ∉ S.Ao → termRow (Complex.I * S.u0 0) S.a S.a' v = 0 := by
    intro v hv
    rw [termRow_apply, ind_of_ne (fun h => hv (by rw [h]; exact S.a_mem_Ao)) (fun h => hv (by rw [h]; exact S.a'_mem_Ao)),
      zero_smul]
  have hspan : termRow (Complex.I * S.u0 0) S.a S.a' ∉ S.rowSpan := by
    intro h
    obtain ⟨α, β, hW⟩ := (S.mem_rowSpan_iff _).1 h
    obtain ⟨v, hv, hvb⟩ := S.exists_zero_not_last
    have hval := congrFun hW v
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv hvb
    rw [S.rowComb_apply, termRow_apply, ind_of_ne hvb.1 hvb.2, mul_zero, zero_smul,
      add_zero] at hval
    have hi : ind S.a S.a' v ≠ 0 := by
      rcases hv with rfl | rfl
      · rw [ind_self_left S.a_ne]; norm_num
      · rw [ind_self_right S.a_ne]; norm_num
    have hi' : ((ind S.a S.a' v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hi
    simp only [Complex.real_smul] at hval
    have hαI : (α : ℂ) = Complex.I := by
      apply mul_left_cancel₀ (mul_ne_zero hi' (S.u0_ne_zero 0))
      push_cast at hval
      linear_combination hval
    have := congrArg Complex.im hαI
    simp at this
  refine (S.locality _ hw hspan).mono fun x hx => ?_
  unfold VanishesOn at hx
  push_neg at hx
  obtain ⟨U, hU, hne⟩ := hx
  refine ⟨U, hU, fun heq => hne ?_⟩
  rw [pairing_mul_termRow _ _ S.a_mem_Ao S.a'_mem_Ao, heq, sub_self, inner_zero_right]

/-- (C2) for the two anchors of `sₘ`. -/
theorem generic_exists_ne_last : Generic (fun x => ∃ U ∈ S.K x, U S.b ≠ U S.b') := by
  have hw : ∀ v, v ∉ S.Ao → termRow (Complex.I * S.u0 S.m) S.b S.b' v = 0 := by
    intro v hv
    rw [termRow_apply, ind_of_ne (fun h => hv (by rw [h]; exact S.b_mem_Ao)) (fun h => hv (by rw [h]; exact S.b'_mem_Ao)),
      zero_smul]
  have hspan : termRow (Complex.I * S.u0 S.m) S.b S.b' ∉ S.rowSpan := by
    intro h
    obtain ⟨α, β, hW⟩ := (S.mem_rowSpan_iff _).1 h
    obtain ⟨v, hv, hva⟩ := S.exists_last_not_zero
    have hval := congrFun hW v
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv hva
    rw [S.rowComb_apply, termRow_apply, ind_of_ne hva.1 hva.2, mul_zero, zero_smul,
      zero_add] at hval
    have hi : ind S.b S.b' v ≠ 0 := by
      rcases hv with rfl | rfl
      · rw [ind_self_left S.b_ne]; norm_num
      · rw [ind_self_right S.b_ne]; norm_num
    have hi' : ((ind S.b S.b' v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hi
    simp only [Complex.real_smul] at hval
    have hβI : (β : ℂ) = Complex.I := by
      apply mul_left_cancel₀ (mul_ne_zero hi' (S.u0_ne_zero S.m))
      push_cast at hval
      linear_combination hval
    have := congrArg Complex.im hβI
    simp at this
  refine (S.locality _ hw hspan).mono fun x hx => ?_
  unfold VanishesOn at hx
  push_neg at hx
  obtain ⟨U, hU, hne⟩ := hx
  refine ⟨U, hU, fun heq => hne ?_⟩
  rw [pairing_mul_termRow _ _ S.b_mem_Ao S.b'_mem_Ao, heq, sub_self, inner_zero_right]

/-- (C4) for the terminal `s₀`, derived from (C3) and `termRow_not_mem_rowSpan_zero`. -/
theorem generic_C4_zero {y z : V} (hy : y ∈ ({S.a, S.a'} : Finset V)) (hz : z ∈ S.Ao)
    (hz' : z ∉ ({S.a, S.a'} : Finset V)) :
    Generic (fun x => ∃ U ∈ S.K x, ⟪S.u x 0, U y - U z⟫_ℝ ≠ 0) := by
  have hyA : y ∈ S.Ao := S.pair0_subset_Ao hy
  have hw : ∀ v, v ∉ S.Ao → termRow (S.u0 0) y z v = 0 := by
    intro v hv
    rw [termRow_apply, ind_of_ne (fun h => hv (by rw [h]; exact hyA)) (fun h => hv (by rw [h]; exact hz)), zero_smul]
  refine (S.locality _ hw (S.termRow_not_mem_rowSpan_zero hy hz')).mono fun x hx => ?_
  unfold VanishesOn at hx
  push_neg at hx
  obtain ⟨U, hU, hne⟩ := hx
  refine ⟨U, hU, ?_⟩
  rw [pairing_mul_termRow _ _ hyA hz] at hne
  exact hne

/-- (C4) for the terminal `sₘ`. -/
theorem generic_C4_last {y z : V} (hy : y ∈ ({S.b, S.b'} : Finset V)) (hz : z ∈ S.Ao)
    (hz' : z ∉ ({S.b, S.b'} : Finset V)) :
    Generic (fun x => ∃ U ∈ S.K x, ⟪S.u x S.m, U y - U z⟫_ℝ ≠ 0) := by
  have hyA : y ∈ S.Ao := S.pairm_subset_Ao hy
  have hw : ∀ v, v ∉ S.Ao → termRow (S.u0 S.m) y z v = 0 := by
    intro v hv
    rw [termRow_apply, ind_of_ne (fun h => hv (by rw [h]; exact hyA)) (fun h => hv (by rw [h]; exact hz)), zero_smul]
  refine (S.locality _ hw (S.termRow_not_mem_rowSpan_last hy hz')).mono fun x hx => ?_
  unfold VanishesOn at hx
  push_neg at hx
  obtain ⟨U, hU, hne⟩ := hx
  refine ⟨U, hU, ?_⟩
  rw [pairing_mul_termRow _ _ hyA hz] at hne
  exact hne

/-- (C3) combined with (C1): a load at phase `0`, supported on `A°` and outside
`span(ρ₀, ρₘ)`, is non-zero on the anchor velocities of some flex, for generic parameters. -/
theorem generic_exists_flex_pairing_ne {w : V → ℂ} (hw : ∀ v, v ∉ S.Ao → w v = 0)
    (hspan : w ∉ S.rowSpan) :
    Generic (fun x => ∃ q ∈ flexSpace G (S.p0 x), pairing S.Ao (S.rotLoad x w) q ≠ 0) := by
  refine ((S.locality w hw hspan).and S.extend).mono fun x hx => ?_
  obtain ⟨hx, hext⟩ := hx
  unfold VanishesOn at hx
  push_neg at hx
  obtain ⟨U, hU, hne⟩ := hx
  obtain ⟨q, hq, hqU, -⟩ := hext U hU 0
  refine ⟨q, hq, ?_⟩
  rw [pairing_congr_right _ _ hqU]
  exact hne

end DenseSetting

end FaithfulUnitDistance
