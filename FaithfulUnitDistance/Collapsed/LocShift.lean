module

public import FaithfulUnitDistance.Collapsed.LocBasic

@[expose] public section

/-!
# Shifts of mates, the pair graph, and reflection of walks (Lemma 3.13 of the paper)

For mates `e, f` the direction `u_f` is `±ω u_e` (the shift `δ(e, f)` is `+60°`, `IsPosShift`)
or `±ω̄ u_e` (shift `-60°`, `IsNegShift`); exactly one of these holds (`shift_dichotomy`,
`not_pos_and_neg`). Reflecting the walk of a component exchanges the two (`pos_reflect`).

Facts on the pair graph `Π` (`PiEdge`) and on twin diamonds: the four symmetric relabellings and
the paper's observation that the terminals of a path component occur in the role of mates in at
most one twin diamond (`IsTwinDiamond.unique`, `twin_comp_unique`).

**Lemma 3.13** (`exists_compatible_reflect'`): we reflect, for every twin diamond violating (14),
the walk of the one of its two components that comes first in a fixed linear order of the
components.
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped ComplexConjugate

/-! ## The rotation `ω` -/

theorem loc_omega_re : ω.re = 1 / 2 := by
  unfold ω; rw [Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three]

theorem loc_omega_im : ω.im = Real.sqrt 3 / 2 := by
  unfold ω; rw [Complex.exp_ofReal_mul_I_im, Real.sin_pi_div_three]

theorem norm_omega : ‖ω‖ = 1 := by unfold ω; exact Complex.norm_exp_ofReal_mul_I _

theorem omega_mul_conj : ω * conj ω = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_omega]; simp

theorem conj_mul_omega : conj ω * ω = 1 := by rw [mul_comm, omega_mul_conj]

theorem omega_sq : ω ^ 2 = -conj ω := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [pow_two]
  apply Complex.ext
  · simp only [Complex.mul_re, loc_omega_re, loc_omega_im, Complex.neg_re, Complex.conj_re]
    linear_combination (-1 / 4) * h3
  · simp only [Complex.mul_im, loc_omega_re, loc_omega_im, Complex.neg_im, Complex.conj_im]
    ring

theorem omega_pow_three : ω ^ 3 = -1 := by
  rw [pow_succ, omega_sq]
  linear_combination (-1 : ℂ) * conj_mul_omega

theorem omega_pow_four : ω ^ 4 = -ω := by
  rw [pow_succ, omega_pow_three]; ring

theorem omega_pow_five : ω ^ 5 = conj ω := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, pow_add, omega_pow_three, omega_sq]; ring

theorem omega_pow_six : ω ^ 6 = 1 := by
  rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add, omega_pow_three]; ring

theorem omega_sub_conj_ne_zero : ω - conj ω ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, loc_omega_im, Complex.zero_im] at this
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  linarith

theorem omega_add_conj_ne_zero : ω + conj ω ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp only [Complex.add_re, Complex.conj_re, loc_omega_re, Complex.zero_re] at this
  norm_num at this

theorem omega_ne_zero : ω ≠ 0 := fun h => by simpa [h] using norm_omega

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-! ## Walks and shifts -/

/-- Along a walk in `G - A` the base direction is multiplied by a power of `ω`. -/
theorem HexWalk.exists_pow_of_reachable (W : HexWalk G A) {s s' : V}
    (h : (forestGraph G A).Reachable s s') : ∃ n : ℕ, W.u s' = W.u s * ω ^ n := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact ⟨0, by simp⟩
  | cons hadj _ ih =>
    obtain ⟨n, hn⟩ := ih
    rcases W.step _ _ hadj with h1 | h1
    · exact ⟨n + 1, by rw [hn, h1, pow_succ']; ring⟩
    · exact ⟨n + 5, by rw [hn, h1, ← omega_pow_five, pow_add]; ring⟩

/-- The shift from `e` to `f` is `-60°`. -/
def IsNegShift (u : V → ℂ) (e f : V) : Prop := u f = conj ω * u e ∨ u f = -(conj ω * u e)

/-- For mates the shift is `+60°` or `-60°`. -/
theorem shift_dichotomy (W : HexWalk G A) (hW : W.Nonparallel) {e f : V}
    (h : AreMates G A e f) : IsPosShift W.u e f ∨ IsNegShift W.u e f := by
  obtain ⟨n, hn⟩ := W.exists_pow_of_reachable (SimpleGraph.ConnectedComponent.eq.1 h.2.2.2)
  obtain ⟨m, hm, hmlt⟩ : ∃ m, ω ^ n = ω ^ m ∧ m < 6 := by
    refine ⟨n % 6, ?_, Nat.mod_lt _ (by norm_num)⟩
    conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, omega_pow_six, one_pow, one_mul]
  rw [hm] at hn
  obtain ⟨hne1, hne2⟩ := hW e f h
  interval_cases m
  · exact absurd (by simpa using hn) hne1
  · left; left; rw [hn, pow_one, mul_comm]
  · right; right; rw [hn, omega_sq]; ring
  · exact absurd (by rw [hn, omega_pow_three]; ring) hne2
  · left; right; rw [hn, omega_pow_four]; ring
  · right; left; rw [hn, omega_pow_five, mul_comm]

/-- The two shifts exclude each other. -/
theorem not_pos_and_neg {u : V → ℂ} {e f : V} (hu : u e ≠ 0) :
    ¬ (IsPosShift u e f ∧ IsNegShift u e f) := by
  rintro ⟨h1 | h1, h2 | h2⟩
  · exact mul_ne_zero omega_sub_conj_ne_zero hu (by linear_combination h1.symm.trans h2)
  · exact mul_ne_zero omega_add_conj_ne_zero hu (by linear_combination h1.symm.trans h2)
  · exact mul_ne_zero omega_add_conj_ne_zero hu (by linear_combination -(h1.symm.trans h2))
  · exact mul_ne_zero omega_sub_conj_ne_zero hu (by linear_combination -(h1.symm.trans h2))

theorem HexWalk.loc_u_ne_zero (W : HexWalk G A) {s : V} (hs : s ∉ A) : W.u s ≠ 0 := by
  intro h
  have := W.norm_u s hs
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- For mates: the shift is `-60°` iff it is not `+60°`. -/
theorem neg_iff_not_pos (W : HexWalk G A) (hW : W.Nonparallel) {e f : V}
    (h : AreMates G A e f) : IsNegShift W.u e f ↔ ¬ IsPosShift W.u e f := by
  constructor
  · exact fun hn hp => not_pos_and_neg (W.loc_u_ne_zero h.1.1) ⟨hp, hn⟩
  · intro hp
    exact (shift_dichotomy W hW h).resolve_left hp

/-- `δ(f, e) = -δ(e, f)`. -/
theorem pos_swap {u : V → ℂ} {e f : V} : IsPosShift u f e ↔ IsNegShift u e f := by
  constructor
  · rintro (h | h)
    · left; rw [h, ← mul_assoc, conj_mul_omega, one_mul]
    · right; rw [h]; linear_combination (-(u f)) * conj_mul_omega
  · rintro (h | h)
    · left; rw [h, ← mul_assoc, omega_mul_conj, one_mul]
    · right; rw [h]; linear_combination (-(u e)) * omega_mul_conj

theorem HexWalk.reflect_u (W : HexWalk G A) (r : (forestGraph G A).ConnectedComponent → Bool)
    (s : V) : (W.reflect r).u s = if r (comp G A s) then conj (W.u s) else W.u s := rfl

/-- Reflection reverses the shift. -/
theorem pos_reflect (W : HexWalk G A) (r : (forestGraph G A).ConnectedComponent → Bool)
    {e f : V} (hc : comp G A e = comp G A f) :
    IsPosShift (W.reflect r).u e f ↔
      if r (comp G A e) then IsNegShift W.u e f else IsPosShift W.u e f := by
  unfold IsPosShift IsNegShift
  rw [W.reflect_u, W.reflect_u, ← hc]
  split_ifs
  · constructor
    · rintro (h | h)
      · left; simpa using congrArg conj h
      · right; simpa using congrArg conj h
    · rintro (h | h)
      · left; simpa using congrArg conj h
      · right; simpa using congrArg conj h
  · exact Iff.rfl

/-! ## The pair graph -/

theorem PiEdge.symm {t a b : V} (h : PiEdge G A t a b) : PiEdge G A t b a :=
  ⟨h.1, h.2.1.symm, by rw [h.2.2, Finset.pair_comm]⟩

theorem PiEdge.mem_left {t a b : V} (h : PiEdge G A t a b) : a ∈ N G A t := by
  rw [h.2.2]; exact Finset.mem_insert_self _ _

theorem PiEdge.mem_right {t a b : V} (h : PiEdge G A t a b) : b ∈ N G A t := by
  rw [h.2.2]; simp

theorem loc_mem_N_iff {t a : V} : a ∈ N G A t ↔ G.Adj t a ∧ a ∈ A := by
  unfold N; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]

theorem PiEdge.adj_left {t a b : V} (h : PiEdge G A t a b) : G.Adj a t :=
  (loc_mem_N_iff.1 h.mem_left).1.symm

theorem PiEdge.adj_right {t a b : V} (h : PiEdge G A t a b) : G.Adj b t :=
  (loc_mem_N_iff.1 h.mem_right).1.symm

/-- `Π` is simple. -/
theorem PiEdge.unique (hG : IsCubicGirthFive G) {t t' a b : V} (h : PiEdge G A t a b)
    (h' : PiEdge G A t' a b) : t = t' :=
  hG.common_neighbour_unique h.2.1 h.adj_left h.adj_right h'.adj_left h'.adj_right

theorem PiEdge.ne_of_mem {t t' a b c : V} (h : PiEdge G A t a b) (hc : c ∈ N G A t')
    (hca : c ≠ a) (hcb : c ≠ b) : t ≠ t' := by
  rintro rfl
  rw [h.2.2] at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with hc | hc
  · exact hca hc
  · exact hcb hc

theorem loc_pair_eq_cases {a b c d : V} (h : ({a, b} : Finset V) = {c, d}) (hab : a ≠ b) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have ha : a ∈ ({c, d} : Finset V) := h ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ ({c, d} : Finset V) := h ▸ (by simp)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with ha | ha
  · left; refine ⟨ha, ?_⟩
    rcases hb with hb | hb
    · exact absurd (ha.trans hb.symm) hab
    · exact hb
  · right; refine ⟨ha, ?_⟩
    rcases hb with hb | hb
    · exact hb
    · exact absurd (ha.trans hb.symm) hab

/-- A vertex of a cubic graph adjacent to three distinct vertices has no other neighbour. -/
theorem eq_of_adj_of_three (hG : IsCubicGirthFive G) {y a b c w : V} (ha : G.Adj y a)
    (hb : G.Adj y b) (hc : G.Adj y c) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hw : G.Adj y w) : w = a ∨ w = b ∨ w = c := by
  have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset y := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [SimpleGraph.mem_neighborFinset]
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard : (G.neighborFinset y).card ≤ ({a, b, c} : Finset V).card := Eq.le (by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hG.cubic y,
      Finset.card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩])
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hw' : w ∈ G.neighborFinset y := by rw [SimpleGraph.mem_neighborFinset]; exact hw
  rw [← heq] at hw'
  simpa using hw'

theorem unique_mate (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) {t a b : V}
    (h1 : AreMates G A t a) (h2 : AreMates G A t b) : a = b :=
  (existsUnique_mate hG hA h1.1).unique h1 h2

/-! ## Twin diamonds -/

theorem IsTwinDiamond.swap_yz {u v y z e e' f f' : V}
    (h : IsTwinDiamond G A u v y z e e' f f') : IsTwinDiamond G A u v z y e' e f' f where
  anchors := ⟨h.anchors.1, h.anchors.2.1, h.anchors.2.2.2, h.anchors.2.2.1⟩
  distinct := ⟨h.distinct.1, h.distinct.2.2.1, h.distinct.2.1, h.distinct.2.2.2.2.1,
    h.distinct.2.2.2.1, h.distinct.2.2.2.2.2.symm⟩
  he := h.he'
  he' := h.he
  hff' := by
    rcases h.hff' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr ⟨h2, h1⟩
  mates := ⟨h.mates.2, h.mates.1⟩
  hyz := by obtain ⟨t, ht⟩ := h.hyz; exact ⟨t, ht.symm⟩
  huv := h.huv

theorem IsTwinDiamond.swap_uv {u v y z e e' f f' : V}
    (h : IsTwinDiamond G A u v y z e e' f f') :
    IsTwinDiamond G A v u y z f f' e e' ∨ IsTwinDiamond G A v u z y f f' e e' := by
  obtain ⟨⟨hu, hv, hy, hz⟩, ⟨huv, huy, huz, hvy, hvz, hyz⟩, he, he', hff', ⟨hm, hm'⟩,
    ⟨t, ht⟩, hnuv⟩ := h
  have hnvu : ¬ ∃ t, PiEdge G A t v u := fun ⟨t, ht⟩ => hnuv ⟨t, ht.symm⟩
  rcases hff' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨⟨hv, hu, hy, hz⟩, ⟨huv.symm, hvy, hvz, huy, huz, hyz⟩, h1, h2,
      Or.inl ⟨he, he'⟩, ⟨hm.symm, hm'.symm⟩, ⟨t, ht⟩, hnvu⟩
  · exact Or.inr ⟨⟨hv, hu, hz, hy⟩, ⟨huv.symm, hvz, hvy, huz, huy, hyz.symm⟩, h1, h2,
      Or.inr ⟨he, he'⟩, ⟨hm.symm, hm'.symm⟩, ⟨t, ht.symm⟩, hnvu⟩

/-- Two twin diamonds in which the same terminal `e` plays the role of `e` agree. -/
theorem IsTwinDiamond.unique (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A)
    {u v y z e e' f f' u₂ v₂ y₂ z₂ e₂' f₂ f₂' : V}
    (h₁ : IsTwinDiamond G A u v y z e e' f f') (h₂ : IsTwinDiamond G A u₂ v₂ y₂ z₂ e e₂' f₂ f₂') :
    f₂ = f ∧ e₂' = e' ∧ f₂' = f' := by
  obtain ⟨⟨hu, hv, hy, hz⟩, ⟨huv, huy, huz, hvy, hvz, hyz⟩, he, he', hff', ⟨hm, hm'⟩,
    ⟨t₁, ht₁⟩, hnuv⟩ := h₁
  obtain ⟨⟨hu₂, hv₂, hy₂, hz₂⟩, ⟨huv₂, huy₂, huz₂, hvy₂, hvz₂, hyz₂⟩, he₂, he₂', hff₂',
    ⟨hm₂, hm₂'⟩, ⟨t₂, ht₂⟩, hnuv₂⟩ := h₂
  have hf : f₂ = f := unique_mate hG hA hm₂ hm
  rw [hf] at hff₂'
  obtain ⟨w, hw, hfw⟩ : ∃ w, (w = y ∨ w = z) ∧ PiEdge G A f v w := by
    rcases hff' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨y, Or.inl rfl, h1⟩
    · exact ⟨z, Or.inr rfl, h1⟩
  obtain ⟨g, hg⟩ : ∃ g, PiEdge G A g v y := by
    rcases hff' with ⟨h1, _⟩ | ⟨_, h1⟩
    · exact ⟨f, h1⟩
    · exact ⟨f', h1⟩
  obtain ⟨w₂, hw₂, hfw₂⟩ : ∃ w₂, (w₂ = y₂ ∨ w₂ = z₂) ∧ PiEdge G A f v₂ w₂ := by
    rcases hff₂' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact ⟨y₂, Or.inl rfl, h1⟩
    · exact ⟨z₂, Or.inr rfl, h1⟩
  have hNe : ({u, y} : Finset V) = {u₂, y₂} := he.2.2.symm.trans he₂.2.2
  have hNf : ({v, w} : Finset V) = {v₂, w₂} := hfw.2.2.symm.trans hfw₂.2.2
  rcases loc_pair_eq_cases hNe huy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · -- `u = u₂`, `y = y₂`
    have hvv : v = v₂ := by
      rcases loc_pair_eq_cases hNf hfw.2.1 with ⟨h3, _⟩ | ⟨h3, h4⟩
      · exact h3
      · exfalso
        have hv₂z : v₂ = z := by
          rcases hw with h5 | h5
          · exact absurd (h4.symm.trans (h5.trans h2)) hvy₂
          · exact h4.symm.trans h5
        exact hnuv₂ ⟨e', by rw [← h1, hv₂z]; exact he'⟩
    have hz₂ : z₂ = z := by
      have hyt₂ : G.Adj y t₂ := by rw [h2]; exact ht₂.adj_left
      have heg : e ≠ g := he.ne_of_mem hg.mem_left (Ne.symm huv) hvy
      have het : e ≠ t₁ := he.ne_of_mem ht₁.mem_right (Ne.symm huz) (Ne.symm hyz)
      have hgt : g ≠ t₁ := hg.ne_of_mem ht₁.mem_right (Ne.symm hvz) (Ne.symm hyz)
      have hz₂N : z₂ ∈ N G A t₂ := ht₂.mem_right
      rcases eq_of_adj_of_three hG he.adj_right hg.adj_right ht₁.adj_left heg het hgt hyt₂ with
        h5 | h5 | h5
      · rw [h5, he.2.2] at hz₂N
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz₂N
        rcases hz₂N with h6 | h6
        · exact absurd (h6.trans h1) huz₂.symm
        · exact absurd (h6.trans h2) hyz₂.symm
      · rw [h5, hg.2.2] at hz₂N
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz₂N
        rcases hz₂N with h6 | h6
        · exact absurd (h6.trans hvv) hvz₂.symm
        · exact absurd (h6.trans h2) hyz₂.symm
      · rw [h5, ht₁.2.2] at hz₂N
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz₂N
        rcases hz₂N with h6 | h6
        · exact absurd (h6.trans h2) hyz₂.symm
        · exact h6
    have he' : e₂' = e' := by
      have : PiEdge G A e₂' u z := by rw [h1, ← hz₂]; exact he₂'
      exact PiEdge.unique hG this he'
    refine ⟨hf, he', ?_⟩
    rw [he'] at hm₂'
    exact unique_mate hG hA hm₂' hm'
  · -- `u = y₂`, `y = u₂`: impossible
    exfalso
    have huf : u ∉ N G A f := by
      rw [hfw.2.2]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨huv, ?_⟩
      rcases hw with h5 | h5
      · rw [h5]; exact huy
      · rw [h5]; exact huz
    have hw₂z : w₂ = z₂ := by
      rcases hw₂ with h5 | h5
      · exfalso
        apply huf
        rw [hfw₂.2.2, h5, ← h1]
        simp
      · exact h5
    rcases loc_pair_eq_cases hNf hfw.2.1 with ⟨h3, _⟩ | ⟨h3, _⟩
    · apply hnuv₂
      exact ⟨g, by rw [← h2, ← h3]; exact hg.symm⟩
    · apply hnuv
      exact ⟨t₂, by rw [h1, h3, hw₂z]; exact ht₂⟩

/-- In a twin diamond, `e` and `e'` lie in different components. -/
theorem IsTwinDiamond.comp_ne (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A)
    {u v y z e e' f f' : V} (h : IsTwinDiamond G A u v y z e e' f f') :
    comp G A e ≠ comp G A e' := by
  intro hc
  have hee' : e ≠ e' := h.he.ne_of_mem h.he'.mem_right h.distinct.2.2.1.symm
    h.distinct.2.2.2.2.2.symm
  have hm : AreMates G A e e' := ⟨h.he.1, h.he'.1, hee', hc⟩
  have hfe : e' = f := unique_mate hG hA hm h.mates.1
  have hvf : v ∈ N G A f := by
    rcases h.hff' with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h1.mem_left
    · exact h1.mem_left
  rw [← hfe, h.he'.2.2] at hvf
  simp only [Finset.mem_insert, Finset.mem_singleton] at hvf
  rcases hvf with h1 | h1
  · exact h.distinct.1 h1.symm
  · exact h.distinct.2.2.2.2.1 h1

/-- The terminals of a path component occur in the role of mates in at most one twin diamond:
if the `e`-terminals of two twin diamonds lie in one component, so do their `e'`-terminals, and
the conditions (14) of the two diamonds are equivalent. -/
theorem twin_comp_unique (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {ua va ya za ea ea' fa fa' ub vb yb zb eb eb' fb fb' : V}
    (ha : IsTwinDiamond G A ua va ya za ea ea' fa fa')
    (hb : IsTwinDiamond G A ub vb yb zb eb eb' fb fb') (hc : comp G A ea = comp G A eb) :
    comp G A ea' = comp G A eb' ∧
      ((IsPosShift W.u ea fa ↔ IsPosShift W.u ea' fa') ↔
        (IsPosShift W.u eb fb ↔ IsPosShift W.u eb' fb')) := by
  by_cases hee : ea = eb
  · subst hee
    obtain ⟨h1, h2, h3⟩ := ha.unique hG hA hb
    subst h1; subst h2; subst h3
    exact ⟨rfl, Iff.rfl⟩
  · have hm : AreMates G A ea eb := ⟨ha.he.1, hb.he.1, hee, hc⟩
    have hebf : eb = fa := unique_mate hG hA hm ha.mates.1
    have hfbe : fb = ea := by
      have h1 : AreMates G A fa fb := hebf ▸ hb.mates.1
      exact unique_mate hG hA h1 ha.mates.1.symm
    -- relabel `hb` by exchanging `u` and `v`
    have key : ∀ {y' z' : V}, IsTwinDiamond G A vb ub y' z' fb fb' eb eb' →
        comp G A ea' = comp G A eb' ∧
          ((IsPosShift W.u ea fa ↔ IsPosShift W.u ea' fa') ↔
            (IsPosShift W.u eb fb ↔ IsPosShift W.u eb' fb')) := by
      intro y' z' hb'
      rw [hfbe] at hb'
      obtain ⟨h1, h2, h3⟩ := ha.unique hG hA hb'
      -- `h1 : eb = fa`, `h2 : fb' = ea'`, `h3 : eb' = fa'`
      refine ⟨?_, ?_⟩
      · rw [h3]; exact ha.mates.2.2.2.2
      · rw [h1, h2, h3, hfbe, pos_swap (e := ea) (f := fa), pos_swap (e := ea') (f := fa'),
          neg_iff_not_pos W hW ha.mates.1, neg_iff_not_pos W hW ha.mates.2]
        exact not_iff_not.symm
    rcases hb.swap_uv with hb' | hb'
    · exact key hb'
    · exact key hb'

/-! ## Lemma 3.13 -/

/-- **Lemma 3.13.** Every choice of hexagon walks satisfying (4) becomes compatible after some
of the walks are reflected. -/
theorem exists_compatible_reflect' (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (W : HexWalk G A) (hW : W.Nonparallel) : ∃ r, (W.reflect r).Compatible := by
  classical
  have hA' : IsAnchorSet G A := hA.1
  let eo := Fintype.equivFin (forestGraph G A).ConnectedComponent
  let o : (forestGraph G A).ConnectedComponent → ℕ := fun C => (eo C : ℕ)
  have ho : Function.Injective o := fun C D h => eo.injective (Fin.ext h)
  let r : (forestGraph G A).ConnectedComponent → Bool := fun C =>
    decide (∃ u v y z e e' f f', IsTwinDiamond G A u v y z e e' f f' ∧ comp G A e = C ∧
      (IsPosShift W.u e f ↔ IsPosShift W.u e' f') ∧ o C < o (comp G A e'))
  refine ⟨r, ?_, ?_⟩
  · -- (4) is preserved by reflections
    intro t t' htt'
    rw [W.reflect_u, W.reflect_u, ← htt'.2.2.2]
    split_ifs
    · refine ⟨fun h => (hW t t' htt').1 ?_, fun h => (hW t t' htt').2 ?_⟩
      · simpa using congrArg conj h
      · simpa using congrArg conj h
    · exact hW t t' htt'
  · have main : ∀ {u v y z e e' f f' : V}, IsTwinDiamond G A u v y z e e' f f' →
        o (comp G A e) < o (comp G A e') →
        (IsPosShift (W.reflect r).u e f ↔ ¬ IsPosShift (W.reflect r).u e' f') := by
      intro u v y z e e' f f' hτ hlt
      have hrD : r (comp G A e') = false := by
        simp only [r, decide_eq_false_iff_not]
        rintro ⟨u₂, v₂, y₂, z₂, e₂, e₂', f₂, f₂', hτ₂, hc₂, -, hlt₂⟩
        have h := (twin_comp_unique hG hA' W hW hτ₂ hτ.swap_yz hc₂).1
        rw [h] at hlt₂
        exact absurd hlt (lt_asymm hlt₂)
      have hrC : r (comp G A e) = true ↔ (IsPosShift W.u e f ↔ IsPosShift W.u e' f') := by
        simp only [r, decide_eq_true_eq]
        constructor
        · rintro ⟨u₂, v₂, y₂, z₂, e₂, e₂', f₂, f₂', hτ₂, hc₂, hbad, -⟩
          exact (twin_comp_unique hG hA' W hW hτ₂ hτ hc₂).2.1 hbad
        · intro hbad
          exact ⟨u, v, y, z, e, e', f, f', hτ, rfl, hbad, hlt⟩
      rw [pos_reflect W r hτ.mates.1.2.2.2, pos_reflect W r hτ.mates.2.2.2.2,
        if_neg (show ¬ (r (comp G A e') = true) by rw [hrD]; decide)]
      by_cases hbad : IsPosShift W.u e f ↔ IsPosShift W.u e' f'
      · rw [if_pos (hrC.2 hbad), neg_iff_not_pos W hW hτ.mates.1]
        exact not_congr hbad
      · have : r (comp G A e) ≠ true := fun h => hbad (hrC.1 h)
        rw [if_neg this]
        exact ⟨fun h h' => hbad ⟨fun _ => h', fun _ => h⟩, fun h => by
          by_contra hp
          exact hbad ⟨fun hp' => absurd hp' hp, fun hq => absurd hq h⟩⟩
    intro u v y z e e' f f' hτ
    rcases lt_trichotomy (o (comp G A e)) (o (comp G A e')) with hlt | heq | hgt
    · exact main hτ hlt
    · exact absurd (ho heq) (hτ.comp_ne hG hA')
    · have := main hτ.swap_yz hgt
      exact ⟨fun h hp' => (this.1 hp') h, fun h => by
        by_contra hp
        exact h (this.2 hp)⟩

end FaithfulUnitDistance
