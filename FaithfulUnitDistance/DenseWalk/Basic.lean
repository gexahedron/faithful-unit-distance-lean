module

public import FaithfulUnitDistance.DenseWalk.Setting

@[expose] public section

/-!
# The dense walk and the path `P` (Definition 6.1, (23), (24), (39), Section 7.1)

Facts about the walk, about the anchors of `P` (girth conditions), about flexes along `P`
(equations (5), (6) and (27) restricted to `P`) and the existence of motions (Section 6.4).

## Lean route

* The walk. `walkVec_eq_rot`: a hexagon walk with signs `±1` is `rot ((Σ_{k<l} σ_k) · 60°)`;
  with `sum_denseSign` this gives the total rotation `u0_last`. (23) (`terminals_linIndep`) is
  proved by dividing by `u₀` and taking imaginary parts: the total rotation is `k · 60°` with
  `3 ∤ k` (`k = ±m`, `3 ∤ m`, or `k = ±(2 - m)`, `3 ∣ m`), so its sine does not vanish.
* The path. The neighbours of a site `s_l` are counted with `card_N_add_degree`
  (`|N_{s_l}| + deg_{G-A} s_l = 3`): `|N_{s_l}| = 2` at the terminals and `1` at inner sites
  (`card_N_s`), so the forest neighbours of `s_l` are exactly its neighbours on `P` (`adj_s_iff`).
  (24) uses only the cases `l' - l ∈ {1, 2}`: a triangle, or two common neighbours of `s_l` and
  `s_{l+2}` (the paper's cycle of length `l' - l + 2`).
* Own positions (Section 7.1). The paper counts "at most two neighbours besides the terminal" for
  each anchor in `A_P`. In Lean: the inner positions occupied by `y` inject (via `s`) into the
  neighbours of `y` other than a set `E` of terminals adjacent to `y` (`card_fiber_add_le`), so
  there are at most two of them for `y ∈ A_P` and at most one for a common anchor; then sum over
  `A_P` (`|A_P| ≤ 4`, and `|A_P| ≤ 3` when the pairs meet).
* Flexes. (27) is `edge_identity_ω` / `edge_identity_conj` of `Collapsed.Flexes` at `d = u_l`;
  (5) and (6) are the edge conditions of the flex at the edges `s_l y` and `s_l s_{l+1}`, using
  `p₀(s_l) = u_l` and `p₀(y) = 0` for `y ∈ A°`.
* Motions. `exists_motion`: the load `ξ = v[y]` satisfies the hypothesis of (C5)
  (`LoadExtAt`) because `v ∈ V_y`, so `0 + ξ ∈ K`, and (C1) (`ExtendsAt`) extends it to a flex
  with the prescribed `Y₀`. `exists_motion_two` is the same with `ξ = v[y] + v'[y']`; the
  hypothesis of (C5) is vacuous at free anchors.
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

/-! ### Rotations -/

theorem rot_add (a b : ℝ) : rot (a + b) = rot a * rot b := by
  simp only [rot, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem norm_rot (θ : ℝ) : ‖rot θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

theorem rot_zero : rot 0 = 1 := by simp [rot]

theorem rot_re (θ : ℝ) : (rot θ).re = Real.cos θ := Complex.exp_ofReal_mul_I_re θ

theorem rot_im (θ : ℝ) : (rot θ).im = Real.sin θ := Complex.exp_ofReal_mul_I_im θ

theorem ω_eq_rot : ω = rot (Real.pi / 3) := rfl

theorem conj_ω_eq_rot : conj ω = rot (-(Real.pi / 3)) := by
  apply Complex.ext
  · rw [Complex.conj_re, ω_re, rot_re, Real.cos_neg, Real.cos_pi_div_three]
  · rw [Complex.conj_im, ω_im, rot_im, Real.sin_neg, Real.sin_pi_div_three]

theorem norm_walkVec (σ : ℕ → ℝ) (l : ℕ) : ‖walkVec σ l‖ = 1 := by
  induction l with
  | zero => simp [walkVec]
  | succ l ih =>
    rw [walkVec, norm_mul, ih, one_mul]
    split_ifs
    · exact norm_ω
    · rw [Complex.norm_conj]; exact norm_ω

/-- A hexagon walk with signs `±1` is the rotation by `(Σ_{k<l} σ_k) · 60°`. -/
theorem walkVec_eq_rot {σ : ℕ → ℝ} (hσ : ∀ k, σ k = 1 ∨ σ k = -1) (l : ℕ) :
    walkVec σ l = rot ((∑ k ∈ Finset.range l, σ k) * (Real.pi / 3)) := by
  induction l with
  | zero => simp [walkVec, rot]
  | succ l ih =>
    rw [walkVec, ih, Finset.sum_range_succ, add_mul, rot_add]
    rcases hσ l with h | h
    · rw [ite_eq_left h, h, one_mul, ω_eq_rot]
    · rw [ite_eq_right (by rw [h]; norm_num), h, neg_one_mul, conj_ω_eq_rot]

/-- The sum of the signs of the dense walk. -/
theorem sum_denseSign {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range m, denseSign m k = if 3 ∣ m then 2 - (m : ℝ) else (m : ℝ) := by
  unfold denseSign
  by_cases h : 3 ∣ m
  · simp only [ite_eq_left h]
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp only [Nat.add_one_ne_zero, ite_false, ite_true, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    ring
  · simp [ite_eq_right h]

/-- `n · 180° = k · 60°` forces `3 n = k`. -/
theorem three_mul_eq_of_pi {n k : ℤ} (h : (n : ℝ) * Real.pi = (k : ℝ) * (Real.pi / 3)) :
    3 * n = k := by
  have hpi := Real.pi_pos
  have h1 : ((3 * n - k : ℤ) : ℝ) * Real.pi = 0 := by push_cast; linear_combination 3 * h
  have h2 := (mul_eq_zero.1 h1).resolve_right hpi.ne'
  have h3 : (3 * n - k : ℤ) = 0 := by exact_mod_cast h2
  omega

namespace DenseSetting

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

instance : DecidablePred S.IsOwn := fun l => inferInstanceAs (Decidable (S.anc l ∈ S.AP))

/-! ### The walk -/

theorem σ_cases (l : ℕ) : S.σ l = 1 ∨ S.σ l = -1 := by
  unfold σ denseSign
  rcases S.ε_cases with h | h <;> rw [h] <;> split_ifs <;> norm_num

theorem u0_zero : S.u0 0 = S.base := by
  simp [u0, walkVec]

theorem u0_succ (l : ℕ) : S.u0 (l + 1) = S.u0 l * (if S.σ l = 1 then ω else conj ω) := by
  simp only [u0, walkVec, mul_assoc]

theorem norm_u0 (l : ℕ) : ‖S.u0 l‖ = 1 := by
  rw [u0, norm_mul, S.norm_base, norm_walkVec, one_mul]

theorem norm_u (x : ι → ℝ) (l : ℕ) : ‖S.u x l‖ = 1 := by
  rw [u, norm_mul, norm_rot, S.norm_u0, one_mul]

theorem p0_s (x : ι → ℝ) {l : ℕ} (hl : l ≤ S.m) : S.p0 x (S.s l) = S.u x l :=
  S.pos x l hl

theorem u_succ (x : ι → ℝ) (l : ℕ) :
    S.u x (l + 1) = S.u x l * (if S.σ l = 1 then ω else conj ω) := by
  simp only [u, S.u0_succ, mul_assoc]

/-- The sum of the signs `σ_l`, `l < m`. -/
theorem sum_σ : ∑ k ∈ Finset.range S.m, S.σ k =
    S.ε * (if 3 ∣ S.m then 2 - (S.m : ℝ) else (S.m : ℝ)) := by
  simp only [σ, ← Finset.mul_sum, sum_denseSign S.one_le_m]

/-- The total rotation from `u₀` to `uₘ` (after Definition 6.1): `m · 60°` if `3 ∤ m` and
`(2 - m) · 60°` if `3 ∣ m`, in the orientation of the dense walk. -/
theorem u0_last : S.u0 S.m =
    rot (S.ε * ((if 3 ∣ S.m then 2 - (S.m : ℝ) else (S.m : ℝ)) * (Real.pi / 3))) * S.u0 0 := by
  rw [S.u0_zero, u0, walkVec_eq_rot S.σ_cases, S.sum_σ, mul_comm]
  congr 2
  ring

/-- The total rotation is not a multiple of `180°`. -/
theorem sin_total_ne_zero :
    Real.sin (S.ε * ((if 3 ∣ S.m then 2 - (S.m : ℝ) else (S.m : ℝ)) * (Real.pi / 3))) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  rcases S.ε_cases with he | he <;> rw [he] at hn <;> by_cases h3 : 3 ∣ S.m
  · rw [ite_eq_left h3] at hn
    have := three_mul_eq_of_pi (n := n) (k := 2 - S.m) (by push_cast; linear_combination hn)
    omega
  · rw [ite_eq_right h3] at hn
    have := three_mul_eq_of_pi (n := n) (k := S.m) (by push_cast; linear_combination hn)
    omega
  · rw [ite_eq_left h3] at hn
    have := three_mul_eq_of_pi (n := n) (k := S.m - 2) (by push_cast; linear_combination hn)
    omega
  · rw [ite_eq_right h3] at hn
    have := three_mul_eq_of_pi (n := n) (k := -S.m) (by push_cast; linear_combination hn)
    omega

/-- **(23)** `u₀` and `uₘ` are linearly independent. -/
theorem terminals_linIndep {α β : ℝ} (h : α • S.u0 0 + β • S.u0 S.m = 0) : α = 0 ∧ β = 0 := by
  have hb : S.u0 0 ≠ 0 := by rw [← norm_ne_zero_iff, S.norm_u0]; norm_num
  have hsin := S.sin_total_ne_zero
  set θ := S.ε * ((if 3 ∣ S.m then 2 - (S.m : ℝ) else (S.m : ℝ)) * (Real.pi / 3)) with hθ
  rw [S.u0_last] at h
  have h2 : ((α : ℂ) + (β : ℂ) * rot θ) * S.u0 0 = 0 := by
    rw [← h, Complex.real_smul, Complex.real_smul]; ring
  have h3 := (mul_eq_zero.1 h2).resolve_right hb
  have him := congrArg Complex.im h3
  have hre := congrArg Complex.re h3
  rw [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, rot_im, Complex.zero_im,
    zero_add] at him
  rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, rot_re, Complex.zero_re] at hre
  have hβ : β = 0 := (mul_eq_zero.1 him).resolve_right hsin
  refine ⟨?_, hβ⟩
  rw [hβ, zero_mul, add_zero] at hre
  exact hre

/-! ### The path and its anchors -/

theorem anc_mem_N {l : ℕ} (hl : l ≤ S.m) : S.anc l ∈ N G S.A (S.s l) := by
  unfold anc
  split_ifs with h0 hm
  · subst h0; rw [S.N_zero]; simp
  · subst hm; rw [S.N_last]; simp
  · rw [S.N_inner l (by omega) (by omega)]; simp

theorem s_not_mem {l : ℕ} (hl : l ≤ S.m) : S.s l ∉ S.A := by
  intro hs
  have h := mem_N.1 (S.anc_mem_N hl)
  exact S.anchorSet.1 _ hs _ h.2 h.1

theorem anc_mem_Ao {l : ℕ} (hl : l ≤ S.m) : S.anc l ∈ S.Ao :=
  S.N_subset l hl (S.anc_mem_N hl)

theorem anc_of_inner {l : ℕ} (h0 : 0 < l) (hm : l < S.m) : S.anc l = S.ancIn l := by
  simp [anc, h0.ne', hm.ne]

theorem occupies_iff_anc {y : V} {l : ℕ} (h0 : 0 < l) (hm : l < S.m) :
    S.Occupies y l ↔ y = S.anc l := by
  rw [Occupies, S.N_inner l h0 hm, S.anc_of_inner h0 hm, Finset.mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨hm.le, h⟩⟩

theorem occupies_zero_iff {y : V} : S.Occupies y 0 ↔ y = S.a ∨ y = S.a' := by
  simp [Occupies, S.N_zero]

theorem occupies_last_iff {y : V} : S.Occupies y S.m ↔ y = S.b ∨ y = S.b' := by
  simp [Occupies, S.N_last]

theorem s_ne_of_ne {l l' : ℕ} (hl : l ≤ S.m) (hl' : l' ≤ S.m) (h : l ≠ l') : S.s l ≠ S.s l' :=
  fun e => h (S.s_injOn l hl l' hl' e)

/-- `|N_{s_l}|` is `2` at the terminals and `1` at the inner sites. -/
theorem card_N_s {l : ℕ} (hl : l ≤ S.m) :
    (N G S.A (S.s l)).card = if l = 0 ∨ l = S.m then 2 else 1 := by
  by_cases h0 : l = 0
  · subst h0; rw [ite_eq_left (Or.inl rfl), S.N_zero, Finset.card_pair_eq_two_iff]; exact S.a_ne
  by_cases hm : l = S.m
  · subst hm; rw [ite_eq_left (Or.inr rfl), S.N_last, Finset.card_pair_eq_two_iff]; exact S.b_ne
  rw [ite_eq_right (by tauto), S.N_inner l (by omega) (by omega), Finset.card_singleton]

theorem forestDegree_s {l : ℕ} (hl : l ≤ S.m) :
    (forestGraph G S.A).degree (S.s l) = if l = 0 ∨ l = S.m then 1 else 2 := by
  have h := card_N_add_degree S.cubic (S.s_not_mem hl)
  rw [S.card_N_s hl] at h
  split_ifs at h ⊢ <;> omega

theorem forestAdj_succ {l : ℕ} (hl : l < S.m) : (forestGraph G S.A).Adj (S.s l) (S.s (l + 1)) :=
  ⟨S.s_adj l hl, S.s_not_mem hl.le, S.s_not_mem hl⟩

/-- The neighbours of a site of `P`: its anchors and its neighbours on `P`. -/
theorem adj_s_iff {l : ℕ} (hl : l ≤ S.m) {v : V} :
    G.Adj (S.s l) v ↔
      v ∈ N G S.A (S.s l) ∨ (0 < l ∧ v = S.s (l - 1)) ∨ (l < S.m ∧ v = S.s (l + 1)) := by
  constructor
  · intro hv
    by_cases hvA : v ∈ S.A
    · exact Or.inl (mem_N.2 ⟨hv, hvA⟩)
    right
    have hf : v ∈ (forestGraph G S.A).neighborFinset (S.s l) := by
      rw [mem_neighborFinset]; exact ⟨hv, S.s_not_mem hl, hvA⟩
    have hdeg := S.forestDegree_s hl
    rw [← card_neighborFinset_eq_degree] at hdeg
    have hm1 := S.one_le_m
    by_cases h0 : l = 0
    · subst h0
      rw [ite_eq_left (Or.inl rfl)] at hdeg
      obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hdeg
      have h1 : S.s 1 ∈ (forestGraph G S.A).neighborFinset (S.s 0) := by
        rw [mem_neighborFinset]; exact S.forestAdj_succ (by omega)
      rw [hw, Finset.mem_singleton] at hf h1
      exact Or.inr ⟨by omega, hf.trans h1.symm⟩
    by_cases hm : l = S.m
    · subst hm
      rw [ite_eq_left (Or.inr rfl)] at hdeg
      obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hdeg
      have h1 : S.s (S.m - 1) ∈ (forestGraph G S.A).neighborFinset (S.s S.m) := by
        rw [mem_neighborFinset]
        have := S.forestAdj_succ (l := S.m - 1) (by omega)
        rw [Nat.sub_add_cancel hm1] at this
        exact this.symm
      rw [hw, Finset.mem_singleton] at hf h1
      exact Or.inl ⟨by omega, hf.trans h1.symm⟩
    · rw [ite_eq_right (by tauto)] at hdeg
      have hsub : ({S.s (l - 1), S.s (l + 1)} : Finset V) ⊆
          (forestGraph G S.A).neighborFinset (S.s l) := by
        intro w hw
        rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rw [mem_neighborFinset]
        rcases hw with rfl | rfl
        · have := S.forestAdj_succ (l := l - 1) (by omega)
          rw [Nat.sub_add_cancel (by omega)] at this
          exact this.symm
        · exact S.forestAdj_succ (by omega)
      have hcard : ((forestGraph G S.A).neighborFinset (S.s l)).card ≤
          ({S.s (l - 1), S.s (l + 1)} : Finset V).card := by
        rw [hdeg, (Finset.card_pair_eq_two_iff).2 (S.s_ne_of_ne (by omega) (by omega) (by omega))]
      rw [← Finset.eq_of_subset_of_card_le hsub hcard, Finset.mem_insert,
        Finset.mem_singleton] at hf
      rcases hf with hf | hf
      · exact Or.inl ⟨by omega, hf⟩
      · exact Or.inr ⟨by omega, hf⟩
  · rintro (h | ⟨h0, rfl⟩ | ⟨hm, rfl⟩)
    · exact (mem_N.1 h).1
    · have := S.s_adj (l - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      exact this.symm
    · exact S.s_adj l hm

/-- The only elements of `T` among the sites of `P` are its terminals. -/
theorem s_mem_Tset_iff {l : ℕ} (hl : l ≤ S.m) : S.s l ∈ Tset G S.A ↔ l = 0 ∨ l = S.m := by
  have hdeg := S.forestDegree_s hl
  rw [Tset, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, InT, S.s_not_mem hl, not_false_eq_true]
  split_ifs at hdeg with h
  · exact ⟨fun _ => h, fun _ => by omega⟩
  · exact ⟨fun h' => by omega, fun h' => absurd h' h⟩

theorem s_zero_ne_s_last : S.s 0 ≠ S.s S.m :=
  S.s_ne_of_ne (Nat.zero_le _) le_rfl (by have := S.one_le_m; omega)

/-- The anchor pairs of `s₀` and `sₘ` share at most one anchor (no `4`-cycle). -/
theorem card_pairs_inter_le : (({S.a, S.a'} : Finset V) ∩ {S.b, S.b'}).card ≤ 1 := by
  have h := card_N_inter_le_one S.cubic S.s_zero_ne_s_last (A := S.A)
  rwa [S.N_zero, S.N_last] at h

/-- For `m = 1` the anchor pairs are disjoint (no triangle). -/
theorem pairs_disjoint_of_m_eq_one (h : S.m = 1) :
    Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'} := by
  rw [Finset.disjoint_left]
  intro y hy hy'
  rw [← S.N_zero] at hy
  rw [← S.N_last, h] at hy'
  exact S.cubic.not_triangle (S.s_adj 0 (by omega)) (mem_N.1 hy').1 (mem_N.1 hy).1.symm

theorem AP_eq_union : S.AP = ({S.a, S.a'} : Finset V) ∪ {S.b, S.b'} := by
  ext y; simp only [AP, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto

theorem three_le_card_AP : 3 ≤ S.AP.card := by
  have h := Finset.card_union_add_card_inter ({S.a, S.a'} : Finset V) {S.b, S.b'}
  rw [(Finset.card_pair_eq_two_iff).2 S.a_ne, (Finset.card_pair_eq_two_iff).2 S.b_ne] at h
  have := S.card_pairs_inter_le
  rw [S.AP_eq_union]
  omega

theorem card_AP_le : S.AP.card ≤ 4 := Finset.card_le_four

/-- **(24)** Two positions occupied by the same anchor differ by at least three. -/
theorem gap_three {y : V} {l l' : ℕ} (h : S.Occupies y l) (h' : S.Occupies y l') (hll' : l < l') :
    l + 3 ≤ l' := by
  by_contra hlt
  have hy : G.Adj (S.s l) y := (mem_N.1 h.2).1
  have hy' : G.Adj (S.s l') y := (mem_N.1 h'.2).1
  have hyA : y ∈ S.A := (mem_N.1 h.2).2
  have hm := h'.1
  rcases (show l' = l + 1 ∨ l' = l + 2 by omega) with rfl | rfl
  · exact S.cubic.not_triangle (S.s_adj l (by omega)) hy' hy.symm
  · have hne : S.s l ≠ S.s (l + 2) := S.s_ne_of_ne (by omega) hm (by omega)
    have h12 : G.Adj (S.s (l + 2)) (S.s (l + 1)) := (S.s_adj (l + 1) (by omega)).symm
    have := S.cubic.common_neighbour_unique hne hy hy' (S.s_adj l (by omega)) h12
    exact S.s_not_mem (l := l + 1) (by omega) (this ▸ hyA)

/-- An anchor occupying three positions of `P`, none of them `0` or `m`, is free. -/
theorem isFree_of_three {y : V} {l₁ l₂ l₃ : ℕ} (h12 : l₁ < l₂) (h23 : l₂ < l₃) (h1 : 0 < l₁)
    (h3 : l₃ < S.m) (o1 : S.Occupies y l₁) (o2 : S.Occupies y l₂) (o3 : S.Occupies y l₃) :
    S.IsFree y := by
  intro t hyt
  have hsub : ({S.s l₁, S.s l₂, S.s l₃} : Finset V) ⊆ G.neighborFinset y := by
    intro w hw
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hw
    rw [mem_neighborFinset]
    rcases hw with rfl | rfl | rfl
    · exact (mem_N.1 o1.2).1.symm
    · exact (mem_N.1 o2.2).1.symm
    · exact (mem_N.1 o3.2).1.symm
  have hcard : (G.neighborFinset y).card ≤ ({S.s l₁, S.s l₂, S.s l₃} : Finset V).card := by
    rw [card_neighborFinset_eq_degree, S.cubic.cubic y,
      Finset.card_eq_three.2 ⟨_, _, _, S.s_ne_of_ne (by omega) (by omega) (by omega),
        S.s_ne_of_ne (by omega) (by omega) (by omega),
        S.s_ne_of_ne (by omega) (by omega) (by omega), rfl⟩]
  have ht : t ∈ ({S.s l₁, S.s l₂, S.s l₃} : Finset V) := by
    rw [Finset.eq_of_subset_of_card_le hsub hcard, mem_neighborFinset]; exact hyt
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl <;> rw [S.s_mem_Tset_iff (by omega)] <;> omega

/-- **(39)** `a₁, a₂ ∉ {a, a'}` whenever these positions are inner. -/
theorem near_zero {l : ℕ} (hl : l = 1 ∨ l = 2) (hlm : l < S.m) :
    S.anc l ≠ S.a ∧ S.anc l ≠ S.a' := by
  have ho : S.Occupies (S.anc l) l := ⟨hlm.le, S.anc_mem_N hlm.le⟩
  constructor
  · intro h
    have := S.gap_three (S.occupies_zero_iff.2 (Or.inl h)) ho (by omega)
    omega
  · intro h
    have := S.gap_three (S.occupies_zero_iff.2 (Or.inr h)) ho (by omega)
    omega

/-- **(39)** `a_{m-1}, a_{m-2} ∉ {b, b'}` whenever these positions are inner. -/
theorem near_last {l : ℕ} (hl : l + 1 = S.m ∨ l + 2 = S.m) (h0 : 0 < l) :
    S.anc l ≠ S.b ∧ S.anc l ≠ S.b' := by
  have ho : S.Occupies (S.anc l) l := ⟨by omega, S.anc_mem_N (by omega)⟩
  constructor
  · intro h
    have := S.gap_three ho (S.occupies_last_iff.2 (Or.inl h)) (by omega)
    omega
  · intro h
    have := S.gap_three ho (S.occupies_last_iff.2 (Or.inr h)) (by omega)
    omega

/-! ### Own positions (Section 7.1) -/

/-- The inner positions occupied by `y`, together with a set `E` of neighbours of `y` that are not
inner sites of `P`, are at most three. -/
theorem card_fiber_add_le {y : V} (E : Finset V) (hE : E ⊆ G.neighborFinset y)
    (hEs : ∀ l, 0 < l → l < S.m → S.s l ∉ E) :
    ((Ioo 0 S.m).filter (fun l => S.anc l = y)).card + E.card ≤ 3 := by
  have h1 : ((Ioo 0 S.m).filter (fun l => S.anc l = y)).card ≤
      (G.neighborFinset y \ E).card := by
    apply Finset.card_le_card_of_injOn S.s
    · intro l hl
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at hl
      rw [Finset.mem_coe, Finset.mem_sdiff, mem_neighborFinset]
      refine ⟨?_, hEs l hl.1.1 hl.1.2⟩
      have := (mem_N.1 (S.anc_mem_N hl.1.2.le)).1
      rw [hl.2] at this
      exact this.symm
    · intro l hl l' hl' h
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioo] at hl hl'
      exact S.s_injOn l hl.1.2.le l' hl'.1.2.le h
  rw [Finset.card_sdiff_of_subset hE, card_neighborFinset_eq_degree, S.cubic.cubic y] at h1
  have h2 := Finset.card_le_card hE
  rw [card_neighborFinset_eq_degree, S.cubic.cubic y] at h2
  omega

theorem adj_s_zero {y : V} (hy : y = S.a ∨ y = S.a') : G.Adj y (S.s 0) := by
  have : y ∈ N G S.A (S.s 0) := by rw [S.N_zero]; rcases hy with rfl | rfl <;> simp
  exact (mem_N.1 this).1.symm

theorem adj_s_last {y : V} (hy : y = S.b ∨ y = S.b') : G.Adj y (S.s S.m) := by
  have : y ∈ N G S.A (S.s S.m) := by rw [S.N_last]; rcases hy with rfl | rfl <;> simp
  exact (mem_N.1 this).1.symm

/-- An anchor of `A_P` occupies at most two inner positions. -/
theorem card_fiber_le_two {y : V} (hy : y ∈ S.AP) :
    ((Ioo 0 S.m).filter (fun l => S.anc l = y)).card ≤ 2 := by
  simp only [AP, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with hy | hy | hy | hy
  · have := S.card_fiber_add_le {S.s 0}
      (by rw [Finset.singleton_subset_iff, mem_neighborFinset]; exact S.adj_s_zero (Or.inl hy))
      (fun l h0 hm h => by
        rw [Finset.mem_singleton] at h
        exact S.s_ne_of_ne (by omega) (Nat.zero_le _) (by omega) h)
    rw [Finset.card_singleton] at this; omega
  · have := S.card_fiber_add_le {S.s 0}
      (by rw [Finset.singleton_subset_iff, mem_neighborFinset]; exact S.adj_s_zero (Or.inr hy))
      (fun l h0 hm h => by
        rw [Finset.mem_singleton] at h
        exact S.s_ne_of_ne (by omega) (Nat.zero_le _) (by omega) h)
    rw [Finset.card_singleton] at this; omega
  · have := S.card_fiber_add_le {S.s S.m}
      (by rw [Finset.singleton_subset_iff, mem_neighborFinset]; exact S.adj_s_last (Or.inl hy))
      (fun l h0 hm h => by
        rw [Finset.mem_singleton] at h
        exact S.s_ne_of_ne (by omega) le_rfl (by omega) h)
    rw [Finset.card_singleton] at this; omega
  · have := S.card_fiber_add_le {S.s S.m}
      (by rw [Finset.singleton_subset_iff, mem_neighborFinset]; exact S.adj_s_last (Or.inr hy))
      (fun l h0 hm h => by
        rw [Finset.mem_singleton] at h
        exact S.s_ne_of_ne (by omega) le_rfl (by omega) h)
    rw [Finset.card_singleton] at this; omega

/-- A common anchor of the two pairs occupies at most one inner position. -/
theorem card_fiber_le_one_of_common {c : V} (h1 : c ∈ ({S.a, S.a'} : Finset V))
    (h2 : c ∈ ({S.b, S.b'} : Finset V)) :
    ((Ioo 0 S.m).filter (fun l => S.anc l = c)).card ≤ 1 := by
  rw [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  have := S.card_fiber_add_le {S.s 0, S.s S.m}
    (by
      intro w hw
      rw [Finset.mem_insert, Finset.mem_singleton] at hw
      rw [mem_neighborFinset]
      rcases hw with rfl | rfl
      · exact S.adj_s_zero h1
      · exact S.adj_s_last h2)
    (fun l h0 hm h => by
      rw [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact S.s_ne_of_ne (by omega) (Nat.zero_le _) (by omega) h
      · exact S.s_ne_of_ne (by omega) le_rfl (by omega) h)
  rw [(Finset.card_pair_eq_two_iff).2 S.s_zero_ne_s_last] at this
  omega

theorem own_inner_subset :
    (Ioo 0 S.m).filter S.IsOwn ⊆ S.AP.biUnion (fun y => (Ioo 0 S.m).filter (fun l => S.anc l = y)) := by
  intro l hl
  rw [Finset.mem_filter] at hl
  rw [Finset.mem_biUnion]
  exact ⟨S.anc l, hl.2, Finset.mem_filter.2 ⟨hl.1, rfl⟩⟩

/-- Section 7.1: at most eight inner positions are own. -/
theorem card_own_inner_le : ((Ioo 0 S.m).filter S.IsOwn).card ≤ 8 := by
  calc ((Ioo 0 S.m).filter S.IsOwn).card
      ≤ (S.AP.biUnion (fun y => (Ioo 0 S.m).filter (fun l => S.anc l = y))).card :=
        Finset.card_le_card S.own_inner_subset
    _ ≤ ∑ y ∈ S.AP, ((Ioo 0 S.m).filter (fun l => S.anc l = y)).card := Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ S.AP, 2 := Finset.sum_le_sum (fun y hy => S.card_fiber_le_two hy)
    _ ≤ 8 := by rw [Finset.sum_const, smul_eq_mul]; have := S.card_AP_le; omega

/-- Section 7.1: if the anchor pairs have a common anchor, at most five inner positions are own
(the common anchor occupies at most one inner position). -/
theorem card_own_inner_le_of_common (h : ¬ Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) :
    ((Ioo 0 S.m).filter S.IsOwn).card ≤ 5 := by
  obtain ⟨c, hc1, hc2⟩ := Finset.not_disjoint_iff.1 h
  have hcAP : c ∈ S.AP := by rw [S.AP_eq_union]; exact Finset.mem_union_left _ hc1
  have hAP : S.AP.card ≤ 3 := by
    have hu := Finset.card_union_add_card_inter ({S.a, S.a'} : Finset V) {S.b, S.b'}
    have hi : 1 ≤ (({S.a, S.a'} : Finset V) ∩ {S.b, S.b'}).card :=
      Finset.card_pos.2 ⟨c, Finset.mem_inter.2 ⟨hc1, hc2⟩⟩
    have h1 : ({S.a, S.a'} : Finset V).card ≤ 2 := Finset.card_le_two
    have h2 : ({S.b, S.b'} : Finset V).card ≤ 2 := Finset.card_le_two
    rw [S.AP_eq_union]
    omega
  calc ((Ioo 0 S.m).filter S.IsOwn).card
      ≤ (S.AP.biUnion (fun y => (Ioo 0 S.m).filter (fun l => S.anc l = y))).card :=
        Finset.card_le_card S.own_inner_subset
    _ ≤ ∑ y ∈ S.AP, ((Ioo 0 S.m).filter (fun l => S.anc l = y)).card := Finset.card_biUnion_le
    _ = ((Ioo 0 S.m).filter (fun l => S.anc l = c)).card +
          ∑ y ∈ S.AP.erase c, ((Ioo 0 S.m).filter (fun l => S.anc l = y)).card :=
        (Finset.add_sum_erase _ _ hcAP).symm
    _ ≤ 1 + ∑ _y ∈ S.AP.erase c, 2 :=
        add_le_add (S.card_fiber_le_one_of_common hc1 hc2)
          (Finset.sum_le_sum (fun y hy => S.card_fiber_le_two (Finset.mem_of_mem_erase hy)))
    _ ≤ 5 := by
        rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hcAP]
        omega

/-! ### Flexes along `P` -/

/-- **(27)** for every velocity vector `q`. -/
theorem E_eq (x : ι → ℝ) (q : V → ℂ) (l : ℕ) :
    S.E x q l = (S.X x q l + S.X x q (l + 1)) / 2 -
      Real.sqrt 3 / 2 * S.σ l * (S.Y x q l - S.Y x q (l + 1)) := by
  simp only [E, X, Y, S.u_succ x l]
  rcases S.σ_cases l with h | h
  · rw [ite_eq_left h, edge_identity_ω, h]; ring
  · rw [ite_eq_right (by rw [h]; norm_num), edge_identity_conj, h]; ring

/-- **(5)** along `P` (Lemma 5.2 (i)): `X_l = u_l · U_y` for every anchor `y` of `s_l`. -/
theorem flex_spoke (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {l : ℕ}
    (hl : l ≤ S.m) {y : V} (hy : y ∈ N G S.A (S.s l)) : S.X x q l = ⟪S.u x l, q y⟫_ℝ := by
  have h := hq (S.s l) y (mem_N.1 hy).1
  rw [S.p0_s x hl, S.Ao_zero x y (S.N_subset l hl hy), sub_zero, inner_sub_right] at h
  rw [X]; linarith

/-- **(6)** along `P` (Lemma 5.2 (i)). -/
theorem flex_path (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {l : ℕ}
    (hl : l < S.m) :
    S.X x q l + S.X x q (l + 1) = S.σ l * Real.sqrt 3 * (S.Y x q l - S.Y x q (l + 1)) := by
  have h0 : S.E x q l = 0 := by
    have h := hq (S.s l) (S.s (l + 1)) (S.s_adj l hl)
    rw [S.p0_s x hl.le, S.p0_s x hl] at h
    rw [E]; exact h
  have h1 := S.E_eq x q l
  linear_combination 2 * h0 - 2 * h1

omit [Fintype V] in
/-- The pairing of a rotated terminal row with anchor velocities. -/
theorem pairing_rot_termRow {Ao : Finset V} (θ : ℝ) (w : ℂ) {a a' : V} (ha : a ∈ Ao)
    (ha' : a' ∈ Ao) (q : V → ℂ) :
    pairing Ao (fun v => rot θ * termRow w a a' v) q = ⟪rot θ * w, q a⟫_ℝ - ⟪rot θ * w, q a'⟫_ℝ := by
  simp only [pairing, termRow, single, Pi.sub_apply, mul_sub, inner_sub_left,
    Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single_of_mem a ha]
    · simp
    · intro b _ hb; simp [hb]
  · rw [Finset.sum_eq_single_of_mem a' ha']
    · simp
    · intro b _ hb; simp [hb]

/-- The rows `ρ₀`, `ρₘ` vanish on the anchor velocities of every flex. -/
theorem pairing_row0_flex (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) :
    pairing S.Ao (S.rotLoad x S.row0) q = 0 ∧ pairing S.Ao (S.rotLoad x S.rowm) q = 0 := by
  have ha : S.a ∈ N G S.A (S.s 0) := by rw [S.N_zero]; simp
  have ha' : S.a' ∈ N G S.A (S.s 0) := by rw [S.N_zero]; simp
  have hb : S.b ∈ N G S.A (S.s S.m) := by rw [S.N_last]; simp
  have hb' : S.b' ∈ N G S.A (S.s S.m) := by rw [S.N_last]; simp
  have hu0 : rot (x S.φ) * S.u0 0 = S.u x 0 := rfl
  have hum : rot (x S.φ) * S.u0 S.m = S.u x S.m := rfl
  have hr0 : S.rotLoad x S.row0 = fun v => rot (x S.φ) * termRow (S.u0 0) S.a S.a' v := rfl
  have hrm : S.rotLoad x S.rowm = fun v => rot (x S.φ) * termRow (S.u0 S.m) S.b S.b' v := rfl
  constructor
  · rw [hr0, pairing_rot_termRow _ _ (S.N_subset 0 (Nat.zero_le _) ha)
      (S.N_subset 0 (Nat.zero_le _) ha'), hu0, ← S.flex_spoke x hq (Nat.zero_le _) ha,
      ← S.flex_spoke x hq (Nat.zero_le _) ha', sub_self]
  · rw [hrm, pairing_rot_termRow _ _ (S.N_subset S.m le_rfl hb)
      (S.N_subset S.m le_rfl hb'), hum, ← S.flex_spoke x hq le_rfl hb,
      ← S.flex_spoke x hq le_rfl hb', sub_self]

/-! ### Motions (Section 6.4) -/

/-- The velocity of a free anchor is arbitrary. -/
theorem velSpace_eq_univ_of_isFree (x : ι → ℝ) {y : V} (hy : S.IsFree y) :
    S.velSpace x y = Set.univ := by
  ext v
  simp only [velSpace, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  intro t ht hyt
  exact absurd ht (hy t hyt)

/-- Motions exist (by (C5) and (C1)), with an arbitrary value of `Y₀`. -/
theorem exists_motion {x : ι → ℝ} (hx : S.ExtendsAt x) (hx' : S.LoadExtAt x) {y : V}
    (hy : y ∈ S.Ao) {v : ℂ} (hv : v ∈ S.velSpace x y) (η : ℝ) :
    ∃ q, S.IsMotion x y v q ∧ S.Y x q 0 = η := by
  set ξ : V → ℂ := Pi.single y v with hξ
  have hξ0 : ∀ w, w ∉ S.Ao → ξ w = 0 := by
    intro w hw
    have hwy : w ≠ y := fun h => hw (h ▸ hy)
    simp [ξ, hwy]
  have hK : (0 : V → ℂ) + ξ ∈ S.K x := by
    refine hx' 0 (S.K x).zero_mem ξ hξ0 ?_
    intro t ht y₁ hy₁ z hz
    have key : ∀ w ∈ N G S.A t, ⟪S.p0 x t, ξ w⟫_ℝ = 0 := by
      intro w hw
      by_cases hwy : w = y
      · subst hwy
        simp only [ξ, Pi.single_eq_same]
        exact hv t ht (mem_N.1 hw).1.symm
      · simp [ξ, hwy]
    rw [inner_sub_right, key y₁ hy₁, key z hz, sub_zero]
  rw [zero_add] at hK
  obtain ⟨q, hq, hqU, hqY⟩ := hx ξ hK η
  refine ⟨q, ⟨hq, ?_, ?_⟩, ?_⟩
  · rw [hqU y hy]; simp [ξ]
  · intro z hz hzy; rw [hqU z hz]; simp [ξ, hzy]
  · rw [Y, ← S.p0_s x (Nat.zero_le _)]; exact hqY

/-- Two free anchors can be moved independently (used in Lemma 6.10). -/
theorem exists_motion_two {x : ι → ℝ} (hx : S.ExtendsAt x) (hx' : S.LoadExtAt x) {y y' : V}
    (hy : y ∈ S.Ao) (hy' : y' ∈ S.Ao) (hyy' : y ≠ y') (hfy : S.IsFree y) (hfy' : S.IsFree y')
    (v v' : ℂ) (η : ℝ) :
    ∃ q ∈ flexSpace G (S.p0 x), q y = v ∧ q y' = v' ∧
      (∀ z ∈ S.Ao, z ≠ y → z ≠ y' → q z = 0) ∧ S.Y x q 0 = η := by
  set ξ : V → ℂ := Pi.single y v + Pi.single y' v' with hξ
  have hξ0 : ∀ w, w ∉ S.Ao → ξ w = 0 := by
    intro w hw
    have hwy : w ≠ y := fun h => hw (h ▸ hy)
    have hwy' : w ≠ y' := fun h => hw (h ▸ hy')
    simp [ξ, hwy, hwy']
  have hK : (0 : V → ℂ) + ξ ∈ S.K x := by
    refine hx' 0 (S.K x).zero_mem ξ hξ0 ?_
    intro t ht y₁ hy₁ z hz
    have key : ∀ w ∈ N G S.A t, ξ w = 0 := by
      intro w hw
      have hwt : G.Adj w t := (mem_N.1 hw).1.symm
      have hwy : w ≠ y := fun h => hfy t (h ▸ hwt) ht
      have hwy' : w ≠ y' := fun h => hfy' t (h ▸ hwt) ht
      simp [ξ, hwy, hwy']
    rw [key y₁ hy₁, key z hz, sub_zero, inner_zero_right]
  rw [zero_add] at hK
  obtain ⟨q, hq, hqU, hqY⟩ := hx ξ hK η
  refine ⟨q, hq, ?_, ?_, ?_, ?_⟩
  · rw [hqU y hy]; simp [ξ, hyy']
  · rw [hqU y' hy']; simp [ξ, Ne.symm hyy']
  · intro z hz hzy hzy'; rw [hqU z hz]; simp [ξ, hzy, hzy']
  · rw [Y, ← S.p0_s x (Nat.zero_le _)]; exact hqY

end DenseSetting

end FaithfulUnitDistance
