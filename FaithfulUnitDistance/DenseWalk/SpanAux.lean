module

public import FaithfulUnitDistance.DenseWalk.Basic

@[expose] public section

/-!
# Auxiliary facts for the span criterion

* Coordinates of terminal rows: `termRow u a a' v = ind a a' v • u`, where `ind a a' v ∈ {0, ±1}`.
* Pairings of rotated loads with a single anchor, a terminal row and a sum of single loads.
* `mem_rowSpan_iff`: membership in `span(ρ₀, ρₘ)` through coefficients, and the values of a
  combination `α ρ₀ + β ρₘ`.
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- The coefficient of `u` in the terminal row `u[a] - u[a']` at `v`. -/
def ind (a a' v : V) : ℝ := (if v = a then 1 else 0) - (if v = a' then 1 else 0)

omit [Fintype V] in
theorem single_apply' (a v : V) (w : ℂ) : single a w v = if v = a then w else 0 := by
  simp [single, Pi.single_apply]

omit [Fintype V] in
theorem termRow_apply (u : ℂ) (a a' v : V) : termRow u a a' v = ind a a' v • u := by
  simp only [termRow, Pi.sub_apply, single_apply', ind]
  split_ifs <;> simp

omit [Fintype V] in
theorem ind_self_left {a a' : V} (h : a ≠ a') : ind a a' a = 1 := by simp [ind, h]

omit [Fintype V] in
theorem ind_self_right {a a' : V} (h : a ≠ a') : ind a a' a' = -1 := by
  simp [ind, Ne.symm h]

omit [Fintype V] in
theorem ind_of_ne {a a' v : V} (h : v ≠ a) (h' : v ≠ a') : ind a a' v = 0 := by
  simp [ind, h, h']

omit [Fintype V] in
theorem ind_cases (a a' v : V) : ind a a' v = 0 ∨ ind a a' v = 1 ∨ ind a a' v = -1 := by
  unfold ind; split_ifs <;> norm_num

omit [Fintype V] in
/-- The value of a combination of two terminal rows. -/
theorem comb_apply (α β : ℝ) (u w : ℂ) (a a' b b' v : V) :
    (α • termRow u a a' + β • termRow w b b') v = (α * ind a a' v) • u + (β * ind b b' v) • w := by
  simp only [Pi.add_apply, Pi.smul_apply, termRow_apply, smul_smul]

theorem rot_ne_zero (θ : ℝ) : rot θ ≠ 0 := Complex.exp_ne_zero _

/-! ### Pairings of rotated loads -/

omit [Fintype V] in
theorem pairing_rot_single (A : Finset V) (r : ℂ) {y : V} (hy : y ∈ A) (w : ℂ) (q : V → ℂ) :
    pairing A (fun v => r * single y w v) q = ⟪r * w, q y⟫_ℝ := by
  unfold pairing
  rw [Finset.sum_eq_single_of_mem y hy]
  · simp [single_apply']
  · intro v _ hv
    simp [single_apply', hv]

omit [Fintype V] in
theorem pairing_mul_termRow (A : Finset V) (r : ℂ) {y z : V} (hy : y ∈ A) (hz : z ∈ A)
    (w : ℂ) (q : V → ℂ) :
    pairing A (fun v => r * termRow w y z v) q = ⟪r * w, q y - q z⟫_ℝ := by
  have h1 := pairing_rot_single A r hy w q
  have h2 := pairing_rot_single A r hz w q
  unfold pairing at h1 h2 ⊢
  simp only [termRow, Pi.sub_apply, mul_sub, inner_sub_left, Finset.sum_sub_distrib, h1, h2,
    inner_sub_right]

omit [Fintype V] in
theorem pairing_rot_sum (A : Finset V) (r : ℂ) (s : Finset ℕ) (c : ℕ → ℝ) (f : ℕ → V)
    (g : ℕ → ℂ) (hf : ∀ l ∈ s, f l ∈ A) (q : V → ℂ) :
    pairing A (fun v => r * (∑ l ∈ s, c l • single (f l) (g l)) v) q =
      ∑ l ∈ s, c l * ⟪r * g l, q (f l)⟫_ℝ := by
  unfold pairing
  simp only [Finset.sum_apply, Pi.smul_apply, Finset.mul_sum, sum_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun l hl => ?_)
  rw [Finset.sum_eq_single_of_mem (f l) (hf l hl)]
  · rw [single_apply', if_pos rfl, mul_smul_comm, real_inner_smul_left]
  · intro v _ hv
    simp [single_apply', hv]

omit [Fintype V] [DecidableEq V] in
/-- Pairing with loads that agree on `A`. -/
theorem pairing_congr_right (A : Finset V) (W : V → ℂ) {q U : V → ℂ} (h : ∀ v ∈ A, q v = U v) :
    pairing A W q = pairing A W U := by
  unfold pairing
  exact Finset.sum_congr rfl (fun v hv => by rw [h v hv])

namespace DenseSetting

variable {G : SimpleGraph V} [DecidableRel G.Adj] {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

theorem mem_rowSpan_iff (W : V → ℂ) :
    W ∈ S.rowSpan ↔ ∃ α β : ℝ, α • S.row0 + β • S.rowm = W :=
  Submodule.mem_span_pair

theorem rowComb_apply (α β : ℝ) (v : V) :
    (α • S.row0 + β • S.rowm) v =
      (α * ind S.a S.a' v) • S.u0 0 + (β * ind S.b S.b' v) • S.u0 S.m :=
  comb_apply α β _ _ _ _ _ _ v

theorem u0_ne_zero (l : ℕ) : S.u0 l ≠ 0 := by
  intro h
  have := S.norm_u0 l
  rw [h, norm_zero] at this
  exact zero_ne_one this

/-- Real multiples: `r • u₀ = s • uₘ` forces `r = s = 0`. -/
theorem terminals_eq {r s : ℝ} (h : r • S.u0 0 = s • S.u0 S.m) : r = 0 ∧ s = 0 := by
  have := S.terminals_linIndep (α := r) (β := -s) (by rw [h, neg_smul, add_neg_cancel])
  exact ⟨this.1, neg_eq_zero.1 this.2⟩

theorem mem_AP_iff (v : V) : v ∈ S.AP ↔ v = S.a ∨ v = S.a' ∨ v = S.b ∨ v = S.b' := by
  simp [AP]

theorem a_mem_Ao : S.a ∈ S.Ao := by
  have := S.N_subset 0 (Nat.zero_le _)
  rw [S.N_zero] at this
  exact this (by simp)

theorem a'_mem_Ao : S.a' ∈ S.Ao := by
  have := S.N_subset 0 (Nat.zero_le _)
  rw [S.N_zero] at this
  exact this (by simp)

theorem b_mem_Ao : S.b ∈ S.Ao := by
  have := S.N_subset S.m le_rfl
  rw [S.N_last] at this
  exact this (by simp)

theorem b'_mem_Ao : S.b' ∈ S.Ao := by
  have := S.N_subset S.m le_rfl
  rw [S.N_last] at this
  exact this (by simp)

theorem pair0_subset_Ao : ({S.a, S.a'} : Finset V) ⊆ S.Ao := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact S.a_mem_Ao
  · exact S.a'_mem_Ao

theorem pairm_subset_Ao : ({S.b, S.b'} : Finset V) ⊆ S.Ao := by
  intro v hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl
  · exact S.b_mem_Ao
  · exact S.b'_mem_Ao

/-- An anchor of `s₀` that is not an anchor of `sₘ`. -/
theorem exists_zero_not_last : ∃ v ∈ ({S.a, S.a'} : Finset V), v ∉ ({S.b, S.b'} : Finset V) := by
  by_contra! h
  have hsub : ({S.a, S.a'} : Finset V) ⊆ ({S.a, S.a'} : Finset V) ∩ {S.b, S.b'} :=
    fun v hv => Finset.mem_inter.2 ⟨hv, h v hv⟩
  have h1 := Finset.card_le_card hsub
  have h2 := S.card_pairs_inter_le
  rw [Finset.card_pair S.a_ne] at h1
  omega

/-- An anchor of `sₘ` that is not an anchor of `s₀`. -/
theorem exists_last_not_zero : ∃ v ∈ ({S.b, S.b'} : Finset V), v ∉ ({S.a, S.a'} : Finset V) := by
  by_contra! h
  have hsub : ({S.b, S.b'} : Finset V) ⊆ ({S.a, S.a'} : Finset V) ∩ {S.b, S.b'} :=
    fun v hv => Finset.mem_inter.2 ⟨h v hv, hv⟩
  have h1 := Finset.card_le_card hsub
  have h2 := S.card_pairs_inter_le
  rw [Finset.card_pair S.b_ne] at h1
  omega

/-- Membership in the span does not depend on the phase. -/
theorem rot_mem_span_iff (θ : ℝ) (w : V → ℂ) :
    (fun v => rot θ * w v) ∈ Submodule.span ℝ
        {termRow (rot θ * S.u0 0) S.a S.a', termRow (rot θ * S.u0 S.m) S.b S.b'} ↔
      w ∈ S.rowSpan := by
  rw [S.mem_rowSpan_iff, Submodule.mem_span_pair]
  have hr := rot_ne_zero θ
  constructor
  · rintro ⟨α, β, h⟩
    refine ⟨α, β, funext fun v => ?_⟩
    have := congrFun h v
    rw [comb_apply] at this
    rw [rowComb_apply]
    apply mul_left_cancel₀ hr
    rw [← this]
    simp only [Complex.real_smul]
    ring
  · rintro ⟨α, β, h⟩
    refine ⟨α, β, funext fun v => ?_⟩
    rw [comb_apply, ← h, rowComb_apply]
    simp only [Complex.real_smul]
    ring

end DenseSetting

end FaithfulUnitDistance
