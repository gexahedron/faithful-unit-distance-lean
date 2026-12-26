module

public import FaithfulUnitDistance.DenseWalk.OppAux

@[expose] public section

/-!
# Opposite pairs and the interval `I` (Sections 7.1–7.2: (40)–(43), Lemma 7.3)

An opposite pair is `(i, j) = (0, l)` or `(l, m)` with `0 < l < m` and `u_l = -u_t`, where `t` is
the terminal `s₀` (position `0`) or `sₘ` (position `m`), with anchors `x, x'` (`oppX`, `oppX'`).
Its weights are those of (25) for coincident pairs (`weight 0 1`), and only `i < k < j` can
participate.

## Lean route

The proofs follow Section 7.2 of the paper; the differences are these.

* General helpers are in `DenseWalk.OppAux` and the finite check of Lemma 6.10 is in
  `DenseWalk.OppAuxModel`.
* (41) and Lemma 7.3's form (`oppForm`) go through explicit edge multipliers (`oppMult`) and
  `second_derivative_of_multipliers`, instead of differentiating the load identity by hand.
* The identities for a triple (`opp_triple_sum`, `opp_triple_sum_gen`, `opp_triple_sum_two`) are
  polynomial identities in the values at the first position, checked by `linear_combination`; when
  the other anchor sits inside a gap, the gap `X`-sums enter (`oa_triple_alg_gap`).
* An anchor whose participating positions form a triple occupies no other position
  (`oa_occ_triple`, from degree three), so `X` and `T` vanish off the two triples; this also covers
  position `1` across the turn, where the weight is zero.
* Antipodal pairs (Lemma 6.8) use the analytic function `x ↦ ⟪p₀(x)_t, i u_l⟫`, which is not
  identically zero by its values at `x_ψ = 0` and `x_ψ = π/2`.
* Lemma 6.10 for two forward triples (`opp_twoAnchors_nonzero`): instead of the paper's
  computation, `3Φ = 4√3 Q + 8σ N` (`opp_two_value`) is evaluated on the four test flexes with
  `q_y = u_{r₁} ζ`, `q_{y'} = u_{s₁} ζ'`, `ζ, ζ' ∈ {1, i}`. The value lies in `ℤ[√3]` and depends
  only on `σ`, on `k_h = #{t : r_t < s_h}` and on the adjacencies; a kernel `decide` over all
  admissible patterns (`OppAux.modelClaim`) shows it is non-zero for some test flex whenever the
  triples interleave or are adjacent.
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology OppAux
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- The inner position `l` of an opposite pair. -/
def oppInner (i j : ℕ) : ℕ := if i = 0 then j else i

/-- The position of the terminal `t` of an opposite pair. -/
def oppTerm (i _j : ℕ) : ℕ := if i = 0 then 0 else S.m

/-- The first anchor `x` of the terminal of an opposite pair. -/
def oppX (i : ℕ) : V := if i = 0 then S.a else S.b

/-- The second anchor `x'` of the terminal of an opposite pair. -/
def oppX' (i : ℕ) : V := if i = 0 then S.a' else S.b'

/-- An opposite pair (Section 7.2). -/
structure OppPair (i j : ℕ) : Prop where
  lt : i < j
  le_m : j ≤ S.m
  shape : (i = 0 ∧ j < S.m) ∨ (0 < i ∧ j = S.m)
  opp : S.u0 j = -S.u0 i

/-- **(40)** The functional `ℓ(q) = -(√3/2) J u_i · (q_{s_i} + q_{s_j} - q_x - q_{x'})`. -/
noncomputable def oppFunctional (x : ι → ℝ) (i j : ℕ) (q : V → ℂ) : ℝ :=
  -(Real.sqrt 3 / 2) *
    ⟪Complex.I * S.u x i, q (S.s i) + q (S.s j) - q (S.oppX i) - q (S.oppX' i)⟫_ℝ

/-- **(42)** The load `Z = Σ_{k=i}^{j} c_k u_k[a_k] + (√3/2)(J u_i[x] + J u_i[x'])`, at phase
`0`, with the weights of coincident pairs. -/
noncomputable def oppLoad (i j : ℕ) : V → ℂ :=
  (∑ k ∈ Icc i j, S.weight 0 1 i j k • single (S.anc k) (S.u0 k)) +
    (Real.sqrt 3 / 2) • (single (S.oppX i) (Complex.I * S.u0 i) +
      single (S.oppX' i) (Complex.I * S.u0 i))

open Classical in
/-- The participating positions of an opposite pair: `i < k < j` with `c_k ≠ 0`. -/
noncomputable def oppPartSet (i j : ℕ) : Finset ℕ :=
  (Ioo i j).filter (fun k => S.weight 0 1 i j k ≠ 0)

/-- A degenerate opposite pair, with the coefficients of `Z` in `span(ρ₀, ρₘ)`. -/
structure DegenOpp (i j : ℕ) (α β : ℝ) : Prop where
  lt : i < j
  le_m : j ≤ S.m
  shape : (i = 0 ∧ j < S.m) ∨ (0 < i ∧ j = S.m)
  opp : S.u0 j = -S.u0 i
  adj : G.Adj (S.s (oppInner i j)) (S.oppX i) ∨ G.Adj (S.s (oppInner i j)) (S.oppX' i)
  load : S.oppLoad i j = α • S.row0 + β • S.rowm

theorem DegenOpp.oppPair {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) : S.OppPair i j :=
  ⟨h.lt, h.le_m, h.shape, h.opp⟩

/-- The second-order form of a degenerate opposite pair (Lemma 7.3). -/
noncomputable def PhiOpp (i j : ℕ) (x : ι → ℝ) (q : V → ℂ) : ℝ := S.PhiGen 0 1 0 0 i j x q

/-- Section 7.2: the opposite pairs and their weights. They are the uniform pairs with
`j - i ≡ 3 (mod 6)`, with `c_k = -σ` for `i < k < j`, and the pairs `(0, j)` across the turn with
`j ≡ 5 (mod 6)`, with `c₁ = 0` and `c_k = -σ` for `1 < k < j`. -/
theorem oppList {i j : ℕ} (h : S.OppPair i j) :
    (S.IsUniform i j ∧ (j - i) % 6 = 3 ∧
        ∀ k, i < k → k < j → S.weight 0 1 i j k = -S.pairSign i j) ∨
      (¬ S.IsUniform i j ∧ i = 0 ∧ j % 6 = 5 ∧ S.weight 0 1 i j 1 = 0 ∧
        ∀ k, 1 < k → k < j → S.weight 0 1 i j k = -S.pairSign i j) := by
  have hlt := h.lt
  by_cases hU : S.IsUniform i j
  · left
    have hc := S.oa_u0_of_const hlt.le (s := S.σ i) hU
    have hpow : stepRot (S.σ i) ^ (j - i) = -1 := by
      have h1 := h.opp
      rw [hc] at h1
      have h2 : S.u0 i * (stepRot (S.σ i) ^ (j - i) + 1) = 0 := by
        rw [mul_add, h1]; ring
      rcases mul_eq_zero.1 h2 with h0 | h0
      · exact absurd h0 (S.oa_u0_ne_zero i)
      · linear_combination h0
    refine ⟨hU, (stepRot_pow_eq_neg_one_iff _ _).1 hpow, fun k hk1 hk2 => ?_⟩
    have e1 : S.σ (k - 1) = S.σ i := hU (k - 1) (by omega) (by omega)
    have e2 : S.σ k = S.σ i := hU k hk1.le hk2
    have e3 : S.pairSign i j = S.σ i := hU (j - 1) (by omega) (by omega)
    simp only [weight, hk1.ne', hk2.ne, hk1, hk2, and_self, ↓reduceIte]
    rw [e1, e2, e3]; ring
  · right
    have hij : i + 2 ≤ j := by
      by_contra hc; exact hU (S.oa_isUniform_of_le (by omega))
    obtain ⟨_, hi0, hσk, hσ0⟩ := S.not_isUniform hij h.le_m hU
    subst hi0
    have hjm : j < S.m := by
      rcases h.shape with ⟨_, hj⟩ | ⟨hi, _⟩
      · exact hj
      · omega
    have hps : S.pairSign 0 j = 1 ∨ S.pairSign 0 j = -1 := S.σ_cases (j - 1)
    have h1 : S.u0 1 = S.u0 0 * stepRot (S.σ 0) := S.u0_succ 0
    have hj' := S.oa_u0_of_const (i := 1) (j := j) (by omega) (s := S.pairSign 0 j)
      (fun k hk1 hk2 => hσk k hk1 (by omega))
    rw [hσ0, ← conj_stepRot _ hps] at h1
    have key : stepRot (S.pairSign 0 j) ^ (j - 2) = -1 := by
      have h2 := h.opp
      rw [hj', h1] at h2
      have hz : conj (stepRot (S.pairSign 0 j)) * stepRot (S.pairSign 0 j) ^ (j - 1) =
          stepRot (S.pairSign 0 j) ^ (j - 2) := by
        have e : j - 1 = (j - 2) + 1 := by omega
        rw [e, pow_succ]
        calc conj (stepRot (S.pairSign 0 j)) *
              (stepRot (S.pairSign 0 j) ^ (j - 2) * stepRot (S.pairSign 0 j))
            = stepRot (S.pairSign 0 j) ^ (j - 2) *
              (stepRot (S.pairSign 0 j) * conj (stepRot (S.pairSign 0 j))) := by ring
          _ = stepRot (S.pairSign 0 j) ^ (j - 2) := by rw [stepRot_mul_conj, mul_one]
      have h3 : S.u0 0 * (stepRot (S.pairSign 0 j) ^ (j - 2) + 1) = 0 := by
        rw [← hz]; linear_combination h2
      rcases mul_eq_zero.1 h3 with h0 | h0
      · exact absurd h0 (S.oa_u0_ne_zero 0)
      · linear_combination h0
    have hj6 : j % 6 = 5 := by
      have := (stepRot_pow_eq_neg_one_iff _ _).1 key; omega
    have hσ1 : S.σ 1 = S.pairSign 0 j := hσk 1 le_rfl (by omega)
    refine ⟨hU, rfl, hj6, ?_, fun k hk1 hk2 => ?_⟩
    · simp only [weight, (show (1 : ℕ) ≠ 0 by omega), (show 1 ≠ j by omega),
        (show 0 < 1 by omega), (show 1 < j by omega), and_self, Nat.sub_self, hσ0,
        hσ1, ↓reduceIte]
      ring
    · have e1 : S.σ (k - 1) = S.pairSign 0 j := hσk (k - 1) (by omega) (by omega)
      have e2 : S.σ k = S.pairSign 0 j := hσk k (by omega) (by omega)
      simp only [weight, (show k ≠ 0 by omega), hk2.ne, (show 0 < k by omega), hk2, and_self,
        e1, e2, ↓reduceIte]
      ring

theorem mem_oppPartSet {i j k : ℕ} :
    k ∈ S.oppPartSet i j ↔ i < k ∧ k < j ∧ S.weight 0 1 i j k ≠ 0 := by
  classical
  simp [oppPartSet, Finset.mem_filter, Finset.mem_Ioo, and_assoc]

/-- The participating positions of an opposite pair: all `i < k < j`, except `k = 1` across the
turn. -/
theorem oppPart_iff {i j : ℕ} (h : S.OppPair i j) {k : ℕ} :
    k ∈ S.oppPartSet i j ↔ i < k ∧ k < j ∧ (S.IsUniform i j ∨ 1 < k) := by
  rw [mem_oppPartSet]
  have hps : S.pairSign i j ≠ 0 := S.oa_σ_ne_zero (j - 1)
  rcases S.oppList h with ⟨hU, _, hw⟩ | ⟨hU, hi0, _, hw1, hw⟩
  · constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h1, h2, Or.inl hU⟩
    · rintro ⟨h1, h2, _⟩; refine ⟨h1, h2, ?_⟩; rw [hw k h1 h2]; exact neg_ne_zero.2 hps
  · subst hi0
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, h2, Or.inr ?_⟩
      by_contra hk
      have : k = 1 := by omega
      subst this; exact h3 hw1
    · rintro ⟨h1, h2, h3⟩
      rcases h3 with h3 | h3
      · exact absurd h3 hU
      · refine ⟨h1, h2, ?_⟩; rw [hw k h3 h2]; exact neg_ne_zero.2 hps

/-- Every participating position of an opposite pair has the weight `-σ`. -/
theorem oppPart_weight {i j : ℕ} (h : S.OppPair i j) {k : ℕ} (hk : k ∈ S.oppPartSet i j) :
    S.weight 0 1 i j k = -S.pairSign i j := by
  have hk' := (S.oppPart_iff h).1 hk
  rcases S.oppList h with ⟨_, _, hw⟩ | ⟨hU, _, _, _, hw⟩
  · exact hw k hk'.1 hk'.2.1
  · rcases hk'.2.2 with h3 | h3
    · exact absurd h3 hU
    · exact hw k h3 hk'.2.1

/-- All steps between participating positions of an opposite pair have the sign `σ`. -/
theorem oppPart_sign {i j : ℕ} (h : S.OppPair i j) {l l' : ℕ} (hl : l ∈ S.oppPartSet i j)
    (hl' : l' ∈ S.oppPartSet i j) {k : ℕ} (hk1 : l ≤ k) (hk2 : k < l') :
    S.σ k = S.pairSign i j := by
  have h1 := (S.oppPart_iff h).1 hl
  have h2 := (S.oppPart_iff h).1 hl'
  have hjm := h.le_m
  by_cases hU : S.IsUniform i j
  · rw [hU k (by omega) (by omega)]; exact (hU (j - 1) (by omega) (by omega)).symm
  · have hij : i + 2 ≤ j := by
      by_contra hc; exact hU (S.oa_isUniform_of_le (by omega))
    obtain ⟨_, _, hσk, _⟩ := S.not_isUniform hij h.le_m hU
    rcases h1.2.2 with h3 | h3
    · exact absurd h3 hU
    · exact hσk k (by omega) (by omega)

/-- All positions between participating positions of an opposite pair participate. -/
theorem oppPart_between {i j : ℕ} (h : S.OppPair i j) {l l' : ℕ} (hl : l ∈ S.oppPartSet i j)
    (hl' : l' ∈ S.oppPartSet i j) {k : ℕ} (hk1 : l ≤ k) (hk2 : k ≤ l') :
    k ∈ S.oppPartSet i j := by
  have h1 := (S.oppPart_iff h).1 hl
  have h2 := (S.oppPart_iff h).1 hl'
  rw [S.oppPart_iff h]
  refine ⟨by omega, by omega, ?_⟩
  rcases h1.2.2 with h3 | h3
  · exact Or.inl h3
  · exact Or.inr (by omega)

theorem oppPartSet_subset {i j : ℕ} : S.oppPartSet i j ⊆ Ioo i j := by
  intro k hk; rw [mem_oppPartSet] at hk; exact Finset.mem_Ioo.2 ⟨hk.1, hk.2.1⟩

/-- A degenerate opposite pair has both positions own (the definition after (42)). -/
theorem DegenOpp.isOwn {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) :
    S.IsOwn i ∧ S.IsOwn j := by
  have hm := S.one_le_m
  have key : ∀ l y, 0 < l → l < S.m → G.Adj (S.s l) y → y ∈ ({S.a, S.a', S.b, S.b'} : Finset V) →
      S.anc l ∈ S.AP := by
    intro l y hl0 hlm hadj hy
    have hyA : y ∈ S.A := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      have h0 : S.a ∈ N G S.A (S.s 0) := by rw [S.N_zero]; simp
      have h0' : S.a' ∈ N G S.A (S.s 0) := by rw [S.N_zero]; simp
      have hm1 : S.b ∈ N G S.A (S.s S.m) := by rw [S.N_last]; simp
      have hm1' : S.b' ∈ N G S.A (S.s S.m) := by rw [S.N_last]; simp
      rcases hy with rfl | rfl | rfl | rfl
      · exact (mem_N_iff.1 h0).2
      · exact (mem_N_iff.1 h0').2
      · exact (mem_N_iff.1 hm1).2
      · exact (mem_N_iff.1 hm1').2
    have hyN : y ∈ N G S.A (S.s l) := mem_N_iff.2 ⟨hadj, hyA⟩
    rw [S.N_inner l hl0 hlm, Finset.mem_singleton] at hyN
    have : S.anc l = S.ancIn l := by simp [anc, hl0.ne', hlm.ne]
    rw [this, ← hyN]
    exact hy
  have hAPa : S.anc 0 ∈ S.AP := by simp [anc, AP]
  have hAPm : S.anc S.m ∈ S.AP := by simp [anc, AP, (show S.m ≠ 0 by omega)]
  rcases h.shape with ⟨hi0, hjm⟩ | ⟨hi0, hjm⟩
  · subst hi0
    refine ⟨hAPa, ?_⟩
    have hadj := h.adj
    simp only [oppInner, oppX, oppX', ↓reduceIte] at hadj
    rcases hadj with hadj | hadj
    · exact key j S.a h.lt hjm hadj (by simp)
    · exact key j S.a' h.lt hjm hadj (by simp)
  · subst hjm
    refine ⟨?_, hAPm⟩
    have hadj := h.adj
    simp only [oppInner, oppX, oppX', hi0.ne', ↓reduceIte] at hadj
    rcases hadj with hadj | hadj
    · exact key i S.b hi0 h.lt hadj (by simp)
    · exact key i S.b' hi0 h.lt hadj (by simp)

/-- **(41)** For every velocity vector `q`. -/
theorem oppFunctional_eq {i j : ℕ} (h : S.OppPair i j) (x : ι → ℝ) (q : V → ℂ) :
    S.oppFunctional x i j q =
      ∑ k ∈ Ico i j, S.σ k * S.E x q k + ∑ k ∈ Icc i j, S.weight 0 1 i j k * S.X x q k +
        Real.sqrt 3 / 2 * ⟪Complex.I * S.u x i, q (S.oppX i) + q (S.oppX' i)⟫_ℝ := by
  have hu : S.u x j = -S.u x i := by simp only [u, h.opp, mul_neg]
  have hYj : ⟪Complex.I * S.u x i, q (S.s j)⟫_ℝ = -S.Y x q j := by
    simp only [Y, hu, mul_neg, inner_neg_left, neg_neg]
  have hYi : ⟪Complex.I * S.u x i, q (S.s i)⟫_ℝ = S.Y x q i := rfl
  rw [S.oa_identity01 h.lt x q]
  unfold oppFunctional
  have e : q (S.s i) + q (S.s j) - q (S.oppX i) - q (S.oppX' i) =
      q (S.s i) + q (S.s j) - (q (S.oppX i) + q (S.oppX' i)) := by ring
  rw [e, inner_sub_right, inner_add_right, hYj, hYi]
  ring

theorem oppX_mem_Ao (i : ℕ) : S.oppX i ∈ S.Ao ∧ S.oppX' i ∈ S.Ao := by
  have h0 := S.N_subset 0 (Nat.zero_le _)
  have hm := S.N_subset S.m le_rfl
  rw [S.N_zero] at h0; rw [S.N_last] at hm
  unfold oppX oppX'
  split_ifs
  · exact ⟨h0 (by simp), h0 (by simp)⟩
  · exact ⟨hm (by simp), hm (by simp)⟩

/-- The load `Z` acts on all velocity vectors by `Σ c_k u_k · U_{a_k} + (√3/2) J u_i · (U_x + U_x')`. -/
theorem pairing_oppLoad {i j : ℕ} (hj : j ≤ S.m) (x : ι → ℝ) (q : V → ℂ) :
    pairing S.Ao (S.rotLoad x (S.oppLoad i j)) q =
      ∑ k ∈ Icc i j, S.weight 0 1 i j k * ⟪S.u x k, q (S.anc k)⟫_ℝ +
        Real.sqrt 3 / 2 * ⟪Complex.I * S.u x i, q (S.oppX i) + q (S.oppX' i)⟫_ℝ := by
  obtain ⟨hx, hx'⟩ := S.oppX_mem_Ao i
  unfold oppLoad
  rw [S.oa_rotLoad_add, pairing_add, S.oa_rotLoad_sum, pairing_sum, S.oa_rotLoad_smul,
    pairing_smul, S.oa_rotLoad_add, pairing_add, S.oa_rotLoad_single, S.oa_rotLoad_single,
    pairing_single hx, pairing_single hx', inner_add_right]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    rw [S.oa_rotLoad_smul, pairing_smul, S.oa_rotLoad_single,
      pairing_single (S.anc_mem_Ao (by simp at hk; omega))]
    rfl
  · simp only [u]; ring_nf

/-- On flexes, `ℓ` is given by the load `Z` (after (41)). -/
theorem oppFunctional_flex {i j : ℕ} (h : S.OppPair i j) (x : ι → ℝ) {q : V → ℂ}
    (hq : q ∈ flexSpace G (S.p0 x)) :
    S.oppFunctional x i j q = pairing S.Ao (S.rotLoad x (S.oppLoad i j)) q := by
  rw [S.oppFunctional_eq h, S.pairing_oppLoad h.le_m]
  have hE : ∀ k ∈ Ico i j, S.σ k * S.E x q k = 0 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hk' : k < S.m := by have := h.le_m; omega
    have : S.E x q k = 0 := by
      unfold E
      rw [← S.p0_s x hk'.le, ← S.p0_s x (Nat.succ_le_of_lt hk')]
      exact hq _ _ (S.s_adj k hk')
    rw [this, mul_zero]
  have hX : ∀ k ∈ Icc i j, S.weight 0 1 i j k * S.X x q k =
      S.weight 0 1 i j k * ⟪S.u x k, q (S.anc k)⟫_ℝ := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk' : k ≤ S.m := le_trans hk.2 h.le_m
    rw [S.flex_spoke x hq hk' (S.anc_mem_N hk')]
  rw [Finset.sum_eq_zero hE, Finset.sum_congr rfl hX, zero_add]

theorem oa_rotLoad_sub (x : ι → ℝ) (W W' : V → ℂ) :
    S.rotLoad x (W - W') = S.rotLoad x W - S.rotLoad x W' := by
  funext v; simp [rotLoad, mul_sub]

omit [Fintype V] [DecidableEq V] in
theorem oa_pairing_sub (A : Finset V) (W W' U : V → ℂ) :
    pairing A (W - W') U = pairing A W U - pairing A W' U := by
  simp [pairing, inner_sub_left, Finset.sum_sub_distrib]

theorem oa_mem_A_of_mem_AP {y : V} (hy : y ∈ S.AP) : y ∈ S.Ao := by
  have h0 := S.N_subset 0 (Nat.zero_le _)
  have hm := S.N_subset S.m le_rfl
  rw [S.N_zero] at h0; rw [S.N_last] at hm
  simp only [AP, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact h0 (by simp)
  · exact h0 (by simp)
  · exact hm (by simp)
  · exact hm (by simp)

theorem oa_pairing_row0 (x : ι → ℝ) (q : V → ℂ) :
    pairing S.Ao (S.rotLoad x S.row0) q = ⟪S.u x 0, q S.a⟫_ℝ - ⟪S.u x 0, q S.a'⟫_ℝ := by
  unfold row0 termRow
  rw [S.oa_rotLoad_sub, oa_pairing_sub, S.oa_rotLoad_single, S.oa_rotLoad_single,
    pairing_single (S.oa_mem_A_of_mem_AP (by simp [AP])),
    pairing_single (S.oa_mem_A_of_mem_AP (by simp [AP]))]
  rfl

theorem oa_pairing_rowm (x : ι → ℝ) (q : V → ℂ) :
    pairing S.Ao (S.rotLoad x S.rowm) q = ⟪S.u x S.m, q S.b⟫_ℝ - ⟪S.u x S.m, q S.b'⟫_ℝ := by
  unfold rowm termRow
  rw [S.oa_rotLoad_sub, oa_pairing_sub, S.oa_rotLoad_single, S.oa_rotLoad_single,
    pairing_single (S.oa_mem_A_of_mem_AP (by simp [AP])),
    pairing_single (S.oa_mem_A_of_mem_AP (by simp [AP]))]
  rfl

theorem oa_adj_anc {l : ℕ} (hl : l ≤ S.m) : G.Adj (S.s l) (S.anc l) :=
  (mem_N_iff.1 (S.anc_mem_N hl)).1

theorem oa_adj_zero : G.Adj (S.s 0) S.a ∧ G.Adj (S.s 0) S.a' := by
  have h1 : S.a ∈ N G S.A (S.s 0) := by rw [S.N_zero]; simp
  have h2 : S.a' ∈ N G S.A (S.s 0) := by rw [S.N_zero]; simp
  exact ⟨(mem_N_iff.1 h1).1, (mem_N_iff.1 h2).1⟩

theorem oa_adj_last : G.Adj (S.s S.m) S.b ∧ G.Adj (S.s S.m) S.b' := by
  have h1 : S.b ∈ N G S.A (S.s S.m) := by rw [S.N_last]; simp
  have h2 : S.b' ∈ N G S.A (S.s S.m) := by rw [S.N_last]; simp
  exact ⟨(mem_N_iff.1 h1).1, (mem_N_iff.1 h2).1⟩

/-- The multipliers of `ℓ` (proof of Lemma 7.3): `σ_k` on `s_k s_{k+1}`, `c_k` on `s_k a_k`,
and `∓α`, `∓β` on the edges at the terminals. -/
noncomputable def oppMult (i j : ℕ) (α β : ℝ) (e : G.edgeSet) : ℝ :=
  ∑ k ∈ Ico i j, S.σ k * edgeInd (S.s k) (S.s (k + 1)) e +
    ∑ k ∈ Icc i j, S.weight 0 1 i j k * edgeInd (S.s k) (S.anc k) e +
    α * (edgeInd (S.s 0) S.a' e - edgeInd (S.s 0) S.a e) +
    β * (edgeInd (S.s S.m) S.b' e - edgeInd (S.s S.m) S.b e)

theorem sum_oppMult_mul (i j : ℕ) (α β : ℝ) (f : G.edgeSet → ℝ) :
    ∑ e, S.oppMult i j α β e * f e =
      ∑ k ∈ Ico i j, S.σ k * ∑ e, edgeInd (S.s k) (S.s (k + 1)) e * f e +
      ∑ k ∈ Icc i j, S.weight 0 1 i j k * ∑ e, edgeInd (S.s k) (S.anc k) e * f e +
      α * (∑ e, edgeInd (S.s 0) S.a' e * f e - ∑ e, edgeInd (S.s 0) S.a e * f e) +
      β * (∑ e, edgeInd (S.s S.m) S.b' e * f e - ∑ e, edgeInd (S.s S.m) S.b e * f e) := by
  have h1 : ∀ (s : Finset ℕ) (c : ℕ → ℝ) (g : ℕ → G.edgeSet → ℝ),
      ∑ e, (∑ k ∈ s, c k * g k e) * f e = ∑ k ∈ s, c k * ∑ e, g k e * f e := by
    intro s c g
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => by ring
  have h2 : ∀ (c : ℝ) (g g' : G.edgeSet → ℝ),
      ∑ e, (c * (g e - g' e)) * f e = c * (∑ e, g e * f e - ∑ e, g' e * f e) := by
    intro c g g'
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by ring
  unfold oppMult
  simp only [add_mul, Finset.sum_add_distrib]
  rw [h1, h1, h2, h2]

/-- `ℓ` as a linear functional. -/
noncomputable def oppFunctionalLM (x : ι → ℝ) (i j : ℕ) : (V → ℂ) →ₗ[ℝ] ℝ where
  toFun q := S.oppFunctional x i j q
  map_add' q q' := by
    simp only [oppFunctional, Pi.add_apply]
    rw [show q (S.s i) + q' (S.s i) + (q (S.s j) + q' (S.s j)) - (q (S.oppX i) + q' (S.oppX i)) -
        (q (S.oppX' i) + q' (S.oppX' i)) =
        (q (S.s i) + q (S.s j) - q (S.oppX i) - q (S.oppX' i)) +
        (q' (S.s i) + q' (S.s j) - q' (S.oppX i) - q' (S.oppX' i)) by ring, inner_add_right]
    ring
  map_smul' c q := by
    simp only [oppFunctional, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [show c • q (S.s i) + c • q (S.s j) - c • q (S.oppX i) - c • q (S.oppX' i) =
        c • (q (S.s i) + q (S.s j) - q (S.oppX i) - q (S.oppX' i)) by
        simp only [smul_add, smul_sub], real_inner_smul_right]
    ring

/-- `ℓ` is a combination of the edge forms (proof of Lemma 7.3). -/
theorem oppFunctional_mult {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) (x : ι → ℝ)
    (q : V → ℂ) :
    S.oppFunctional x i j q = ∑ e, S.oppMult i j α β e * rigidityMap G (S.p0 x) q e := by
  have hjm := h.le_m
  rw [S.sum_oppMult_mul]
  have hE : ∀ k ∈ Ico i j, S.σ k * ∑ e, edgeInd (S.s k) (S.s (k + 1)) e *
      rigidityMap G (S.p0 x) q e = S.σ k * S.E x q k := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [sum_edgeInd_mul (S.s_adj k (by omega))]
    simp only [rigidityMap_mk, E]
    rw [S.p0_s x (by omega), S.p0_s x (by omega)]
  have hA : ∀ k ∈ Icc i j, S.weight 0 1 i j k * ∑ e, edgeInd (S.s k) (S.anc k) e *
      rigidityMap G (S.p0 x) q e =
      S.weight 0 1 i j k * (S.X x q k - ⟪S.u x k, q (S.anc k)⟫_ℝ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [sum_edgeInd_mul (S.oa_adj_anc (by omega))]
    simp only [rigidityMap_mk, X]
    rw [S.p0_s x (by omega), S.Ao_zero x _ (S.anc_mem_Ao (by omega)), sub_zero, inner_sub_right]
  have hterm : ∀ {l : ℕ} (hl : l ≤ S.m) {y : V} (hy : G.Adj (S.s l) y) (hyA : y ∈ S.Ao),
      ∑ e, edgeInd (S.s l) y e * rigidityMap G (S.p0 x) q e =
        ⟪S.u x l, q (S.s l) - q y⟫_ℝ := by
    intro l hl y hy hyA
    rw [sum_edgeInd_mul hy]
    simp only [rigidityMap_mk]
    rw [S.p0_s x hl, S.Ao_zero x _ hyA, sub_zero]
  rw [Finset.sum_congr rfl hE, Finset.sum_congr rfl hA,
    hterm (Nat.zero_le _) S.oa_adj_zero.2 (S.oa_mem_A_of_mem_AP (by simp [AP])),
    hterm (Nat.zero_le _) S.oa_adj_zero.1 (S.oa_mem_A_of_mem_AP (by simp [AP])),
    hterm le_rfl S.oa_adj_last.2 (S.oa_mem_A_of_mem_AP (by simp [AP])),
    hterm le_rfl S.oa_adj_last.1 (S.oa_mem_A_of_mem_AP (by simp [AP]))]
  have hpair := S.pairing_oppLoad (i := i) hjm x q
  rw [h.load, S.oa_rotLoad_add, pairing_add, S.oa_rotLoad_smul, S.oa_rotLoad_smul,
    pairing_smul, pairing_smul, S.oa_pairing_row0, S.oa_pairing_rowm] at hpair
  rw [S.oppFunctional_eq h.oppPair]
  simp only [mul_sub, Finset.sum_sub_distrib, inner_sub_right]
  linarith

/-- **Lemma 7.3**, the formula: along a `C²` curve in `M` whose velocity vanishes on `A_P`,
`(ℓ ∘ γ)''(0) = Φ_ij(γ'(0))`. -/
theorem oppForm {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) (x : ι → ℝ) {γ : ℝ → V → ℂ}
    (hγ : ContDiffAt ℝ 2 γ 0) (hγ0 : γ 0 = S.p0 x) (hγM : ∀ᶠ t in 𝓝 0, γ t ∈ unitSet G)
    (hAP : ∀ y ∈ S.AP, deriv γ 0 y = 0) :
    deriv (deriv (fun t => S.oppFunctional x i j (γ t))) 0 = S.PhiOpp i j x (deriv γ 0) := by
  have hjm := h.le_m
  have hlt := h.lt
  set q := deriv γ 0 with hqdef
  have hq : q ∈ flexSpace G (S.p0 x) := deriv_mem_flexSpace hγ hγ0 hγM
  have hd := second_derivative_of_multipliers (ℓ := S.oppFunctionalLM x i j)
    (μ := S.oppMult i j α β) (fun q => S.oppFunctional_mult h x q) hγ hγ0 hγM
  have hd' : deriv (deriv (fun t => S.oppFunctional x i j (γ t))) 0 =
      -∑ e, S.oppMult i j α β e * edgeSqNorm G q e := hd
  rw [hd', S.sum_oppMult_mul]
  have hqa : q S.a = 0 := hAP S.a (by simp [AP])
  have hqa' : q S.a' = 0 := hAP S.a' (by simp [AP])
  have hqb : q S.b = 0 := hAP S.b (by simp [AP])
  have hqb' : q S.b' = 0 := hAP S.b' (by simp [AP])
  rw [sum_edgeInd_mul S.oa_adj_zero.1, sum_edgeInd_mul S.oa_adj_zero.2,
    sum_edgeInd_mul S.oa_adj_last.1, sum_edgeInd_mul S.oa_adj_last.2]
  simp only [edgeSqNorm_mk, hqa, hqa', hqb, hqb', sub_self, mul_zero, add_zero]
  set F : ℕ → ℝ := fun k => S.Y x q k ^ 2 + S.X x q k ^ 2 / 3 with hF
  set D : ℕ → ℝ := fun k => S.X x q k * S.Y x q k with hD
  -- the path edges
  have hE : ∀ k ∈ Ico i j, S.σ k * ∑ e, edgeInd (S.s k) (S.s (k + 1)) e * edgeSqNorm G q e =
      (S.σ k * (F k + F (k + 1))) / 2 - 8 / 3 * (S.σ k * S.X x q k * S.X x q (k + 1)) +
        Real.sqrt 3 * (D k - D (k + 1)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    rw [sum_edgeInd_mul (S.s_adj k (by omega)), edgeSqNorm_mk, S.edge_square x hq (by omega)]
    simp only [hF, hD]
    linear_combination (Real.sqrt 3 * (S.X x q k * S.Y x q k - S.X x q (k + 1) *
      S.Y x q (k + 1))) * S.oa_σ_sq k
  -- the edges to the anchors
  have hA : ∀ k ∈ Icc i j, S.weight 0 1 i j k * ∑ e, edgeInd (S.s k) (S.anc k) e *
      edgeSqNorm G q e = S.weight 0 1 i j k * F k -
        S.weight 0 1 i j k * (S.X x q k ^ 2 / 3 + 2 * S.Y x q k * S.T x q k - S.T x q k ^ 2) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hk' : k ≤ S.m := by omega
    rw [sum_edgeInd_mul (S.oa_adj_anc hk'), edgeSqNorm_mk,
      norm_sq_eq_inner_sq (S.norm_u x k)]
    have h1 : ⟪S.u x k, q (S.s k) - q (S.anc k)⟫_ℝ = 0 := by
      rw [inner_sub_right, ← S.flex_spoke x hq hk' (S.anc_mem_N hk')]
      simp [X]
    rw [h1, inner_sub_right]
    simp only [hF, Y, T]
    ring
  rw [Finset.sum_congr rfl hE, Finset.sum_congr rfl hA]
  have s1 : ∑ k ∈ Ico i j, ((S.σ k * (F k + F (k + 1))) / 2 -
      8 / 3 * (S.σ k * S.X x q k * S.X x q (k + 1)) + Real.sqrt 3 * (D k - D (k + 1))) =
      (∑ k ∈ Ico i j, S.σ k * (F k + F (k + 1))) / 2 -
        8 / 3 * ∑ k ∈ Ico i j, S.σ k * S.X x q k * S.X x q (k + 1) +
        Real.sqrt 3 * (D i - D j) := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      ← Finset.mul_sum, sum_Ico_sub_succ D hlt.le]
  have s2 : ∑ k ∈ Icc i j, (S.weight 0 1 i j k * F k -
      S.weight 0 1 i j k * (S.X x q k ^ 2 / 3 + 2 * S.Y x q k * S.T x q k - S.T x q k ^ 2)) =
      ∑ k ∈ Icc i j, S.weight 0 1 i j k * F k -
      ∑ k ∈ Icc i j, S.weight 0 1 i j k *
        (S.X x q k ^ 2 / 3 + 2 * S.Y x q k * S.T x q k - S.T x q k ^ 2) :=
    Finset.sum_sub_distrib _ _
  have s3 := S.oa_sum_weight01 F hlt
  -- `X_i = X_j = 0`
  obtain ⟨hown_i, hown_j⟩ := h.isOwn
  have hXi : S.X x q i = 0 := by
    rw [S.flex_spoke x hq (by omega) (S.anc_mem_N (by omega)), hAP _ hown_i, inner_zero_right]
  have hXj : S.X x q j = 0 := by
    rw [S.flex_spoke x hq hjm (S.anc_mem_N hjm), hAP _ hown_j, inner_zero_right]
  have hDi : D i = 0 := by simp only [hD, hXi, zero_mul]
  have hDj : D j = 0 := by simp only [hD, hXj, zero_mul]
  rw [s1, s2, hDi, hDj]
  unfold PhiOpp PhiGen
  rw [s3]
  ring

theorem oa_card_occIn_le (O : Finset ℕ) (y : V) : (S.occIn O y).card ≤ 3 := by
  have hmap : ∀ l ∈ S.occIn O y, S.s l ∈ G.neighborFinset y := by
    intro l hl
    simp only [occIn, Finset.mem_filter] at hl
    rw [SimpleGraph.mem_neighborFinset]
    exact (mem_N_iff.1 hl.2.2).1.symm
  have hinj : Set.InjOn S.s (S.occIn O y) := by
    intro l hl l' hl' he
    simp only [occIn, Finset.coe_filter, Set.mem_ofPred_eq] at hl hl'
    exact S.s_injOn l hl.2.1 l' hl'.2.1 he
  calc (S.occIn O y).card ≤ (G.neighborFinset y).card :=
        Finset.card_le_card_of_injOn S.s (fun l hl => hmap l hl) hinj
    _ = 3 := by rw [SimpleGraph.card_neighborFinset_eq_degree]; exact S.cubic.cubic y

theorem oa_occIn_subset (O : Finset ℕ) (y : V) : S.occIn O y ⊆ O := Finset.filter_subset _ _

theorem oa_mem_occIn {O : Finset ℕ} {y : V} {l : ℕ} :
    l ∈ S.occIn O y ↔ l ∈ O ∧ S.Occupies y l := by
  simp [occIn, Finset.mem_filter]

theorem oa_oppX_mem_AP (i : ℕ) : S.oppX i ∈ S.AP ∧ S.oppX' i ∈ S.AP := by
  unfold oppX oppX'
  split_ifs <;> simp [AP]

/-- The load equation at an anchor `y ∉ A_P`: the directions of the positions it occupies sum to
zero. -/
theorem opp_sum_occ_eq_zero {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) {y : V}
    (hy : y ∉ S.AP) : ∑ k ∈ S.occIn (S.oppPartSet i j) y, S.u0 k = 0 := by
  have hjm := h.le_m
  have hoP := h.oppPair
  obtain ⟨hown_i, hown_j⟩ := h.isOwn
  have hload := congrFun h.load y
  have hne : ∀ z ∈ S.AP, y ≠ z := fun z hz e => hy (e ▸ hz)
  have hrow0 : S.row0 y = 0 := by
    unfold row0 termRow
    simp [single, hne S.a (by simp [AP]), hne S.a' (by simp [AP])]
  have hrowm : S.rowm y = 0 := by
    unfold rowm termRow
    simp [single, hne S.b (by simp [AP]), hne S.b' (by simp [AP])]
  have hX : single (S.oppX i) (Complex.I * S.u0 i) y = 0 := by
    simp [single, hne _ (S.oa_oppX_mem_AP i).1]
  have hX' : single (S.oppX' i) (Complex.I * S.u0 i) y = 0 := by
    simp [single, hne _ (S.oa_oppX_mem_AP i).2]
  simp only [oppLoad, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, hrow0, hrowm, hX, hX',
    add_zero, smul_zero] at hload
  have hterm : ∀ k ∈ Icc i j, S.weight 0 1 i j k • single (S.anc k) (S.u0 k) y =
      if k ∈ S.occIn (S.oppPartSet i j) y then (-S.pairSign i j) • S.u0 k else 0 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    split_ifs with hko
    · rw [S.oa_mem_occIn] at hko
      have hk' := (S.mem_oppPartSet).1 hko.1
      have hya : y = S.anc k := (S.occupies_iff_anc (by omega) (by omega)).1 hko.2
      rw [S.oppPart_weight hoP hko.1, ← hya]
      simp [single]
    · by_cases hya : y = S.anc k
      · have hocc : S.Occupies y k := ⟨by omega, hya ▸ S.anc_mem_N (by omega)⟩
        have hnot : k ∉ S.oppPartSet i j := fun hk2 => hko ((S.oa_mem_occIn).2 ⟨hk2, hocc⟩)
        rcases (show k = i ∨ k = j ∨ (i < k ∧ k < j) by omega) with e | e | e
        · have h1 : S.anc k ∈ S.AP := by rw [e]; exact hown_i
          exact absurd (by rw [hya]; exact h1) hy
        · have h1 : S.anc k ∈ S.AP := by rw [e]; exact hown_j
          exact absurd (by rw [hya]; exact h1) hy
        · have hw : S.weight 0 1 i j k = 0 := by
            by_contra hw; exact hnot ((S.mem_oppPartSet).2 ⟨e.1, e.2, hw⟩)
          rw [hw, zero_smul]
      · simp [single, hya]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 ((S.oa_occIn_subset _ y).trans
      ((S.oppPartSet_subset).trans Finset.Ioo_subset_Icc_self)), ← Finset.smul_sum] at hload
  rcases smul_eq_zero.1 hload with h0 | h0
  · exact absurd (neg_eq_zero.1 h0) (S.oa_σ_ne_zero (j - 1))
  · exact h0

theorem oa_formsTriple_cases {O : Finset ℕ} (ps : ℝ) (hps : ps = 1 ∨ ps = -1)
    (h : S.FormsTriple O 1 ∨ S.FormsTriple O (-1)) :
    S.FormsTriple O ps ∨ S.FormsTriple O (-ps) := by
  rcases hps with rfl | rfl
  · exact h
  · rw [neg_neg]; exact h.symm

/-- **Lemma 7.3**, the conclusions of Lemma 6.8 (shape) for opposite pairs. -/
theorem opp_oneAnchor_shape {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) {y : V}
    (hy : y ∉ S.AP) (hocc : (S.occIn (S.oppPartSet i j) y).Nonempty) :
    (∀ k ∈ S.occIn (S.oppPartSet i j) y, S.weight 0 1 i j k = -S.pairSign i j) ∧
      (S.FormsAntipodal (S.occIn (S.oppPartSet i j) y) ∨
        S.FormsTriple (S.occIn (S.oppPartSet i j) y) (S.pairSign i j) ∨
        S.FormsTriple (S.occIn (S.oppPartSet i j) y) (-S.pairSign i j)) := by
  refine ⟨fun k hk => S.oppPart_weight h.oppPair (S.oa_occIn_subset _ y hk), ?_⟩
  rcases S.antipodal_or_triple_of_sum_eq_zero _ hocc (S.oa_card_occIn_le _ y)
    (S.opp_sum_occ_eq_zero h hy) with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (S.oa_formsTriple_cases _ (S.σ_cases _) h1)

/-! ### Motions of one anchor -/

/-- The summand `X²/3 + 2YT - T²` of `Φ` at a position. -/
noncomputable def oppF (x : ι → ℝ) (q : V → ℂ) (k : ℕ) : ℝ :=
  S.X x q k ^ 2 / 3 + 2 * S.Y x q k * S.T x q k - S.T x q k ^ 2

theorem oa_XT_zero (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {k : ℕ}
    (hk : k ≤ S.m) (h0 : q (S.anc k) = 0) : S.X x q k = 0 ∧ S.T x q k = 0 := by
  refine ⟨?_, ?_⟩
  · rw [S.flex_spoke x hq hk (S.anc_mem_N hk), h0, inner_zero_right]
  · simp only [T, h0, inner_zero_right]

theorem oa_XT_occ (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {y : V} {k : ℕ}
    (hk : k ≤ S.m) (hya : S.anc k = y) :
    S.X x q k = ⟪S.u x k, q y⟫_ℝ ∧ S.T x q k = ⟪Complex.I * S.u x k, q y⟫_ℝ := by
  refine ⟨?_, ?_⟩
  · rw [S.flex_spoke x hq hk (S.anc_mem_N hk), hya]
  · simp only [T, hya]

theorem oa_Y_step (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {k : ℕ}
    (hk : k < S.m) :
    Real.sqrt 3 * (S.Y x q k - S.Y x q (k + 1)) = S.σ k * (S.X x q k + S.X x q (k + 1)) := by
  rw [S.flex_path x hq hk]
  linear_combination (-(Real.sqrt 3 * (S.Y x q k - S.Y x q (k + 1)))) * S.oa_σ_sq k

theorem oa_Y_telescope (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {l l' : ℕ}
    (hll' : l ≤ l') (hl' : l' ≤ S.m) {s : ℝ} (hs : ∀ k, l ≤ k → k < l' → S.σ k = s) :
    Real.sqrt 3 * (S.Y x q l - S.Y x q l') =
      s * ∑ k ∈ Ico l l', (S.X x q k + S.X x q (k + 1)) := by
  induction l', hll' using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    rw [Finset.sum_Ico_succ_top hn, mul_add,
      ← ih (by omega) (fun k h1 h2 => hs k h1 (by omega)), ← hs n hn (by omega),
      ← S.oa_Y_step x hq (k := n) (by omega)]
    ring

theorem oa_Y_jump (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {l l' : ℕ}
    (hll' : l < l') (hl' : l' ≤ S.m) {s : ℝ} (hs : ∀ k, l ≤ k → k < l' → S.σ k = s)
    (hz : ∀ k, l < k → k < l' → S.X x q k = 0) :
    Real.sqrt 3 * (S.Y x q l - S.Y x q l') = s * (S.X x q l + S.X x q l') := by
  rw [S.oa_Y_telescope x hq hll'.le hl' hs, oa_sum_pair_of_zero _ hll' hz]

theorem oa_part_le {i j : ℕ} (hoP : S.OppPair i j) {k : ℕ} (hk : k ∈ S.oppPartSet i j) :
    i < k ∧ k < j ∧ 0 < k ∧ k < S.m := by
  have h1 := (S.mem_oppPartSet).1 hk
  have := hoP.le_m
  exact ⟨h1.1, h1.2.1, by omega, by omega⟩

/-- The weighted sum over `[i, j]` of a quantity that vanishes off the positions occupied by an
anchor `y ∉ A_P`. -/
theorem opp_sum_weight_occ {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) {y : V}
    (hy : y ∉ S.AP) (g : ℕ → ℝ) (hg : ∀ k ∈ Icc i j, S.anc k ≠ y → g k = 0) :
    ∑ k ∈ Icc i j, S.weight 0 1 i j k * g k =
      -S.pairSign i j * ∑ k ∈ S.occIn (S.oppPartSet i j) y, g k := by
  have hjm := h.le_m
  have hoP := h.oppPair
  obtain ⟨hown_i, hown_j⟩ := h.isOwn
  have hterm : ∀ k ∈ Icc i j, S.weight 0 1 i j k * g k =
      if k ∈ S.occIn (S.oppPartSet i j) y then -S.pairSign i j * g k else 0 := by
    intro k hk
    have hk' := Finset.mem_Icc.1 hk
    split_ifs with hko
    · rw [S.oppPart_weight hoP ((S.oa_mem_occIn).1 hko).1]
    · by_cases hya : S.anc k = y
      · have hocc : S.Occupies y k := ⟨by omega, by rw [← hya]; exact S.anc_mem_N (by omega)⟩
        have hnot : k ∉ S.oppPartSet i j := fun hk2 => hko ((S.oa_mem_occIn).2 ⟨hk2, hocc⟩)
        rcases (show k = i ∨ k = j ∨ (i < k ∧ k < j) by omega) with e | e | e
        · have h1 : S.anc k ∈ S.AP := by rw [e]; exact hown_i
          exact absurd (by rw [← hya]; exact h1) hy
        · have h1 : S.anc k ∈ S.AP := by rw [e]; exact hown_j
          exact absurd (by rw [← hya]; exact h1) hy
        · have hw : S.weight 0 1 i j k = 0 := by
            by_contra hw; exact hnot ((S.mem_oppPartSet).2 ⟨e.1, e.2, hw⟩)
          rw [hw, zero_mul]
      · rw [hg k hk hya, mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 ((S.oa_occIn_subset _ y).trans
      ((S.oppPartSet_subset).trans Finset.Ioo_subset_Icc_self)), ← Finset.mul_sum]

/-- `Φ` for a motion of one anchor `y ∉ A_P`. -/
theorem opp_Phi_motion {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) {y : V} (hy : y ∉ S.AP)
    (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x))
    (hrest : ∀ z ∈ S.Ao, z ≠ y → q z = 0) :
    S.PhiOpp i j x q = -S.pairSign i j * ∑ k ∈ S.occIn (S.oppPartSet i j) y, S.oppF x q k := by
  have hjm := h.le_m
  have hz : ∀ k ≤ S.m, S.anc k ≠ y → S.X x q k = 0 ∧ S.T x q k = 0 := fun k hk hne =>
    S.oa_XT_zero x hq hk (hrest _ (S.anc_mem_Ao hk) hne)
  have h2 : ∑ k ∈ Ico i j, S.σ k * S.X x q k * S.X x q (k + 1) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    by_cases h1 : S.anc k = y
    · by_cases h2 : S.anc (k + 1) = y
      · exfalso
        have o1 : S.Occupies y k := ⟨by omega, by rw [← h1]; exact S.anc_mem_N (by omega)⟩
        have o2 : S.Occupies y (k + 1) :=
          ⟨by omega, by rw [← h2]; exact S.anc_mem_N (by omega)⟩
        have := S.gap_three o1 o2 (by omega)
        omega
      · rw [(hz (k + 1) (by omega) h2).1, mul_zero]
    · rw [(hz k (by omega) h1).1, mul_zero, zero_mul]
  have h1 := S.opp_sum_weight_occ h hy (S.oppF x q) (fun k hk hne => by
    have hk' := (Finset.mem_Icc.1 hk).2
    obtain ⟨e1, e2⟩ := hz k (by omega) hne
    simp only [oppF, e1, e2]; ring)
  simp only [oppF] at h1
  unfold PhiOpp PhiGen
  rw [h2, h1]
  simp only [oppF]
  ring

/-- Positions strictly between two occupied positions, not occupied by `y`, have `X = 0`. -/
theorem oa_X_zero_between {i j : ℕ} (hoP : S.OppPair i j) {y : V} (x : ι → ℝ) {q : V → ℂ}
    (hq : q ∈ flexSpace G (S.p0 x)) (hrest : ∀ z ∈ S.Ao, z ≠ y → q z = 0) {l l' : ℕ}
    (hl : l ∈ S.oppPartSet i j) (hl' : l' ∈ S.oppPartSet i j)
    (hfree : ∀ k, l < k → k < l' → k ∉ S.occIn (S.oppPartSet i j) y) :
    ∀ k, l < k → k < l' → S.X x q k = 0 := by
  intro k h1 h2
  have hk : k ∈ S.oppPartSet i j := S.oppPart_between hoP hl hl' h1.le h2.le
  have hkm : k ≤ S.m := (S.oa_part_le hoP hk).2.2.2.le
  by_cases hya : S.anc k = y
  · exfalso
    apply hfree k h1 h2
    rw [S.oa_mem_occIn]
    exact ⟨hk, hkm, by rw [← hya]; exact S.anc_mem_N hkm⟩
  · exact (S.oa_XT_zero x hq hkm (hrest _ (S.anc_mem_Ao hkm) hya)).1

/-- The sum of `Φ`-summands over a triple, for a motion of `y`. -/
theorem opp_triple_sum {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) {y : V} {e : ℝ}
    (he : e = 1 ∨ e = -1) (hT : S.FormsTriple (S.occIn (S.oppPartSet i j) y) e)
    (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x))
    (hrest : ∀ z ∈ S.Ao, z ≠ y → q z = 0) :
    ∑ k ∈ S.occIn (S.oppPartSet i j) y, S.oppF x q k =
      (S.pairSign i j * e - 1) * ‖q y‖ ^ 2 := by
  have hoP := h.oppPair
  obtain ⟨l₁, l₂, l₃, h12, h23, hO, hu2, hu3⟩ := hT
  have hm : ∀ l ∈ ({l₁, l₂, l₃} : Finset ℕ), l ∈ S.oppPartSet i j ∧ S.Occupies y l := by
    intro l hl; rw [← hO] at hl; exact (S.oa_mem_occIn).1 hl
  have m1 := hm l₁ (by simp)
  have m2 := hm l₂ (by simp)
  have m3 := hm l₃ (by simp)
  have p1 := S.oa_part_le hoP m1.1
  have p2 := S.oa_part_le hoP m2.1
  have p3 := S.oa_part_le hoP m3.1
  have a1 : S.anc l₁ = y := ((S.occupies_iff_anc p1.2.2.1 p1.2.2.2).1 m1.2).symm
  have a2 : S.anc l₂ = y := ((S.occupies_iff_anc p2.2.2.1 p2.2.2.2).1 m2.2).symm
  have a3 : S.anc l₃ = y := ((S.occupies_iff_anc p3.2.2.1 p3.2.2.2).1 m3.2).symm
  obtain ⟨x1, t1⟩ := S.oa_XT_occ x hq p1.2.2.2.le a1
  obtain ⟨x2, t2⟩ := S.oa_XT_occ x hq p2.2.2.2.le a2
  obtain ⟨x3, t3⟩ := S.oa_XT_occ x hq p3.2.2.2.le a3
  have hu2' : S.u x l₂ = rot (e * (2 * Real.pi / 3)) * S.u x l₁ := by
    simp only [u, hu2]; ring
  have hu3' : S.u x l₃ = rot (e * (2 * Real.pi / 3)) * S.u x l₂ := by
    simp only [u, hu3]; ring
  obtain ⟨r2, r2'⟩ := oa_inner_rot_third he (S.u x l₁) (q y)
  obtain ⟨r3, r3'⟩ := oa_inner_rot_third he (S.u x l₂) (q y)
  rw [← hu2'] at r2 r2'
  rw [← hu3'] at r3 r3'
  -- the `Y`-jumps
  have hfree : ∀ k, (l₁ < k ∧ k < l₂) ∨ (l₂ < k ∧ k < l₃) →
      k ∉ S.occIn (S.oppPartSet i j) y := by
    intro k hk hk'
    rw [hO] at hk'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
    omega
  have hs : ∀ k, l₁ ≤ k → k < l₃ → S.σ k = S.pairSign i j := fun k h1 h2 =>
    S.oppPart_sign hoP m1.1 m3.1 h1 h2
  have hy2 := S.oa_Y_jump x hq h12 p2.2.2.2.le (fun k h1 h2 => hs k h1 (by omega))
    (S.oa_X_zero_between hoP x hq hrest m1.1 m2.1 (fun k h1 h2 => hfree k (Or.inl ⟨h1, h2⟩)))
  have hy3 := S.oa_Y_jump x hq h23 p3.2.2.2.le (fun k h1 h2 => hs k (by omega) h2)
    (S.oa_X_zero_between hoP x hq hrest m2.1 m3.1 (fun k h1 h2 => hfree k (Or.inr ⟨h1, h2⟩)))
  have n1 : l₁ ∉ ({l₂, l₃} : Finset ℕ) := by simp; omega
  have n2 : l₂ ∉ ({l₃} : Finset ℕ) := by simp; omega
  rw [hO, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton,
    norm_sq_eq_inner_sq (S.norm_u x l₁) (q y)]
  simp only [oppF]
  rw [← x1, ← t1] at r2 r2'
  rw [← x1, ← t1]
  rw [← x2] at r2 r3 r3'
  rw [← t2] at r2' r3 r3'
  rw [← x3] at r3
  rw [← t3] at r3'
  have key := oa_triple_alg (s := S.pairSign i j)
    (by rcases he with h | h <;> rw [h] <;> norm_num) (Real.sq_sqrt (by norm_num))
    r2 r2' r3 r3' hy2 hy3
  linear_combination key

/-- The sum of `Φ`-summands over an antipodal pair, for a motion of `y`. -/
theorem opp_antipodal_sum {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) {y : V} {l l' : ℕ}
    (hll' : l < l') (hO : S.occIn (S.oppPartSet i j) y = {l, l'}) (hu : S.u0 l' = -S.u0 l)
    (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x))
    (hrest : ∀ z ∈ S.Ao, z ≠ y → q z = 0) :
    ∑ k ∈ S.occIn (S.oppPartSet i j) y, S.oppF x q k =
      2 / 3 * ⟪S.u x l, q y⟫_ℝ ^ 2 - 2 * ⟪Complex.I * S.u x l, q y⟫_ℝ ^ 2 := by
  have hoP := h.oppPair
  have hm : ∀ k ∈ ({l, l'} : Finset ℕ), k ∈ S.oppPartSet i j ∧ S.Occupies y k := by
    intro k hk; rw [← hO] at hk; exact (S.oa_mem_occIn).1 hk
  have m1 := hm l (by simp)
  have m2 := hm l' (by simp)
  have p1 := S.oa_part_le hoP m1.1
  have p2 := S.oa_part_le hoP m2.1
  have a1 : S.anc l = y := ((S.occupies_iff_anc p1.2.2.1 p1.2.2.2).1 m1.2).symm
  have a2 : S.anc l' = y := ((S.occupies_iff_anc p2.2.2.1 p2.2.2.2).1 m2.2).symm
  obtain ⟨x1, t1⟩ := S.oa_XT_occ x hq p1.2.2.2.le a1
  obtain ⟨x2, t2⟩ := S.oa_XT_occ x hq p2.2.2.2.le a2
  have hu' : S.u x l' = -S.u x l := by simp only [u, hu, mul_neg]
  rw [hu', inner_neg_left] at x2
  rw [hu', mul_neg, inner_neg_left] at t2
  have hfree : ∀ k, l < k → k < l' → k ∉ S.occIn (S.oppPartSet i j) y := by
    intro k h1 h2 hk'
    rw [hO] at hk'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
    omega
  have hy2 := S.oa_Y_jump x hq hll' p2.2.2.2.le
    (fun k h1 h2 => S.oppPart_sign hoP m1.1 m2.1 h1 h2)
    (S.oa_X_zero_between hoP x hq hrest m1.1 m2.1 hfree)
  rw [x1, x2, add_neg_cancel, mul_zero] at hy2
  have hY : S.Y x q l' = S.Y x q l := by
    have := mul_eq_zero.1 hy2
    rcases this with h0 | h0
    · exact absurd h0 (by positivity)
    · linarith
  rw [hO, Finset.sum_pair hll'.ne]
  simp only [oppF]
  rw [x1, t1, x2, t2, hY]
  ring

/-- **Lemma 7.3**, the conclusion of Lemma 6.8 (iii) for opposite pairs. -/
theorem opp_oneAnchor_forward {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) {y : V}
    (hy : y ∉ S.AP) (hT : S.FormsTriple (S.occIn (S.oppPartSet i j) y) (S.pairSign i j))
    (x : ι → ℝ) {v : ℂ} {q : V → ℂ} (hq : S.IsMotion x y v q) : S.PhiOpp i j x q = 0 := by
  obtain ⟨hqf, -, hrest⟩ := hq
  rw [S.opp_Phi_motion h hy x hqf hrest, S.opp_triple_sum h (S.σ_cases _) hT x hqf hrest]
  have h1 : S.pairSign i j * S.σ (j - 1) = 1 := S.oa_σ_sq (j - 1)
  rw [h1]
  ring

/-! ### Triples with gaps, and two anchors -/

theorem oa_Y_jump_gen (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {l l' : ℕ}
    (hll' : l < l') (hl' : l' ≤ S.m) {s : ℝ} (hs : ∀ k, l ≤ k → k < l' → S.σ k = s) :
    Real.sqrt 3 * (S.Y x q l - S.Y x q l') =
      s * (S.X x q l + S.X x q l' + 2 * ∑ k ∈ Ico (l + 1) l', S.X x q k) := by
  rw [S.oa_Y_telescope x hq hll'.le hl' hs, oa_sum_pair_eq _ hll']

/-- The data of a triple of participating positions of an anchor. -/
theorem opp_triple_data {i j : ℕ} (hoP : S.OppPair i j) {y : V} {e : ℝ}
    (he : e = 1 ∨ e = -1) (hT : S.FormsTriple (S.occIn (S.oppPartSet i j) y) e)
    (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) :
    ∃ l₁ l₂ l₃, l₁ < l₂ ∧ l₂ < l₃ ∧ S.occIn (S.oppPartSet i j) y = {l₁, l₂, l₃} ∧
      0 < l₁ ∧ l₃ < S.m ∧
      l₁ ∈ S.oppPartSet i j ∧ l₂ ∈ S.oppPartSet i j ∧ l₃ ∈ S.oppPartSet i j ∧
      S.X x q l₁ = ⟪S.u x l₁, q y⟫_ℝ ∧ S.T x q l₁ = ⟪Complex.I * S.u x l₁, q y⟫_ℝ ∧
      S.X x q l₂ = -(1 / 2) * S.X x q l₁ + e * (Real.sqrt 3 / 2) * S.T x q l₁ ∧
      S.T x q l₂ = -(1 / 2) * S.T x q l₁ - e * (Real.sqrt 3 / 2) * S.X x q l₁ ∧
      S.X x q l₃ = -(1 / 2) * S.X x q l₂ + e * (Real.sqrt 3 / 2) * S.T x q l₂ ∧
      S.T x q l₃ = -(1 / 2) * S.T x q l₂ - e * (Real.sqrt 3 / 2) * S.X x q l₂ := by
  obtain ⟨l₁, l₂, l₃, h12, h23, hO, hu2, hu3⟩ := hT
  have hm : ∀ l ∈ ({l₁, l₂, l₃} : Finset ℕ), l ∈ S.oppPartSet i j ∧ S.Occupies y l := by
    intro l hl; rw [← hO] at hl; exact (S.oa_mem_occIn).1 hl
  have m1 := hm l₁ (by simp)
  have m2 := hm l₂ (by simp)
  have m3 := hm l₃ (by simp)
  have p1 := S.oa_part_le hoP m1.1
  have p2 := S.oa_part_le hoP m2.1
  have p3 := S.oa_part_le hoP m3.1
  have a1 : S.anc l₁ = y := ((S.occupies_iff_anc p1.2.2.1 p1.2.2.2).1 m1.2).symm
  have a2 : S.anc l₂ = y := ((S.occupies_iff_anc p2.2.2.1 p2.2.2.2).1 m2.2).symm
  have a3 : S.anc l₃ = y := ((S.occupies_iff_anc p3.2.2.1 p3.2.2.2).1 m3.2).symm
  obtain ⟨x1, t1⟩ := S.oa_XT_occ x hq p1.2.2.2.le a1
  obtain ⟨x2, t2⟩ := S.oa_XT_occ x hq p2.2.2.2.le a2
  obtain ⟨x3, t3⟩ := S.oa_XT_occ x hq p3.2.2.2.le a3
  have hu2' : S.u x l₂ = rot (e * (2 * Real.pi / 3)) * S.u x l₁ := by
    simp only [u, hu2]; ring
  have hu3' : S.u x l₃ = rot (e * (2 * Real.pi / 3)) * S.u x l₂ := by
    simp only [u, hu3]; ring
  obtain ⟨r2, r2'⟩ := oa_inner_rot_third he (S.u x l₁) (q y)
  obtain ⟨r3, r3'⟩ := oa_inner_rot_third he (S.u x l₂) (q y)
  rw [← hu2'] at r2 r2'
  rw [← hu3'] at r3 r3'
  refine ⟨l₁, l₂, l₃, h12, h23, hO, p1.2.2.1, p3.2.2.2, m1.1, m2.1, m3.1, x1, t1, ?_, ?_, ?_, ?_⟩
  · rw [x2, x1, t1]; exact r2
  · rw [t2, x1, t1]; exact r2'
  · rw [x3, x2, t2]; exact r3
  · rw [t3, x2, t2]; exact r3'

/-- The sums of `X` and of `T` over a triple vanish. -/
theorem opp_triple_sumXT {i j : ℕ} (hoP : S.OppPair i j) {y : V} {e : ℝ}
    (he : e = 1 ∨ e = -1) (hT : S.FormsTriple (S.occIn (S.oppPartSet i j) y) e)
    (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) :
    ∑ k ∈ S.occIn (S.oppPartSet i j) y, S.X x q k = 0 ∧
      ∑ k ∈ S.occIn (S.oppPartSet i j) y, S.T x q k = 0 := by
  obtain ⟨l₁, l₂, l₃, h12, h23, hO, -, -, -, -, -, -, -, r2, r2', r3, r3'⟩ :=
    S.opp_triple_data hoP he hT x hq
  have n1 : l₁ ∉ ({l₂, l₃} : Finset ℕ) := by simp; omega
  have n2 : l₂ ∉ ({l₃} : Finset ℕ) := by simp; omega
  rw [hO, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton,
    Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton, ← add_assoc, ← add_assoc]
  exact oa_triple_sum_alg (by rcases he with h | h <;> rw [h] <;> norm_num)
    (Real.sq_sqrt (by norm_num)) r2 r2' r3 r3'

/-- The sum of `Φ`-summands over a triple, when the `X`-sums over the gaps vanish. -/
theorem opp_triple_sum_gen {i j : ℕ} (hoP : S.OppPair i j) {y : V} {e : ℝ}
    (he : e = 1 ∨ e = -1) (hT : S.FormsTriple (S.occIn (S.oppPartSet i j) y) e)
    (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x))
    (hgap : ∀ l ∈ S.occIn (S.oppPartSet i j) y, ∀ l' ∈ S.occIn (S.oppPartSet i j) y, l < l' →
      (∀ k ∈ S.occIn (S.oppPartSet i j) y, k ≤ l ∨ l' ≤ k) →
      ∑ k ∈ Ico (l + 1) l', S.X x q k = 0) :
    ∑ k ∈ S.occIn (S.oppPartSet i j) y, S.oppF x q k = (S.pairSign i j * e - 1) * ‖q y‖ ^ 2 := by
  obtain ⟨l₁, l₂, l₃, h12, h23, hO, -, hl3, m1, -, m3, x1, t1, r2, r2', r3, r3'⟩ :=
    S.opp_triple_data hoP he hT x hq
  have hmem : ∀ l ∈ ({l₁, l₂, l₃} : Finset ℕ), l ∈ S.occIn (S.oppPartSet i j) y :=
    fun l hl => by rw [hO]; exact hl
  have hs : ∀ k, l₁ ≤ k → k < l₃ → S.σ k = S.pairSign i j := fun k h1 h2 =>
    S.oppPart_sign hoP m1 m3 h1 h2
  have hy2 := S.oa_Y_jump_gen x hq h12 (by omega) (fun k h1 h2 => hs k h1 (by omega))
  have hy3 := S.oa_Y_jump_gen x hq h23 hl3.le (fun k h1 h2 => hs k (by omega) h2)
  rw [hgap l₁ (hmem _ (by simp)) l₂ (hmem _ (by simp)) h12
    (fun k hk => by rw [hO] at hk; simp at hk; omega), mul_zero, add_zero] at hy2
  rw [hgap l₂ (hmem _ (by simp)) l₃ (hmem _ (by simp)) h23
    (fun k hk => by rw [hO] at hk; simp at hk; omega), mul_zero, add_zero] at hy3
  have n1 : l₁ ∉ ({l₂, l₃} : Finset ℕ) := by simp; omega
  have n2 : l₂ ∉ ({l₃} : Finset ℕ) := by simp; omega
  rw [hO, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton,
    norm_sq_eq_inner_sq (S.norm_u x l₁) (q y), ← x1, ← t1]
  simp only [oppF]
  have key := oa_triple_alg (s := S.pairSign i j)
    (by rcases he with h | h <;> rw [h] <;> norm_num) (Real.sq_sqrt (by norm_num))
    r2 r2' r3 r3' hy2 hy3
  linear_combination key

/-- An anchor whose participating positions form a triple occupies no other position. -/
theorem oa_occ_triple {O : Finset ℕ} {y : V} {e : ℝ} (hT : S.FormsTriple (S.occIn O y) e)
    {k : ℕ} (hk : S.Occupies y k) : k ∈ S.occIn O y := by
  obtain ⟨l₁, l₂, l₃, h12, h23, hO, -, -⟩ := hT
  have hm : ∀ l ∈ ({l₁, l₂, l₃} : Finset ℕ), S.Occupies y l := by
    intro l hl; rw [← hO] at hl; exact ((S.oa_mem_occIn).1 hl).2
  have o1 := hm l₁ (by simp)
  have o2 := hm l₂ (by simp)
  have o3 := hm l₃ (by simp)
  have hadj : ∀ l, S.Occupies y l → S.s l ∈ G.neighborFinset y := fun l hl => by
    rw [SimpleGraph.mem_neighborFinset]; exact (mem_N_iff.1 hl.2).1.symm
  have hsub : ({S.s l₁, S.s l₂, S.s l₃} : Finset V) ⊆ G.neighborFinset y := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [hadj _ o1, hadj _ o2, hadj _ o3]
  have hinj : ∀ {l l'}, S.Occupies y l → S.Occupies y l' → S.s l = S.s l' → l = l' :=
    fun hl hl' he => S.s_injOn _ hl.1 _ hl'.1 he
  have hcard : ({S.s l₁, S.s l₂, S.s l₃} : Finset V).card = 3 := by
    rw [Finset.card_eq_three]
    refine ⟨_, _, _, fun he => ?_, fun he => ?_, fun he => ?_, rfl⟩
    · have := hinj o1 o2 he; omega
    · have := hinj o1 o3 he; omega
    · have := hinj o2 o3 he; omega
  have heq := Finset.eq_of_subset_of_card_le hsub
    (by rw [hcard, SimpleGraph.card_neighborFinset_eq_degree, S.cubic.cubic y])
  have hk' : S.s k ∈ ({S.s l₁, S.s l₂, S.s l₃} : Finset V) := by rw [heq]; exact hadj k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk'
  rw [hO]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rcases hk' with e | e | e
  · exact Or.inl (hinj hk o1 e)
  · exact Or.inr (Or.inl (hinj hk o2 e))
  · exact Or.inr (Or.inr (hinj hk o3 e))

/-- A gap sum of `X` vanishes if the other triple lies entirely inside or outside the gap. -/
theorem oa_gap_sum (x : ι → ℝ) (q : V → ℂ) {O O' : Finset ℕ}
    (hX0 : ∀ k ≤ S.m, k ∉ O → k ∉ O' → S.X x q k = 0) (hsX' : ∑ k ∈ O', S.X x q k = 0)
    {l l' : ℕ} (hl' : l' ≤ S.m) (hcons : ∀ k ∈ O, k ≤ l ∨ l' ≤ k)
    (hcase : (∀ k ∈ O', ¬ (l < k ∧ k < l')) ∨ (∀ k ∈ O', l < k ∧ k < l')) :
    ∑ k ∈ Ico (l + 1) l', S.X x q k = 0 := by
  have hsub : O'.filter (fun k => l < k ∧ k < l') ⊆ Ico (l + 1) l' := by
    intro k hk
    simp only [Finset.mem_filter] at hk
    simp only [Finset.mem_Ico]
    omega
  have hzero : ∀ k ∈ Ico (l + 1) l', k ∉ O'.filter (fun k => l < k ∧ k < l') →
      S.X x q k = 0 := by
    intro k hk hnk
    simp only [Finset.mem_Ico] at hk
    refine hX0 k (by omega) (fun hkO => ?_) (fun hkO' => hnk ?_)
    · have := hcons k hkO; omega
    · simp only [Finset.mem_filter]; exact ⟨hkO', by omega, by omega⟩
  rw [← Finset.sum_subset hsub hzero]
  exact oa_sum_filter_cases _ O' _ hsX' hcase

/-- **Lemma 7.3**, the last assertion of Lemma 6.8 for opposite pairs. -/
theorem opp_oneAnchor_nonzero {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) {y : V}
    (hy : y ∉ S.AP)
    (hAR : S.FormsAntipodal (S.occIn (S.oppPartSet i j) y) ∨
      S.FormsTriple (S.occIn (S.oppPartSet i j) y) (-S.pairSign i j)) :
    Generic (fun x => ∃ q, S.IsMotion x y (q y) q ∧ S.PhiOpp i j x q ≠ 0) := by
  have hoP := h.oppPair
  have hps : S.pairSign i j = 1 ∨ S.pairSign i j = -1 := S.σ_cases (j - 1)
  have hps0 : S.pairSign i j ≠ 0 := S.oa_σ_ne_zero (j - 1)
  rcases hAR with hA | hR
  · obtain ⟨l, l', hll', hO, hu⟩ := hA
    have hm : ∀ k ∈ ({l, l'} : Finset ℕ), k ∈ S.oppPartSet i j ∧ S.Occupies y k := by
      intro k hk; rw [← hO] at hk; exact (S.oa_mem_occIn).1 hk
    have m1 := hm l (by simp)
    have m2 := hm l' (by simp)
    have p1 := S.oa_part_le hoP m1.1
    have p2 := S.oa_part_le hoP m2.1
    have a1 : S.anc l = y := ((S.occupies_iff_anc p1.2.2.1 p1.2.2.2).1 m1.2).symm
    have hyAo : y ∈ S.Ao := by rw [← a1]; exact S.anc_mem_Ao p1.2.2.2.le
    have hval : ∀ x q, S.IsMotion x y (q y) q → S.PhiOpp i j x q =
        -S.pairSign i j *
          (2 / 3 * ⟪S.u x l, q y⟫_ℝ ^ 2 - 2 * ⟪Complex.I * S.u x l, q y⟫_ℝ ^ 2) := by
      intro x q hq
      rw [S.opp_Phi_motion h hy x hq.1 hq.2.2, S.opp_antipodal_sum h hll' hO hu x hq.1 hq.2.2]
    by_cases hT : ∃ t ∈ Tset G S.A, G.Adj y t
    · obtain ⟨t, htT, hyt⟩ := hT
      have hts : ∀ k ≤ S.m, S.s k ≠ t := by
        intro k hk hkt
        have h0 := (S.s_mem_Tset_iff hk).1 (by rw [hkt]; exact htT)
        have hN : y ∈ N G S.A (S.s k) :=
          mem_N_iff.2 ⟨by rw [hkt]; exact hyt.symm, S.Ao_subset hyAo⟩
        apply hy
        rcases h0 with rfl | rfl
        · rw [S.N_zero] at hN
          simp only [AP, Finset.mem_insert, Finset.mem_singleton] at hN ⊢
          tauto
        · rw [S.N_last] at hN
          simp only [AP, Finset.mem_insert, Finset.mem_singleton] at hN ⊢
          tauto
      obtain ⟨ψ, hψ, c, hc, hpc⟩ := S.T_phase t htT hts
      have huniq : ∀ t' ∈ Tset G S.A, G.Adj y t' → t' = t := by
        intro t' ht' hyt'
        have hsub : ({S.s l, S.s l', t} : Finset V) ⊆ G.neighborFinset y := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl | rfl
          · exact (mem_N_iff.1 m1.2.2).1.symm
          · exact (mem_N_iff.1 m2.2.2).1.symm
          · exact hyt
        have hcard : ({S.s l, S.s l', t} : Finset V).card = 3 := by
          rw [Finset.card_eq_three]
          refine ⟨S.s l, S.s l', t, fun he => ?_, hts l p1.2.2.2.le, hts l' p2.2.2.2.le, rfl⟩
          have := S.s_injOn l p1.2.2.2.le l' p2.2.2.2.le he
          omega
        have heq := Finset.eq_of_subset_of_card_le hsub
          (by rw [hcard, SimpleGraph.card_neighborFinset_eq_degree, S.cubic.cubic y])
        have ht'm : t' ∈ ({S.s l, S.s l', t} : Finset V) := by
          rw [heq, SimpleGraph.mem_neighborFinset]; exact hyt'
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht'm
        rcases ht'm with e | e | e
        · exfalso; rw [e] at ht'
          have := (S.s_mem_Tset_iff p1.2.2.2.le).1 ht'; omega
        · exfalso; rw [e] at ht'
          have := (S.s_mem_Tset_iff p2.2.2.2.le).1 ht'; omega
        · exact e
      -- the analytic function
      set K1 := (conj (S.u0 l) * (Complex.I * c)).re with hK1
      set K2 := (conj (S.u0 l) * (Complex.I * c)).im with hK2
      set K3 := (conj (Complex.I * S.u0 l) * (Complex.I * c)).re with hK3
      set K4 := (conj (Complex.I * S.u0 l) * (Complex.I * c)).im with hK4
      have hfa : ∀ x : ι → ℝ, ⟪S.u x l, Complex.I * S.p0 x t⟫_ℝ =
          Real.cos (x ψ - x S.φ) * K1 - Real.sin (x ψ - x S.φ) * K2 := by
        intro x
        rw [hpc x, show Complex.I * (rot (x ψ) * c) = rot (x ψ) * (Complex.I * c) by ring]
        exact oa_inner_rot_rot _ _ _ _
      have hfb : ∀ x : ι → ℝ, ⟪Complex.I * S.u x l, Complex.I * S.p0 x t⟫_ℝ =
          Real.cos (x ψ - x S.φ) * K3 - Real.sin (x ψ - x S.φ) * K4 := by
        intro x
        rw [hpc x, show Complex.I * (rot (x ψ) * c) = rot (x ψ) * (Complex.I * c) by ring,
          show Complex.I * S.u x l = rot (x S.φ) * (Complex.I * S.u0 l) by simp only [u]; ring]
        exact oa_inner_rot_rot _ _ _ _
      set f : (ι → ℝ) → ℝ := fun x =>
        2 / 3 * ⟪S.u x l, Complex.I * S.p0 x t⟫_ℝ ^ 2 -
          2 * ⟪Complex.I * S.u x l, Complex.I * S.p0 x t⟫_ℝ ^ 2 with hfdef
      have hfeq : f = fun x => 2 / 3 * (Real.cos (x ψ - x S.φ) * K1 -
          Real.sin (x ψ - x S.φ) * K2) ^ 2 -
          2 * (Real.cos (x ψ - x S.φ) * K3 - Real.sin (x ψ - x S.φ) * K4) ^ 2 := by
        funext x; simp only [hfdef, hfa, hfb]
      have hθ : ∀ x : ι → ℝ, AnalyticAt ℝ (fun x : ι → ℝ => x ψ - x S.φ) x := fun x =>
        ((analyticOnNhd_coord ψ) x trivial).sub ((analyticOnNhd_coord S.φ) x trivial)
      have hf : AnalyticOnNhd ℝ f Set.univ := by
        rw [hfeq]
        intro x _
        have hcos : AnalyticAt ℝ (fun x : ι → ℝ => Real.cos (x ψ - x S.φ)) x :=
          Real.analyticAt_cos.comp (hθ x)
        have hsin : AnalyticAt ℝ (fun x : ι → ℝ => Real.sin (x ψ - x S.φ)) x :=
          Real.analyticAt_sin.comp (hθ x)
        have hA := (hcos.mul (analyticAt_const (v := K1))).sub
          (hsin.mul (analyticAt_const (v := K2)))
        have hB := (hcos.mul (analyticAt_const (v := K3))).sub
          (hsin.mul (analyticAt_const (v := K4)))
        exact ((analyticAt_const (v := (2 / 3 : ℝ))).mul (hA.pow 2)).sub
          ((analyticAt_const (v := (2 : ℝ))).mul (hB.pow 2))
      have hne : ∃ x, f x ≠ 0 := by
        classical
        by_contra hcon
        push Not at hcon
        have n1 : K1 ^ 2 + K2 ^ 2 = 1 := by
          simp only [hK1, hK2]
          refine re_sq_add_im_sq ?_
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_I, S.norm_u0, hc]; ring
        have n2 : K3 ^ 2 + K4 ^ 2 = 1 := by
          simp only [hK3, hK4]
          refine re_sq_add_im_sq ?_
          rw [norm_mul, norm_mul, Complex.norm_conj, norm_mul, Complex.norm_I, S.norm_u0, hc]
          ring
        have e0 := hcon 0
        rw [hfeq] at e0
        simp only [Pi.zero_apply, sub_self, Real.cos_zero, Real.sin_zero] at e0
        have e1 := hcon (Pi.single ψ (Real.pi / 2))
        rw [hfeq] at e1
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hψ.symm, sub_zero, Real.cos_pi_div_two,
          Real.sin_pi_div_two] at e1
        have : (2 / 3 - 2 : ℝ) = 0 := by
          linear_combination e0 + e1 - 2 / 3 * n1 + 2 * n2
        norm_num at this
      refine ((S.extendsAt_generic.and S.loadExtAt_generic).and
        (Generic.of_analytic hf hne)).mono ?_
      rintro x ⟨⟨hx, hx'⟩, hfx⟩
      have hv : Complex.I * S.p0 x t ∈ S.velSpace x y := by
        intro t' ht' hyt'
        rw [huniq t' ht' hyt']
        exact oa_inner_I_self _
      obtain ⟨q, hq, -⟩ := S.exists_motion hx hx' hyAo hv 0
      have hqy : q y = Complex.I * S.p0 x t := hq.2.1
      have hq' : S.IsMotion x y (q y) q := by rw [hqy]; exact hq
      refine ⟨q, hq', ?_⟩
      rw [hval x q hq', hqy]
      exact mul_ne_zero (neg_ne_zero.2 hps0) hfx
    · push Not at hT
      refine (S.extendsAt_generic.and S.loadExtAt_generic).mono ?_
      rintro x ⟨hx, hx'⟩
      have hv : S.u x l ∈ S.velSpace x y := fun t ht hyt => absurd hyt (hT t ht)
      obtain ⟨q, hq, -⟩ := S.exists_motion hx hx' hyAo hv 0
      have hqy : q y = S.u x l := hq.2.1
      have hq' : S.IsMotion x y (q y) q := by rw [hqy]; exact hq
      refine ⟨q, hq', ?_⟩
      rw [hval x q hq', hqy, oa_inner_self_I, real_inner_self_eq_norm_sq, S.norm_u]
      norm_num
      exact hps0
  · obtain ⟨l₁, l₂, l₃, h12, h23, hO, -, -⟩ := id hR
    have hm : ∀ k ∈ ({l₁, l₂, l₃} : Finset ℕ), k ∈ S.oppPartSet i j ∧ S.Occupies y k := by
      intro k hk; rw [← hO] at hk; exact (S.oa_mem_occIn).1 hk
    have m1 := hm l₁ (by simp)
    have m2 := hm l₂ (by simp)
    have m3 := hm l₃ (by simp)
    have p1 := S.oa_part_le hoP m1.1
    have p3 := S.oa_part_le hoP m3.1
    have a1 : S.anc l₁ = y := ((S.occupies_iff_anc p1.2.2.1 p1.2.2.2).1 m1.2).symm
    have hyAo : y ∈ S.Ao := by rw [← a1]; exact S.anc_mem_Ao p1.2.2.2.le
    have hfree := S.isFree_of_three h12 h23 p1.2.2.1 p3.2.2.2 m1.2 m2.2 m3.2
    have he : -S.pairSign i j = 1 ∨ -S.pairSign i j = -1 := by
      rcases hps with h1 | h1
      · right; rw [h1]
      · left; rw [h1, neg_neg]
    refine (S.extendsAt_generic.and S.loadExtAt_generic).mono ?_
    rintro x ⟨hx, hx'⟩
    obtain ⟨q, hq, -⟩ := S.exists_motion hx hx' hyAo (v := 1)
      (by rw [S.velSpace_eq_univ_of_isFree x hfree]; trivial) 0
    have hq' : S.IsMotion x y (q y) q := by rw [hq.2.1]; exact hq
    refine ⟨q, hq', ?_⟩
    rw [S.opp_Phi_motion h hy x hq.1 hq.2.2, S.opp_triple_sum h he hR x hq.1 hq.2.2, hq.2.1,
      norm_one, one_pow, mul_one]
    have h1 : S.pairSign i j * S.pairSign i j = 1 := S.oa_σ_sq (j - 1)
    have : -S.pairSign i j * (S.pairSign i j * -S.pairSign i j - 1) = 2 * S.pairSign i j := by
      linear_combination (S.pairSign i j) * h1
    rw [this]
    exact mul_ne_zero two_ne_zero hps0

/-- A gap sum of `X`, as a sum over the positions of the other anchor inside the gap. -/
theorem oa_gap_eq (x : ι → ℝ) (q : V → ℂ) {O O' : Finset ℕ}
    (hX0 : ∀ k ≤ S.m, k ∉ O → k ∉ O' → S.X x q k = 0)
    {l l' : ℕ} (hl' : l' ≤ S.m) (hcons : ∀ k ∈ O, k ≤ l ∨ l' ≤ k) :
    ∑ k ∈ Ico (l + 1) l', S.X x q k = ∑ k ∈ O', if l < k ∧ k < l' then S.X x q k else 0 := by
  have hsub : O'.filter (fun k => l < k ∧ k < l') ⊆ Ico (l + 1) l' := by
    intro k hk
    simp only [Finset.mem_filter] at hk
    simp only [Finset.mem_Ico]
    omega
  have hzero : ∀ k ∈ Ico (l + 1) l', k ∉ O'.filter (fun k => l < k ∧ k < l') →
      S.X x q k = 0 := by
    intro k hk hnk
    simp only [Finset.mem_Ico] at hk
    refine hX0 k (by omega) (fun hkO => ?_) (fun hkO' => hnk ?_)
    · have := hcons k hkO; omega
    · simp only [Finset.mem_filter]; exact ⟨hkO', by omega, by omega⟩
  rw [← Finset.sum_subset hsub hzero, Finset.sum_filter]

theorem oa_anc_of_mem {i j : ℕ} (hoP : S.OppPair i j) {y : V} {k : ℕ}
    (hk : k ∈ S.occIn (S.oppPartSet i j) y) : S.anc k = y := by
  have h1 := (S.oa_mem_occIn).1 hk
  have p := S.oa_part_le hoP h1.1
  exact ((S.occupies_iff_anc p.2.2.1 p.2.2.2).1 h1.2).symm

/-- The sum of `Φ`-summands over a forward triple of `y`, when `X` vanishes off it and off a
disjoint set `O'`. -/
theorem opp_triple_sum_two {i j : ℕ} (hoP : S.OppPair i j) {y : V}
    (hT : S.FormsTriple (S.occIn (S.oppPartSet i j) y) (S.pairSign i j))
    (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) (O' : Finset ℕ)
    (hdisj : Disjoint (S.occIn (S.oppPartSet i j) y) O')
    (hX0 : ∀ k ≤ S.m, k ∉ S.occIn (S.oppPartSet i j) y → k ∉ O' → S.X x q k = 0) :
    ∑ k ∈ S.occIn (S.oppPartSet i j) y, S.oppF x q k =
      -(4 * S.pairSign i j * Real.sqrt 3 / 3) *
        ∑ s ∈ O', ∑ r ∈ S.occIn (S.oppPartSet i j) y,
          (if s < r then S.X x q s * S.T x q r else 0) := by
  have hps : S.pairSign i j = 1 ∨ S.pairSign i j = -1 := S.σ_cases (j - 1)
  obtain ⟨-, hsT⟩ := S.opp_triple_sumXT hoP hps hT x hq
  obtain ⟨l₁, l₂, l₃, h12, h23, hO, -, hl3, m1, -, m3, x1, t1, r2, r2', r3, r3'⟩ :=
    S.opp_triple_data hoP hps hT x hq
  have hs : ∀ k, l₁ ≤ k → k < l₃ → S.σ k = S.pairSign i j := fun k h1 h2 =>
    S.oppPart_sign hoP m1 m3 h1 h2
  have hy2 := S.oa_Y_jump_gen x hq h12 (by omega) (fun k h1 h2 => hs k h1 (by omega))
  have hy3 := S.oa_Y_jump_gen x hq h23 hl3.le (fun k h1 h2 => hs k (by omega) h2)
  have hg1 := S.oa_gap_eq x q hX0 (l := l₁) (l' := l₂) (by omega)
    (fun k hk => by rw [hO] at hk; simp at hk; omega)
  have hg2 := S.oa_gap_eq x q hX0 (l := l₂) (l' := l₃) (by omega)
    (fun k hk => by rw [hO] at hk; simp at hk; omega)
  have n1 : l₁ ∉ ({l₂, l₃} : Finset ℕ) := by simp; omega
  have n2 : l₂ ∉ ({l₃} : Finset ℕ) := by simp; omega
  have key := oa_triple_alg_gap (s := S.pairSign i j)
    (by rcases hps with h | h <;> rw [h] <;> norm_num) (Real.sq_sqrt (by norm_num))
    r2 r2' r3 r3' hy2 hy3
  have hsq : S.pairSign i j * S.pairSign i j = 1 := S.oa_σ_sq (j - 1)
  rw [hsq, sub_self, zero_mul, zero_sub, hg1, hg2] at key
  rw [hO, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton] at hsT
  have hin : ∀ s ∈ O', ∑ r ∈ S.occIn (S.oppPartSet i j) y,
      (if s < r then S.X x q s * S.T x q r else 0) =
      (if l₁ < s ∧ s < l₂ then S.X x q s else 0) * S.T x q l₂ +
        ((if l₁ < s ∧ s < l₂ then S.X x q s else 0) +
          (if l₂ < s ∧ s < l₃ then S.X x q s else 0)) * S.T x q l₃ := by
    intro s hs'
    have hsO : s ∉ S.occIn (S.oppPartSet i j) y := fun h => Finset.disjoint_left.1 hdisj h hs'
    rw [hO] at hsO
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hsO
    rw [hO, Finset.sum_insert n1, Finset.sum_insert n2, Finset.sum_singleton]
    obtain ⟨hs1, hs2, hs3⟩ := hsO
    split_ifs <;> first | omega | ring1 | linear_combination (S.X x q s) * hsT
  rw [Finset.sum_congr rfl hin, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    Finset.sum_add_distrib, hO, Finset.sum_insert n1, Finset.sum_insert n2,
    Finset.sum_singleton]
  simp only [oppF]
  linear_combination key

/-- The value of `Φ` on a motion of two anchors with forward triples:
`3Φ = 4√3 Q + 8σ N` with `Q = Σ (X_r T_s or X_s T_r)` and `N = Σ_{adjacent} X_r X_s`. -/
theorem opp_two_value {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) {y y' : V}
    (hne : y ≠ y') (hy : y ∉ S.AP) (hy' : y' ∉ S.AP)
    (hO : S.FormsTriple (S.occIn (S.oppPartSet i j) y) (S.pairSign i j))
    (hO' : S.FormsTriple (S.occIn (S.oppPartSet i j) y') (S.pairSign i j))
    (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x))
    (hrest : ∀ z ∈ S.Ao, z ≠ y → z ≠ y' → q z = 0) :
    3 * S.PhiOpp i j x q =
      4 * Real.sqrt 3 * ∑ r ∈ S.occIn (S.oppPartSet i j) y, ∑ s ∈ S.occIn (S.oppPartSet i j) y',
          (if r < s then S.X x q r * S.T x q s else S.X x q s * S.T x q r) +
        8 * S.pairSign i j * ∑ r ∈ S.occIn (S.oppPartSet i j) y,
          ∑ s ∈ S.occIn (S.oppPartSet i j) y',
            ((if r + 1 = s then S.X x q r * S.X x q s else 0) +
              (if s + 1 = r then S.X x q r * S.X x q s else 0)) := by
  have hjm := h.le_m
  have hoP := h.oppPair
  have hps : S.pairSign i j = 1 ∨ S.pairSign i j = -1 := S.σ_cases (j - 1)
  have hz : ∀ k ≤ S.m, S.anc k ≠ y → S.anc k ≠ y' → S.X x q k = 0 ∧ S.T x q k = 0 :=
    fun k hk h1 h2 => S.oa_XT_zero x hq hk (hrest _ (S.anc_mem_Ao hk) h1 h2)
  have hocc : ∀ k ≤ S.m, S.anc k = y → k ∈ S.occIn (S.oppPartSet i j) y := fun k hk hya =>
    S.oa_occ_triple hO ⟨hk, by rw [← hya]; exact S.anc_mem_N hk⟩
  have hocc' : ∀ k ≤ S.m, S.anc k = y' → k ∈ S.occIn (S.oppPartSet i j) y' := fun k hk hya =>
    S.oa_occ_triple hO' ⟨hk, by rw [← hya]; exact S.anc_mem_N hk⟩
  have hX0 : ∀ k ≤ S.m, k ∉ S.occIn (S.oppPartSet i j) y →
      k ∉ S.occIn (S.oppPartSet i j) y' → S.X x q k = 0 := fun k hk h1 h2 =>
    (hz k hk (fun e => h1 (hocc k hk e)) (fun e => h2 (hocc' k hk e))).1
  have hdisj : Disjoint (S.occIn (S.oppPartSet i j) y) (S.occIn (S.oppPartSet i j) y') := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    exact hne ((S.oa_anc_of_mem hoP hk).symm.trans (S.oa_anc_of_mem hoP hk'))
  have hs1 := S.opp_triple_sum_two hoP hO x hq _ hdisj hX0
  have hs2 := S.opp_triple_sum_two hoP hO' x hq _ hdisj.symm (fun k hk h1 h2 => hX0 k hk h2 h1)
  -- the weighted sum splits into the two triples
  have hF : ∀ k ∈ Icc i j, S.oppF x q k =
      (if S.anc k = y then S.oppF x q k else 0) + (if S.anc k = y' then S.oppF x q k else 0) := by
    intro k hk
    have hk' := (Finset.mem_Icc.1 hk).2
    by_cases h1 : S.anc k = y
    · simp only [h1, hne, ↓reduceIte, add_zero]
    · by_cases h2 : S.anc k = y'
      · simp only [h2, hne.symm, ↓reduceIte, zero_add]
      · obtain ⟨e1, e2⟩ := hz k (by omega) h1 h2
        simp only [h1, h2, ↓reduceIte, add_zero, oppF, e1, e2]
        ring
  have hw : ∑ k ∈ Icc i j, S.weight 0 1 i j k * S.oppF x q k =
      -S.pairSign i j * ∑ k ∈ S.occIn (S.oppPartSet i j) y, S.oppF x q k +
        -S.pairSign i j * ∑ k ∈ S.occIn (S.oppPartSet i j) y', S.oppF x q k := by
    rw [Finset.sum_congr rfl (fun k hk => by rw [hF k hk, mul_add]), Finset.sum_add_distrib,
      S.opp_sum_weight_occ h hy _ (fun k _ hk => by simp only [hk, ↓reduceIte]),
      S.opp_sum_weight_occ h hy' _ (fun k _ hk => by simp only [hk, ↓reduceIte])]
    congr 2
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [S.oa_anc_of_mem hoP hk]
      simp
    · refine Finset.sum_congr rfl fun k hk => ?_
      rw [S.oa_anc_of_mem hoP hk]
      simp
  -- the two halves of `Q`
  have hQ : ∑ r ∈ S.occIn (S.oppPartSet i j) y, ∑ s ∈ S.occIn (S.oppPartSet i j) y',
      (if r < s then S.X x q r * S.T x q s else S.X x q s * S.T x q r) =
      ∑ s ∈ S.occIn (S.oppPartSet i j) y', ∑ r ∈ S.occIn (S.oppPartSet i j) y,
          (if s < r then S.X x q s * S.T x q r else 0) +
        ∑ s ∈ S.occIn (S.oppPartSet i j) y, ∑ r ∈ S.occIn (S.oppPartSet i j) y',
          (if s < r then S.X x q s * S.T x q r else 0) := by
    rw [Finset.sum_comm (s := S.occIn (S.oppPartSet i j) y'), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hrs : r ≠ s := fun e => Finset.disjoint_left.1 hdisj hr (e ▸ hs)
    split_ifs <;> first | omega | ring1
  -- the cross sum
  have hsub : ∀ {y₀ : V}, S.occIn (S.oppPartSet i j) y₀ ⊆ Ico i j := fun {y₀} k hk => by
    have := S.oa_part_le hoP ((S.oa_mem_occIn).1 hk).1
    rw [Finset.mem_Ico]; omega
  have hkey : ∀ k ∈ Ico i j, S.σ k * S.X x q k * S.X x q (k + 1) =
      S.pairSign i j * ((if k ∈ S.occIn (S.oppPartSet i j) y then
          (if k + 1 ∈ S.occIn (S.oppPartSet i j) y' then S.X x q k * S.X x q (k + 1) else 0)
          else 0) +
        (if k ∈ S.occIn (S.oppPartSet i j) y' then
          (if k + 1 ∈ S.occIn (S.oppPartSet i j) y then S.X x q (k + 1) * S.X x q k else 0)
          else 0)) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hsig : ∀ {y₁ y₂ : V}, k ∈ S.occIn (S.oppPartSet i j) y₁ →
        k + 1 ∈ S.occIn (S.oppPartSet i j) y₂ → S.σ k = S.pairSign i j := fun a b =>
      S.oppPart_sign hoP ((S.oa_mem_occIn).1 a).1 ((S.oa_mem_occIn).1 b).1 le_rfl (by omega)
    have hgap : ∀ {y₁ : V}, k ∈ S.occIn (S.oppPartSet i j) y₁ →
        k + 1 ∉ S.occIn (S.oppPartSet i j) y₁ := fun a b => by
      have := S.gap_three ((S.oa_mem_occIn).1 a).2 ((S.oa_mem_occIn).1 b).2 (by omega)
      omega
    by_cases a : k ∈ S.occIn (S.oppPartSet i j) y
    · have na : k ∉ S.occIn (S.oppPartSet i j) y' := fun a' => Finset.disjoint_left.1 hdisj a a'
      have nb := hgap a
      by_cases b : k + 1 ∈ S.occIn (S.oppPartSet i j) y'
      · rw [hsig a b]
        simp only [a, b, na, ↓reduceIte, add_zero]
        ring
      · rw [hX0 (k + 1) (by omega) nb b]
        simp only [a, b, na, ↓reduceIte, add_zero, mul_zero]
    · by_cases a' : k ∈ S.occIn (S.oppPartSet i j) y'
      · have nb := hgap a'
        by_cases b : k + 1 ∈ S.occIn (S.oppPartSet i j) y
        · rw [hsig a' b]
          simp only [a, a', b, ↓reduceIte, zero_add]
          ring
        · rw [hX0 (k + 1) (by omega) b nb]
          simp only [a, a', b, ↓reduceIte, add_zero, mul_zero]
      · rw [hX0 k (by omega) a a']
        simp only [a, a', ↓reduceIte, add_zero, mul_zero, zero_mul]
  have hcross : ∑ k ∈ Ico i j, S.σ k * S.X x q k * S.X x q (k + 1) =
      S.pairSign i j * ∑ r ∈ S.occIn (S.oppPartSet i j) y,
          ∑ s ∈ S.occIn (S.oppPartSet i j) y',
            ((if r + 1 = s then S.X x q r * S.X x q s else 0) +
              (if s + 1 = r then S.X x q r * S.X x q s else 0)) := by
    rw [Finset.sum_congr rfl hkey, ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_eq_right.2 hsub,
      Finset.inter_eq_right.2 hsub]
    congr 1
    simp only [Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_ite_eq]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.sum_ite_eq]
  simp only [oppF] at hw hs1 hs2
  unfold PhiOpp PhiGen
  rw [hw, hs1, hs2, hcross, hQ]
  rcases hps with hp | hp <;> rw [hp] <;> ring

/-- **Lemma 7.3**, the first assertion of Lemma 6.10 for opposite pairs. -/
theorem opp_twoAnchors_nonzero {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) {y y' : V}
    (hne : y ≠ y') (hy : y ∉ S.AP) (hy' : y' ∉ S.AP)
    (hO : S.FormsTriple (S.occIn (S.oppPartSet i j) y) (S.pairSign i j))
    (hO' : S.FormsTriple (S.occIn (S.oppPartSet i j) y') (S.pairSign i j))
    (hIA : Interleave (S.occIn (S.oppPartSet i j) y) (S.occIn (S.oppPartSet i j) y') ∨
      AreAdjacent (S.occIn (S.oppPartSet i j) y) (S.occIn (S.oppPartSet i j) y')) :
    Generic (fun x => ∃ q ∈ flexSpace G (S.p0 x), S.PhiOpp i j x q ≠ 0 ∧
      ∀ z ∈ S.Ao, z ≠ y → z ≠ y' → q z = 0) := by
  have hoP := h.oppPair
  have hps : S.pairSign i j = 1 ∨ S.pairSign i j = -1 := S.σ_cases (j - 1)
  obtain ⟨sig, hsig, hpsig⟩ : ∃ sig : ℤ, (sig = 1 ∨ sig = -1) ∧ S.pairSign i j = (sig : ℝ) := by
    rcases hps with hp | hp
    · exact ⟨1, Or.inl rfl, by rw [hp]; norm_num⟩
    · exact ⟨-1, Or.inr rfl, by rw [hp]; norm_num⟩
  obtain ⟨r₁, r₂, r₃, hr12, hr23, hOeq, -, -⟩ := id hO
  obtain ⟨s₁, s₂, s₃, hs12, hs23, hO'eq, -, -⟩ := id hO'
  have memO : ∀ k, k ∈ S.occIn (S.oppPartSet i j) y ↔ (k = r₁ ∨ k = r₂ ∨ k = r₃) := by
    intro k; rw [hOeq]; simp
  have memO' : ∀ k, k ∈ S.occIn (S.oppPartSet i j) y' ↔ (k = s₁ ∨ k = s₂ ∨ k = s₃) := by
    intro k; rw [hO'eq]; simp
  have occ : ∀ k, (k = r₁ ∨ k = r₂ ∨ k = r₃) →
      S.Occupies y k ∧ S.anc k = y ∧ 0 < k ∧ k < S.m := by
    intro k hk
    have hk' := (memO k).2 hk
    have p := S.oa_part_le hoP ((S.oa_mem_occIn).1 hk').1
    exact ⟨((S.oa_mem_occIn).1 hk').2, S.oa_anc_of_mem hoP hk', p.2.2.1, p.2.2.2⟩
  have occ' : ∀ k, (k = s₁ ∨ k = s₂ ∨ k = s₃) →
      S.Occupies y' k ∧ S.anc k = y' ∧ 0 < k ∧ k < S.m := by
    intro k hk
    have hk' := (memO' k).2 hk
    have p := S.oa_part_le hoP ((S.oa_mem_occIn).1 hk').1
    exact ⟨((S.oa_mem_occIn).1 hk').2, S.oa_anc_of_mem hoP hk', p.2.2.1, p.2.2.2⟩
  have o1 := occ r₁ (Or.inl rfl)
  have o2 := occ r₂ (Or.inr (Or.inl rfl))
  have o3 := occ r₃ (Or.inr (Or.inr rfl))
  have o1' := occ' s₁ (Or.inl rfl)
  have o2' := occ' s₂ (Or.inr (Or.inl rfl))
  have o3' := occ' s₃ (Or.inr (Or.inr rfl))
  have hd : ∀ k k', (k = r₁ ∨ k = r₂ ∨ k = r₃) → (k' = s₁ ∨ k' = s₂ ∨ k' = s₃) → k' ≠ k :=
    fun k k' hk hk' e => hne ((occ k hk).2.1.symm.trans ((congrArg S.anc e).symm.trans
      (occ' k' hk').2.1))
  have hTT : TwoTriples r₁ r₂ r₃ s₁ s₂ s₃ :=
    ⟨S.gap_three o1.1 o2.1 hr12, S.gap_three o2.1 o3.1 hr23, S.gap_three o1'.1 o2'.1 hs12,
      S.gap_three o2'.1 o3'.1 hs23, fun s hs => ⟨hd r₁ s (Or.inl rfl) hs,
        hd r₂ s (Or.inr (Or.inl rfl)) hs, hd r₃ s (Or.inr (Or.inr rfl)) hs⟩⟩
  have hc : condP (kpos r₁ r₂ r₃ s₁) (kpos r₁ r₂ r₃ s₂) (kpos r₁ r₂ r₃ s₃)
      (stpos r₁ r₂ r₃ s₁) (stpos r₁ r₂ r₃ s₂) (stpos r₁ r₂ r₃ s₃) := by
    rcases hIA with ⟨l₁, l₂, l₃, h1, h2, hl, n1, n2, n3⟩ | ⟨a, ha, b, hb, hab⟩
    · obtain ⟨e1, e2, e3⟩ := oa_triple_eq h1 h2 hr12 hr23 (hl.symm.trans hOeq)
      subst l₁ l₂ l₃
      rw [hO'eq] at n1 n2 n3
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at n1 n2 n3
      exact hTT.cond_inter n1 n2 n3
    · rw [memO] at ha
      rw [memO'] at hb
      exact TwoTriples.cond_adj hb ha hab
  obtain ⟨z, z', hzz⟩ := modelClaim hsig (kpos_lt_four _ _ _ _) (kpos_lt_four _ _ _ _)
    (kpos_lt_four _ _ _ _) (stpos_lt _ _ _ _) (stpos_lt _ _ _ _) (stpos_lt _ _ _ _) hTT.valid hc
  have kl : ∀ s, (s = s₁ ∨ s = s₂ ∨ s = s₃) → (0 < kpos r₁ r₂ r₃ s ↔ r₁ < s) ∧
      (1 < kpos r₁ r₂ r₃ s ↔ r₂ < s) ∧ (2 < kpos r₁ r₂ r₃ s ↔ r₃ < s) := by
    intro s hs
    have := hTT.ne s hs
    rcases kpos_spec r₁ r₂ r₃ s with ⟨e, hh⟩ | ⟨e, hh⟩ | ⟨e, hh⟩ | ⟨e, hh⟩ <;> rw [e] <;>
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro <;> omega
  -- the test flex
  have hyAo : y ∈ S.Ao := by rw [← o1.2.1]; exact S.anc_mem_Ao o1.2.2.2.le
  have hy'Ao : y' ∈ S.Ao := by rw [← o1'.2.1]; exact S.anc_mem_Ao o1'.2.2.2.le
  have hfree := S.isFree_of_three hr12 hr23 o1.2.2.1 o3.2.2.2 o1.1 o2.1 o3.1
  have hfree' := S.isFree_of_three hs12 hs23 o1'.2.2.1 o3'.2.2.2 o1'.1 o2'.1 o3'.1
  refine (S.extendsAt_generic.and S.loadExtAt_generic).mono ?_
  rintro x ⟨hx, hx'⟩
  obtain ⟨q, hq, hqy, hqy', hrest, -⟩ := S.exists_motion_two hx hx' hyAo hy'Ao hne hfree hfree'
    (S.u x r₁ * (if z then Complex.I else 1)) (S.u x s₁ * (if z' then Complex.I else 1)) 0
  refine ⟨q, hq, ?_, hrest⟩
  have hval := S.opp_two_value h hne hy hy' hO hO' x hq hrest
  -- the values of `X` and `T` along the triples
  obtain ⟨l₁, l₂, l₃, h12, h23, hl, -, -, -, -, -, x1, t1, a2, b2, a3, b3⟩ :=
    S.opp_triple_data hoP hps hO x hq
  obtain ⟨e1, e2, e3⟩ := oa_triple_eq h12 h23 hr12 hr23 (hl.symm.trans hOeq)
  subst l₁ l₂ l₃
  obtain ⟨l₁, l₂, l₃, h12', h23', hl', -, -, -, -, -, x1', t1', a2', b2', a3', b3'⟩ :=
    S.opp_triple_data hoP hps hO' x hq
  obtain ⟨e1', e2', e3'⟩ := oa_triple_eq h12' h23' hs12 hs23 (hl'.symm.trans hO'eq)
  subst l₁ l₂ l₃
  rw [hpsig] at a2 b2 a3 b3 a2' b2' a3' b3'
  have i1 := oa_inner_u_mul (S.norm_u x r₁) (if z then Complex.I else 1)
  have i1' := oa_inner_u_mul (S.norm_u x s₁) (if z' then Complex.I else 1)
  rw [← hqy] at i1
  rw [← hqy'] at i1'
  obtain ⟨vX0, vT0, vX1, vT1, vX2, vT2⟩ := tripleXT_spec hsig z
    (by rw [x1, i1.1]; cases z <;> simp) (by rw [t1, i1.2]; cases z <;> simp) a2 b2 a3 b3
  obtain ⟨wX0, wT0, wX1, wT1, wX2, wT2⟩ := tripleXT_spec hsig z'
    (by rw [x1', i1'.1]; cases z' <;> simp) (by rw [t1', i1'.2]; cases z' <;> simp)
    a2' b2' a3' b3'
  -- the value of `Φ`
  have nr1 : r₁ ∉ ({r₂, r₃} : Finset ℕ) := by simp; omega
  have nr2 : r₂ ∉ ({r₃} : Finset ℕ) := by simp; omega
  have ns1 : s₁ ∉ ({s₂, s₃} : Finset ℕ) := by simp; omega
  have ns2 : s₂ ∉ ({s₃} : Finset ℕ) := by simp; omega
  rw [hOeq, hO'eq] at hval
  simp only [Finset.sum_insert nr1, Finset.sum_insert nr2, Finset.sum_singleton,
    Finset.sum_insert ns1, Finset.sum_insert ns2] at hval
  rw [hpsig] at hval
  intro h0
  apply hzz
  apply z3val_eq_zero
  rw [z3val_modelVal]
  simp only [modelQ, modelN, z3val_add]
  rw [qTerm_val (kl s₁ (Or.inl rfl)).1 vX0 vT0 wX0 wT0,
    qTerm_val (kl s₂ (Or.inr (Or.inl rfl))).1 vX0 vT0 wX1 wT1,
    qTerm_val (kl s₃ (Or.inr (Or.inr rfl))).1 vX0 vT0 wX2 wT2,
    qTerm_val (kl s₁ (Or.inl rfl)).2.1 vX1 vT1 wX0 wT0,
    qTerm_val (kl s₂ (Or.inr (Or.inl rfl))).2.1 vX1 vT1 wX1 wT1,
    qTerm_val (kl s₃ (Or.inr (Or.inr rfl))).2.1 vX1 vT1 wX2 wT2,
    qTerm_val (kl s₁ (Or.inl rfl)).2.2 vX2 vT2 wX0 wT0,
    qTerm_val (kl s₂ (Or.inr (Or.inl rfl))).2.2 vX2 vT2 wX1 wT1,
    qTerm_val (kl s₃ (Or.inr (Or.inr rfl))).2.2 vX2 vT2 wX2 wT2,
    nTerm_val (hTT.adj (Or.inl rfl)).1 vX0 wX0,
    nTerm_val (hTT.adj (Or.inr (Or.inl rfl))).1 vX0 wX1,
    nTerm_val (hTT.adj (Or.inr (Or.inr rfl))).1 vX0 wX2,
    nTerm_val (hTT.adj (Or.inl rfl)).2.1 vX1 wX0,
    nTerm_val (hTT.adj (Or.inr (Or.inl rfl))).2.1 vX1 wX1,
    nTerm_val (hTT.adj (Or.inr (Or.inr rfl))).2.1 vX1 wX2,
    nTerm_val (hTT.adj (Or.inl rfl)).2.2 vX2 wX0,
    nTerm_val (hTT.adj (Or.inr (Or.inl rfl))).2.2 vX2 wX1,
    nTerm_val (hTT.adj (Or.inr (Or.inr rfl))).2.2 vX2 wX2]
  linear_combination -hval + 3 * h0

/-- **Lemma 7.3**, the second assertion of Lemma 6.10 for opposite pairs. -/
theorem opp_twoAnchors_zero {i j : ℕ} {α β : ℝ} (h : S.DegenOpp i j α β) {y y' : V}
    (hne : y ≠ y') (hy : y ∉ S.AP) (hy' : y' ∉ S.AP)
    (hO : S.FormsTriple (S.occIn (S.oppPartSet i j) y) (S.pairSign i j))
    (hO' : S.FormsTriple (S.occIn (S.oppPartSet i j) y') (S.pairSign i j))
    (hn : ¬ Interleave (S.occIn (S.oppPartSet i j) y) (S.occIn (S.oppPartSet i j) y') ∧
      ¬ AreAdjacent (S.occIn (S.oppPartSet i j) y) (S.occIn (S.oppPartSet i j) y'))
    (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x))
    (hrest : ∀ z ∈ S.Ao, z ≠ y → z ≠ y' → q z = 0) : S.PhiOpp i j x q = 0 := by
  have hjm := h.le_m
  have hoP := h.oppPair
  have hps : S.pairSign i j = 1 ∨ S.pairSign i j = -1 := S.σ_cases (j - 1)
  set O := S.occIn (S.oppPartSet i j) y with hOdef
  set O' := S.occIn (S.oppPartSet i j) y' with hO'def
  have hz : ∀ k ≤ S.m, S.anc k ≠ y → S.anc k ≠ y' → S.X x q k = 0 ∧ S.T x q k = 0 :=
    fun k hk h1 h2 => S.oa_XT_zero x hq hk (hrest _ (S.anc_mem_Ao hk) h1 h2)
  have hocc : ∀ k ≤ S.m, S.anc k = y → k ∈ O := fun k hk hya =>
    S.oa_occ_triple hO ⟨hk, by rw [← hya]; exact S.anc_mem_N hk⟩
  have hocc' : ∀ k ≤ S.m, S.anc k = y' → k ∈ O' := fun k hk hya =>
    S.oa_occ_triple hO' ⟨hk, by rw [← hya]; exact S.anc_mem_N hk⟩
  have hX0 : ∀ k ≤ S.m, k ∉ O → k ∉ O' → S.X x q k = 0 := fun k hk h1 h2 =>
    (hz k hk (fun e => h1 (hocc k hk e)) (fun e => h2 (hocc' k hk e))).1
  have hX0' : ∀ k ≤ S.m, k ∉ O' → k ∉ O → S.X x q k = 0 := fun k hk h1 h2 => hX0 k hk h2 h1
  obtain ⟨hsX, -⟩ := S.opp_triple_sumXT hoP hps hO x hq
  obtain ⟨hsX', -⟩ := S.opp_triple_sumXT hoP hps hO' x hq
  -- the shape of `O`, and the three non-interleaving cases
  obtain ⟨r₁, r₂, r₃, h12, h23, hOeq, -, -⟩ := id hO
  have hcases : (∀ k ∈ O', k < r₁ ∨ r₃ < k) ∨ (∀ k ∈ O', r₁ < k ∧ k < r₂) ∨
      (∀ k ∈ O', r₂ < k ∧ k < r₃) := by
    by_contra hc
    push Not at hc
    obtain ⟨hA, hB, hC⟩ := hc
    apply hn.1
    refine ⟨r₁, r₂, r₃, h12, h23, hOeq, ?_, ?_, ?_⟩
    · intro hA'; obtain ⟨k, hk, hk'⟩ := hA; have := hA' k hk; omega
    · intro hB'; obtain ⟨k, hk, hk'⟩ := hB; have := hB' k hk; omega
    · intro hC'; obtain ⟨k, hk, hk'⟩ := hC; have := hC' k hk; omega
  have hOm : ∀ k ∈ O, k < S.m := fun k hk =>
    (S.oa_part_le hoP ((S.oa_mem_occIn).1 hk).1).2.2.2
  have hO'm : ∀ k ∈ O', k < S.m := fun k hk =>
    (S.oa_part_le hoP ((S.oa_mem_occIn).1 hk).1).2.2.2
  -- the gaps of `O`
  have hgap : ∀ l ∈ O, ∀ l' ∈ O, l < l' → (∀ k ∈ O, k ≤ l ∨ l' ≤ k) →
      ∑ k ∈ Ico (l + 1) l', S.X x q k = 0 := by
    intro l hl l' hl' hll' hcons
    refine S.oa_gap_sum x q hX0 hsX' (hOm l' hl').le hcons ?_
    have hl2 := hl; have hl2' := hl'
    rw [hOeq] at hl2 hl2'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl2 hl2'
    have hc1 := hcons r₁ (by rw [hOeq]; simp)
    have hc2 := hcons r₂ (by rw [hOeq]; simp)
    have hc3 := hcons r₃ (by rw [hOeq]; simp)
    rcases hcases with hA | hB | hC
    · left; intro k hk; have := hA k hk; omega
    · by_cases hl1 : l = r₁
      · right; intro k hk; have := hB k hk; omega
      · left; intro k hk; have := hB k hk; omega
    · by_cases hl1 : l = r₂
      · right; intro k hk; have := hC k hk; omega
      · left; intro k hk; have := hC k hk; omega
  -- the gaps of `O'`
  have hgap' : ∀ l ∈ O', ∀ l' ∈ O', l < l' → (∀ k ∈ O', k ≤ l ∨ l' ≤ k) →
      ∑ k ∈ Ico (l + 1) l', S.X x q k = 0 := by
    intro l hl l' hl' hll' hcons
    refine S.oa_gap_sum x q hX0' hsX (hO'm l' hl').le hcons ?_
    have hr : ∀ k ∈ O, k = r₁ ∨ k = r₂ ∨ k = r₃ := by
      intro k hk; rw [hOeq] at hk; simpa using hk
    rcases hcases with hA | hB | hC
    · have h1 := hA l hl
      have h2 := hA l' hl'
      by_cases hss : l < r₁ ∧ r₃ < l'
      · right; intro k hk; have := hr k hk; omega
      · left; intro k hk; have := hr k hk; omega
    · have h1 := hB l hl
      have h2 := hB l' hl'
      left; intro k hk; have := hr k hk; omega
    · have h1 := hC l hl
      have h2 := hC l' hl'
      left; intro k hk; have := hr k hk; omega
  -- the cross sum vanishes
  have hcross : ∑ k ∈ Ico i j, S.σ k * S.X x q k * S.X x q (k + 1) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    by_cases h1 : k ∈ O ∨ k ∈ O'
    · by_cases h2 : k + 1 ∈ O ∨ k + 1 ∈ O'
      · exfalso
        rcases h1 with a | a <;> rcases h2 with b | b
        · have := S.gap_three ((S.oa_mem_occIn).1 a).2 ((S.oa_mem_occIn).1 b).2 (by omega)
          omega
        · exact hn.2 ⟨k, a, k + 1, b, Or.inr rfl⟩
        · exact hn.2 ⟨k + 1, b, k, a, Or.inl rfl⟩
        · have := S.gap_three ((S.oa_mem_occIn).1 a).2 ((S.oa_mem_occIn).1 b).2 (by omega)
          omega
      · push Not at h2
        rw [hX0 (k + 1) (by omega) h2.1 h2.2, mul_zero]
    · push Not at h1
      rw [hX0 k (by omega) h1.1 h1.2, mul_zero, zero_mul]
  -- the weighted sum splits into the two triples
  have hF : ∀ k ∈ Icc i j, S.oppF x q k =
      (if S.anc k = y then S.oppF x q k else 0) + (if S.anc k = y' then S.oppF x q k else 0) := by
    intro k hk
    have hk' := (Finset.mem_Icc.1 hk).2
    by_cases h1 : S.anc k = y
    · have h2 : S.anc k ≠ y' := fun e => hne (h1.symm.trans e)
      simp only [h1, hne, ↓reduceIte, add_zero]
    · by_cases h2 : S.anc k = y'
      · simp only [h2, hne.symm, ↓reduceIte, zero_add]
      · obtain ⟨e1, e2⟩ := hz k (by omega) h1 h2
        simp only [h1, h2, ↓reduceIte, add_zero, oppF, e1, e2]
        ring
  have hw : ∑ k ∈ Icc i j, S.weight 0 1 i j k * S.oppF x q k =
      -S.pairSign i j * ∑ k ∈ O, S.oppF x q k + -S.pairSign i j * ∑ k ∈ O', S.oppF x q k := by
    rw [Finset.sum_congr rfl (fun k hk => by rw [hF k hk, mul_add]), Finset.sum_add_distrib,
      S.opp_sum_weight_occ h hy _ (fun k _ hk => by simp only [hk, ↓reduceIte]),
      S.opp_sum_weight_occ h hy' _ (fun k _ hk => by simp only [hk, ↓reduceIte])]
    congr 2
    · refine Finset.sum_congr rfl fun k hk => ?_
      have := ((S.oa_mem_occIn).1 hk)
      have p := S.oa_part_le hoP this.1
      rw [← (S.occupies_iff_anc p.2.2.1 p.2.2.2).1 this.2]
      simp
    · refine Finset.sum_congr rfl fun k hk => ?_
      have := ((S.oa_mem_occIn).1 hk)
      have p := S.oa_part_le hoP this.1
      rw [← (S.occupies_iff_anc p.2.2.1 p.2.2.2).1 this.2]
      simp
  have hs1 := S.opp_triple_sum_gen hoP hps hO x hq hgap
  have hs2 := S.opp_triple_sum_gen hoP hps hO' x hq hgap'
  have hsq : S.pairSign i j * S.pairSign i j = 1 := S.oa_σ_sq (j - 1)
  rw [hsq, sub_self, zero_mul] at hs1 hs2
  simp only [oppF] at hw hs1 hs2
  unfold PhiOpp PhiGen
  rw [hcross, hw, hs1, hs2]
  ring

/-! ### The interval `I` (43) -/

/-- **(43)** The interval `I` of a pair of type `T`. -/
def intervalI (T : PairType) (i j : ℕ) : Finset ℕ :=
  match T with
  | .U0 => Icc i j
  | .U5 => Icc i j
  | .U1 => Icc (i + 1) (j - 1)
  | .T1 => Icc 2 j
  | .T2 => Icc 2 j
  | .T3 => Icc 2 (j - 1)

open Classical in
/-- **(43)** The interval `I` of an opposite pair. -/
noncomputable def oppIntervalI (i j : ℕ) : Finset ℕ :=
  if S.IsUniform i j then Icc (i + 1) (j - 1) else Icc 2 (j - 1)

/-- After (43): all elements of `I` participate, all steps between elements of `I` have sign
`σ`, and the only possible participating position outside `I` is `0`. -/
theorem intervalI_spec {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) {T : PairType}
    (hT : S.HasType i j T) :
    (∀ l ∈ intervalI T i j, l ∈ S.partSet i j) ∧
      (∀ l ∈ intervalI T i j, ∀ l' ∈ intervalI T i j, ∀ k, l ≤ k → k < l' →
        S.σ k = S.pairSign i j) ∧
      ∀ l ∈ S.partSet i j, l ∉ intervalI T i j → l = 0 := by
  have mem_part : ∀ l, l ∈ S.partSet i j ↔ i ≤ l ∧ l ≤ j ∧ S.c i j l ≠ 0 := by
    intro l; classical
    simp [partSet, Finset.mem_filter, Finset.mem_Icc, and_assoc]
  have hps : S.pairSign i j ≠ 0 := S.oa_σ_ne_zero (j - 1)
  have hps2 : -S.pairSign i j / 2 ≠ 0 := div_ne_zero (neg_ne_zero.2 hps) two_ne_zero
  have hunif : S.IsUniform i j → ∀ k, i ≤ k → k < j → S.σ k = S.pairSign i j :=
    fun hU k h1 h2 => by rw [hU k h1 h2]; exact (hU (j - 1) (by omega) (by omega)).symm
  cases T with
  | U0 =>
    have hU : S.IsUniform i j := hT.1
    obtain ⟨-, hci, hcj, hcl⟩ := S.pairList_U0 hij hj hT
    refine ⟨fun l hl => ?_, fun l hl l' hl' k hk1 hk2 => ?_, fun l hl hl' => ?_⟩
    · simp only [intervalI, Finset.mem_Icc] at hl
      rw [mem_part]
      refine ⟨hl.1, hl.2, ?_⟩
      rcases (show l = i ∨ l = j ∨ (i < l ∧ l < j) by omega) with h | h | h
      · rw [h, hci]; exact hps2
      · rw [h, hcj]; exact hps2
      · rw [hcl l h.1 h.2]; exact neg_ne_zero.2 hps
    · simp only [intervalI, Finset.mem_Icc] at hl hl'
      exact hunif hU k (by omega) (by omega)
    · exfalso; simp only [intervalI, Finset.mem_Icc] at hl'; rw [mem_part] at hl; omega
  | U5 =>
    have hU : S.IsUniform i j := hT.1
    obtain ⟨-, -, -, hc⟩ := S.pairList_U5 hij hj hT
    refine ⟨fun l hl => ?_, fun l hl l' hl' k hk1 hk2 => ?_, fun l hl hl' => ?_⟩
    · simp only [intervalI, Finset.mem_Icc] at hl
      rw [mem_part]
      exact ⟨hl.1, hl.2, by rw [hc l hl.1 hl.2]; norm_num⟩
    · simp only [intervalI, Finset.mem_Icc] at hl hl'
      exact hunif hU k (by omega) (by omega)
    · exfalso; simp only [intervalI, Finset.mem_Icc] at hl'; rw [mem_part] at hl; omega
  | U1 =>
    have hU : S.IsUniform i j := hT.1
    obtain ⟨-, -, -, hci, hcj, hcl⟩ := S.pairList_U1 hij hj hT
    refine ⟨fun l hl => ?_, fun l hl l' hl' k hk1 hk2 => ?_, fun l hl hl' => ?_⟩
    · simp only [intervalI, Finset.mem_Icc] at hl
      rw [mem_part]
      exact ⟨by omega, by omega, by rw [hcl l (by omega) (by omega)]; norm_num⟩
    · simp only [intervalI, Finset.mem_Icc] at hl hl'
      exact hunif hU k (by omega) (by omega)
    · exfalso; simp only [intervalI, Finset.mem_Icc] at hl'; rw [mem_part] at hl
      rcases (show l = i ∨ l = j by omega) with h | h
      · exact hl.2.2 (h ▸ hci)
      · exact hl.2.2 (h ▸ hcj)
  | T1 =>
    have hU : ¬ S.IsUniform i j := hT.1
    obtain ⟨hi0, -, -, -, -, hc1, hcl⟩ := S.pairList_T1 hij hj hT
    obtain ⟨-, -, hσk, -⟩ := S.not_isUniform hij hj hU
    subst hi0
    refine ⟨fun l hl => ?_, fun l hl l' hl' k hk1 hk2 => ?_, fun l hl hl' => ?_⟩
    · simp only [intervalI, Finset.mem_Icc] at hl
      rw [mem_part]
      exact ⟨by omega, hl.2, by rw [hcl l hl.1 hl.2]; norm_num⟩
    · simp only [intervalI, Finset.mem_Icc] at hl hl'
      exact hσk k (by omega) (by omega)
    · simp only [intervalI, Finset.mem_Icc] at hl'; rw [mem_part] at hl
      by_contra h0
      have : l = 1 := by omega
      exact hl.2.2 (this ▸ hc1)
  | T2 =>
    have hU : ¬ S.IsUniform i j := hT.1
    obtain ⟨hi0, -, -, hc1, hcl, hcj⟩ := S.pairList_T2 hij hj hT
    obtain ⟨-, -, hσk, -⟩ := S.not_isUniform hij hj hU
    subst hi0
    refine ⟨fun l hl => ?_, fun l hl l' hl' k hk1 hk2 => ?_, fun l hl hl' => ?_⟩
    · simp only [intervalI, Finset.mem_Icc] at hl
      rw [mem_part]
      refine ⟨by omega, hl.2, ?_⟩
      rcases (show l = j ∨ l < j by omega) with h | h
      · rw [h, hcj]; exact hps2
      · rw [hcl l hl.1 h]; exact neg_ne_zero.2 hps
    · simp only [intervalI, Finset.mem_Icc] at hl hl'
      exact hσk k (by omega) (by omega)
    · simp only [intervalI, Finset.mem_Icc] at hl'; rw [mem_part] at hl
      by_contra h0
      have : l = 1 := by omega
      exact hl.2.2 (this ▸ hc1)
  | T3 =>
    have hU : ¬ S.IsUniform i j := hT.1
    obtain ⟨hi0, -, -, -, -, hc1, hcl, hcj⟩ := S.pairList_T3 hij hj hT
    obtain ⟨-, -, hσk, -⟩ := S.not_isUniform hij hj hU
    subst hi0
    refine ⟨fun l hl => ?_, fun l hl l' hl' k hk1 hk2 => ?_, fun l hl hl' => ?_⟩
    · simp only [intervalI, Finset.mem_Icc] at hl
      rw [mem_part]
      exact ⟨by omega, by omega, by rw [hcl l hl.1 (by omega)]; norm_num⟩
    · simp only [intervalI, Finset.mem_Icc] at hl hl'
      exact hσk k (by omega) (by omega)
    · simp only [intervalI, Finset.mem_Icc] at hl'; rw [mem_part] at hl
      by_contra h0
      rcases (show l = 1 ∨ l = j by omega) with h | h
      · exact hl.2.2 (h ▸ hc1)
      · exact hl.2.2 (h ▸ hcj)

/-- After (43), for opposite pairs (here no position outside `I` participates). -/
theorem oppIntervalI_spec {i j : ℕ} (h : S.OppPair i j) :
    (∀ l ∈ S.oppIntervalI i j, l ∈ S.oppPartSet i j) ∧
      (∀ l ∈ S.oppIntervalI i j, ∀ l' ∈ S.oppIntervalI i j, ∀ k, l ≤ k → k < l' →
        S.σ k = S.pairSign i j) ∧
      ∀ l ∈ S.oppPartSet i j, l ∈ S.oppIntervalI i j := by
  have hlt := h.lt
  have hI : ∀ l, l ∈ S.oppIntervalI i j ↔ l ∈ S.oppPartSet i j := by
    intro l
    rw [S.oppPart_iff h]
    unfold oppIntervalI
    split_ifs with hU
    · simp only [Finset.mem_Icc]
      constructor
      · intro hl; exact ⟨by omega, by omega, Or.inl hU⟩
      · rintro ⟨h1, h2, _⟩; omega
    · have hij : i + 2 ≤ j := by
        by_contra hc; exact hU (S.oa_isUniform_of_le (by omega))
      obtain ⟨_, hi0, _, _⟩ := S.not_isUniform hij h.le_m hU
      subst hi0
      simp only [Finset.mem_Icc]
      constructor
      · intro hl; exact ⟨by omega, by omega, Or.inr (by omega)⟩
      · rintro ⟨h1, h2, h3⟩
        rcases h3 with h3 | h3
        · exact absurd h3 hU
        · omega
  exact ⟨fun l hl => (hI l).1 hl, fun l hl l' hl' k hk1 hk2 =>
    S.oppPart_sign h ((hI l).1 hl) ((hI l').1 hl') hk1 hk2, fun l hl => (hI l).2 hl⟩

end DenseSetting

end FaithfulUnitDistance
