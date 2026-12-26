module

public import FaithfulUnitDistance.DenseWalk.SecondAux

@[expose] public section

/-!
# The second-order form (Section 6.3: Lemma 6.6, Proposition 6.7)

`PhiGen κ τ α β i j x q` is the right-hand side of (30) with general `κ, τ` and weights
`weight κ τ`; `Phi i j α β` is (30) for a pair (with its own `κ`, `τ`), and the same expression with
`κ = 0`, `τ = 1`, `α = β = 0` is the form of Lemma 7.3 (`PhiOpp` in `DenseWalk.Opposite`).

## Lean route

* (33) and (34) are one computation in the frame of `u_l` (`edge_algebra` in
  `DenseWalk.SecondAux`): the edge condition (6), resp. the first-order identity of the pair with
  vanishing load, is the hypothesis of its second half.
* The multipliers (31) are `DenseSetting.mult`; summing a function of the edges against them is
  `sum_mult_mul`. Part (a) of `secondOrder_multipliers` is the pair identity of Lemma 6.3 after
  `p₀ = u_l` on `P` and `p₀ = 0` on `A°`; part (b) inserts (33), (34) and the spoke squares
  `|q_{s_l} - U_y|² = (Y_l - J u_l · U_y)²` (the `u_l`-component vanishes by (6)), and the
  summation by parts of (32) is `phi_algebra`. The paper's (32) is stated for `κ = 1`; for a
  coincident pair (`κ = 0`) the same algebra leaves the extra term
  `√3 τ (κ - 1)(X_i Y_i - X_j Y_j)`, which vanishes because `X_i = X_j`, `Y_i = Y_j` on flexes
  (`coincident_XY`, from Lemma 6.3 and `ρ_ij ∈ span(ρ₀, ρₘ)`).
* (i) differentiates `|γ_{s_i} - γ_{s_j}|²` twice; (ii) is Lemma 6.6 for the functional
  `J u_i · (r_{s_i} - r_{s_j})` with multipliers `-(2/√3) μ`.
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- **Lemma 6.6** (second-order functional). This is `second_derivative_of_multipliers` of
`FaithfulUnitDistance.Basic.Chart`. -/
theorem second_order_functional {p₀ : V → ℂ} {μ : G.edgeSet → ℝ} {ℓ : (V → ℂ) →ₗ[ℝ] ℝ}
    (hℓ : ∀ q, ℓ q = ∑ e, μ e * rigidityMap G p₀ q e) {γ : ℝ → V → ℂ}
    (hγ : ContDiffAt ℝ 2 γ 0) (hγ0 : γ 0 = p₀) (hγM : ∀ᶠ t in 𝓝 0, γ t ∈ unitSet G) :
    deriv (deriv (fun t => ℓ (γ t))) 0 = -∑ e, μ e * edgeSqNorm G (deriv γ 0) e :=
  second_derivative_of_multipliers hℓ hγ hγ0 hγM

/-- The expression (30) with general `κ`, `τ`, the weights `weight κ τ` and coefficients
`α`, `β`. -/
noncomputable def PhiGen (κ τ α β : ℝ) (i j : ℕ) (x : ι → ℝ) (q : V → ℂ) : ℝ :=
  (∑ l ∈ Icc i j, S.weight κ τ i j l *
      (S.X x q l ^ 2 / 3 + 2 * S.Y x q l * S.T x q l - S.T x q l ^ 2)) +
    8 / 3 * (τ * ∑ l ∈ Ico i j, S.σ l * S.X x q l * S.X x q (l + 1) -
      κ * S.X x q i * S.X x q j) +
    α * (S.T x q 0 - S.T0' x q) * (S.T x q 0 + S.T0' x q - 2 * S.Y x q 0) +
    β * (S.T x q S.m - S.Tm' x q) * (S.T x q S.m + S.Tm' x q - 2 * S.Y x q S.m)

/-- **(30)** The second-order form `Φ_ij` of a degenerate pair with load `αρ₀ + βρₘ`. -/
noncomputable def Phi (i j : ℕ) (α β : ℝ) (x : ι → ℝ) (q : V → ℂ) : ℝ :=
  S.PhiGen (S.κ i j) (S.τ i j) α β i j x q

open Classical in
/-- The first-order form of the pair: `(u_i - u_j) · (q_{s_i} - q_{s_j})` for a unit pair and
`-(√3/2) J u_i · (q_{s_i} - q_{s_j})` for a coincident pair (the right-hand side of (29)). -/
noncomputable def pairForm (x : ι → ℝ) (i j : ℕ) (q : V → ℂ) : ℝ :=
  if S.IsCoincident i j then
    -(Real.sqrt 3 / 2) * ⟪Complex.I * S.u x i, q (S.s i) - q (S.s j)⟫_ℝ
  else ⟪S.u x i - S.u x j, q (S.s i) - q (S.s j)⟫_ℝ

/-- **(33)** For a flex, the square of the velocity difference along a path edge. -/
theorem edge_square (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {l : ℕ}
    (hl : l < S.m) :
    ‖q (S.s l) - q (S.s (l + 1))‖ ^ 2 =
      (S.Y x q l ^ 2 + S.Y x q (l + 1) ^ 2) / 2 + (S.X x q l ^ 2 + S.X x q (l + 1) ^ 2) / 6 -
        8 / 3 * S.X x q l * S.X x q (l + 1) +
        Real.sqrt 3 * S.σ l * (S.X x q l * S.Y x q l - S.X x q (l + 1) * S.Y x q (l + 1)) := by
  have hu1 := S.so_u_succ x l
  have hXi : S.X x q l = ⟪S.u x l, q (S.s l)⟫_ℝ := rfl
  have hX1 : S.X x q (l + 1) = ⟪S.u x l * S.step l, q (S.s (l + 1))⟫_ℝ := by rw [← hu1]; rfl
  have hYi : S.Y x q l = ⟪Complex.I * S.u x l, q (S.s l)⟫_ℝ := rfl
  have hY1 : S.Y x q (l + 1) = ⟪Complex.I * (S.u x l * S.step l), q (S.s (l + 1))⟫_ℝ := by
    rw [← hu1]; rfl
  have hp := S.flex_path x hq hl
  rw [hXi, hX1, hYi, hY1] at hp ⊢
  exact (edge_algebra (S.norm_u x l) (S.step_re l) (S.step_im l) (S.so_σ_sq l)).2 hp

/-- **(34)** For a degenerate unit pair and a flex, the square of the velocity difference along
the chord `s_i s_j`. -/
theorem chord_square {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) (hu : S.IsUnitPair i j)
    (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) :
    ‖q (S.s i) - q (S.s j)‖ ^ 2 =
      (S.Y x q i ^ 2 + S.Y x q j ^ 2) / 2 + (S.X x q i ^ 2 + S.X x q j ^ 2) / 6 -
        8 / 3 * S.X x q i * S.X x q j +
        Real.sqrt 3 * S.τ i j * (S.X x q i * S.Y x q i - S.X x q j * S.Y x q j) := by
  obtain ⟨e, he, her, hei⟩ := S.unit_step hu
  have hj' : S.u x j = S.u x i * e := by simp only [DenseSetting.u]; rw [he, mul_assoc]
  have hEA := edge_algebra (z := q (S.s i)) (z' := q (S.s j)) (S.norm_u x i) her hei (S.τ_sq i j)
  have h1 := S.firstOrder_unit h.two_le h.le_m hu x hq
  have h0 : ⟪S.u x i - S.u x j, q (S.s i) - q (S.s j)⟫_ℝ = 0 := by
    rw [h1.1, h1.2, S.pairLoad_flex_eq_zero h x hq]
  rw [hj'] at h0
  have hXi : S.X x q i = ⟪S.u x i, q (S.s i)⟫_ℝ := rfl
  have hXj : S.X x q j = ⟪S.u x i * e, q (S.s j)⟫_ℝ := by rw [← hj']; rfl
  have hYi : S.Y x q i = ⟪Complex.I * S.u x i, q (S.s i)⟫_ℝ := rfl
  have hYj : S.Y x q j = ⟪Complex.I * (S.u x i * e), q (S.s j)⟫_ℝ := by rw [← hj']; rfl
  rw [hXi, hXj, hYi, hYj]
  exact hEA.2 (by linear_combination (-2 : ℝ) * hEA.1 + 2 * h0)

theorem pairForm_of_not_coincident (x : ι → ℝ) (q : V → ℂ) {i j : ℕ}
    (h : ¬ S.IsCoincident i j) :
    S.pairForm x i j q = ⟪S.u x i - S.u x j, q (S.s i) - q (S.s j)⟫_ℝ := by
  unfold pairForm; exact ite_eq_right h

theorem pairForm_of_coincident (x : ι → ℝ) (q : V → ℂ) {i j : ℕ} (h : S.IsCoincident i j) :
    S.pairForm x i j q = -(Real.sqrt 3 / 2) * ⟪Complex.I * S.u x i, q (S.s i) - q (S.s j)⟫_ℝ := by
  unfold pairForm; exact ite_eq_left h

/-- The spoke squares: for `y ∈ N(s_l)`, `|q_{s_l} - q_y|² = (Y_l - J u_l · q_y)²` on flexes. -/
theorem spoke_square (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {l : ℕ}
    (hl : l ≤ S.m) {y : V} (hy : y ∈ N G S.A (S.s l)) :
    ‖q (S.s l) - q y‖ ^ 2 = (S.Y x q l - ⟪Complex.I * S.u x l, q y⟫_ℝ) ^ 2 := by
  rw [so_norm_sq_eq_inner_sq (S.norm_u x l), inner_sub_right, inner_sub_right,
    show ⟪S.u x l, q (S.s l)⟫_ℝ = S.X x q l from rfl, S.flex_spoke x hq hl hy, sub_self,
    show ⟪Complex.I * S.u x l, q (S.s l)⟫_ℝ = S.Y x q l from rfl]
  ring

/-- **Proposition 6.7**, the multipliers (31) and the identity (32): the first-order form of a
degenerate pair is a combination of the edge forms, and the corresponding quadratic form is
`Φ_ij` on the flexes. -/
theorem secondOrder_multipliers {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) (x : ι → ℝ) :
    ∃ μ : G.edgeSet → ℝ, (∀ q, S.pairForm x i j q = ∑ e, μ e * rigidityMap G (S.p0 x) q e) ∧
      ∀ q ∈ flexSpace G (S.p0 x),
        S.κ i j * ‖q (S.s i) - q (S.s j)‖ ^ 2 - ∑ e, μ e * edgeSqNorm G q e =
          S.Phi i j α β x q := by
  have hjm := h.le_m
  have hij := h.two_le
  refine ⟨S.mult i j α β, fun q => ?_, fun q hq => ?_⟩
  · have hsum := S.sum_mult_mul (i := i) hjm α β (rigidityMap G (S.p0 x) q)
      (fun u v => ⟪S.p0 x u - S.p0 x v, q u - q v⟫_ℝ) (fun _ _ _ => rfl)
    beta_reduce at hsum
    have hpair := S.pair_identity hij hjm h.kind x q
    have hs1 : ∑ l ∈ Ico i j, S.σ l *
          ⟪S.p0 x (S.s l) - S.p0 x (S.s (l + 1)), q (S.s l) - q (S.s (l + 1))⟫_ℝ =
        ∑ l ∈ Ico i j, S.σ l * S.E x q l := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_Ico.1 hl
      rw [S.p0_s x (by omega : l ≤ S.m), S.p0_s x (by omega : l + 1 ≤ S.m)]; rfl
    have hs2 : ∑ l ∈ Icc i j, S.c i j l *
          ⟪S.p0 x (S.s l) - S.p0 x (S.anc l), q (S.s l) - q (S.anc l)⟫_ℝ =
        ∑ l ∈ Icc i j, S.c i j l * S.X x q l - S.loadForm x q (S.pairLoad i j) := by
      rw [S.loadForm_pairLoad x q hjm, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_Icc.1 hl
      rw [S.p0_s x (by omega : l ≤ S.m), S.Ao_zero x _ (S.anc_mem_Ao (by omega)), sub_zero,
        inner_sub_right, show ⟪S.u x l, q (S.s l)⟫_ℝ = S.X x q l from rfl]
      ring
    have hα : ⟪S.p0 x (S.s 0) - S.p0 x S.a', q (S.s 0) - q S.a'⟫_ℝ -
        ⟪S.p0 x (S.s 0) - S.p0 x S.a, q (S.s 0) - q S.a⟫_ℝ = S.loadForm x q S.row0 := by
      rw [S.loadForm_row0, S.Ao_zero x _ S.so_a_mem_Ao, S.Ao_zero x _ S.so_a'_mem_Ao, sub_zero,
        inner_sub_right, inner_sub_right, S.p0_s x (Nat.zero_le _)]
      ring
    have hβ : ⟪S.p0 x (S.s S.m) - S.p0 x S.b', q (S.s S.m) - q S.b'⟫_ℝ -
        ⟪S.p0 x (S.s S.m) - S.p0 x S.b, q (S.s S.m) - q S.b⟫_ℝ = S.loadForm x q S.rowm := by
      rw [S.loadForm_rowm, S.Ao_zero x _ S.so_b_mem_Ao, S.Ao_zero x _ S.so_b'_mem_Ao, sub_zero,
        inner_sub_right, inner_sub_right, S.p0_s x le_rfl]
      ring
    have hload : S.loadForm x q (S.pairLoad i j) =
        α * S.loadForm x q S.row0 + β * S.loadForm x q S.rowm := by
      rw [h.load, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    by_cases hc : S.IsCoincident i j
    · rw [ite_eq_left hc] at hpair
      have hY : S.Y x q i - S.Y x q j = ⟪Complex.I * S.u x i, q (S.s i) - q (S.s j)⟫_ℝ := by
        rw [inner_sub_right]
        unfold Y
        rw [S.u_eq_of_coincident x hc]
      rw [S.pairForm_of_coincident x q hc, ← hY, hsum]
      linear_combination (-1 : ℝ) * hpair - S.τ i j * hs1 - hs2 - α * hα - β * hβ + hload
    · rw [ite_eq_right hc] at hpair
      rw [S.pairForm_of_not_coincident x q hc, hsum]
      linear_combination (-1 : ℝ) * hpair - S.τ i j * hs1 - hs2 - α * hα - β * hβ + hload
  · have hsum := S.sum_mult_mul (i := i) hjm α β (edgeSqNorm G q) (fun u v => ‖q u - q v‖ ^ 2)
      (fun _ _ _ => rfl)
    beta_reduce at hsum
    have hs1 : ∑ l ∈ Ico i j, S.σ l * ‖q (S.s l) - q (S.s (l + 1))‖ ^ 2 =
        ∑ l ∈ Ico i j, S.σ l * ((S.Y x q l ^ 2 + S.Y x q (l + 1) ^ 2) / 2 +
          (S.X x q l ^ 2 + S.X x q (l + 1) ^ 2) / 6 - 8 / 3 * S.X x q l * S.X x q (l + 1) +
          Real.sqrt 3 * S.σ l * (S.X x q l * S.Y x q l - S.X x q (l + 1) * S.Y x q (l + 1))) := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_Ico.1 hl
      rw [S.edge_square x hq (by omega)]
    have hs2 : ∑ l ∈ Icc i j, S.c i j l * ‖q (S.s l) - q (S.anc l)‖ ^ 2 =
        ∑ l ∈ Icc i j, S.weight (S.κ i j) (S.τ i j) i j l * (S.Y x q l - S.T x q l) ^ 2 := by
      refine Finset.sum_congr rfl fun l hl => ?_
      have hl' := Finset.mem_Icc.1 hl
      rw [S.spoke_square x hq (by omega) (S.anc_mem_N (by omega))]; rfl
    have h0' : ‖q (S.s 0) - q S.a'‖ ^ 2 = (S.Y x q 0 - S.T0' x q) ^ 2 :=
      S.spoke_square x hq (Nat.zero_le _) S.a'_mem_N
    have h0 : ‖q (S.s 0) - q S.a‖ ^ 2 = (S.Y x q 0 - S.T x q 0) ^ 2 := by
      rw [S.spoke_square x hq (Nat.zero_le _) S.a_mem_N]
      unfold T; rw [S.anc_zero]
    have hm' : ‖q (S.s S.m) - q S.b'‖ ^ 2 = (S.Y x q S.m - S.Tm' x q) ^ 2 :=
      S.spoke_square x hq le_rfl S.b'_mem_N
    have hm : ‖q (S.s S.m) - q S.b‖ ^ 2 = (S.Y x q S.m - S.T x q S.m) ^ 2 := by
      rw [S.spoke_square x hq le_rfl S.b_mem_N]
      unfold T; rw [S.anc_last]
    have hκ : S.κ i j * ‖q (S.s i) - q (S.s j)‖ ^ 2 = S.κ i j *
        ((S.Y x q i ^ 2 + S.Y x q j ^ 2) / 2 + (S.X x q i ^ 2 + S.X x q j ^ 2) / 6 -
          8 / 3 * S.X x q i * S.X x q j +
          Real.sqrt 3 * S.τ i j * (S.X x q i * S.Y x q i - S.X x q j * S.Y x q j)) := by
      rcases h.kind with hu | hc
      · rw [S.chord_square h hu x hq]
      · rw [S.so_κ_of_coincident hc, zero_mul, zero_mul]
    have hextra : Real.sqrt 3 * S.τ i j * (S.κ i j - 1) *
        (S.X x q i * S.Y x q i - S.X x q j * S.Y x q j) = 0 := by
      rcases h.kind with hu | hc
      · rw [S.so_κ_of_unit hu]; ring
      · obtain ⟨hX, hY⟩ := S.coincident_XY h hc x hq
        rw [hX, hY]; ring
    have key := S.phi_algebra (by omega : i < j) (S.κ i j) (S.τ i j) α β (S.X x q) (S.Y x q)
      (S.T x q) (S.T0' x q) (S.Tm' x q)
    unfold Phi PhiGen
    linear_combination hκ - hsum - S.τ i j * hs1 - hs2 - α * (h0' - h0) - β * (hm' - hm) +
      key + hextra

/-- **Proposition 6.7 (i)**. -/
theorem secondOrder_unit {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) (hu : S.IsUnitPair i j)
    (x : ι → ℝ) {γ : ℝ → V → ℂ} (hγ : ContDiffAt ℝ 2 γ 0) (hγ0 : γ 0 = S.p0 x)
    (hγM : ∀ᶠ t in 𝓝 0, γ t ∈ unitSet G) :
    deriv (deriv (fun t => ‖γ t (S.s i) - γ t (S.s j)‖ ^ 2)) 0 =
      2 * S.Phi i j α β x (deriv γ 0) := by
  obtain ⟨μ, hμ1, hμ2⟩ := S.secondOrder_multipliers h x
  obtain ⟨hd, hdd⟩ := curve_facts hγ
  have hi : i ≤ S.m := by have := h.two_le; have := h.le_m; omega
  have hdt : ∀ᶠ t in 𝓝 0, HasDerivAt (fun t => γ t (S.s i) - γ t (S.s j))
      (deriv γ t (S.s i) - deriv γ t (S.s j)) t :=
    hd.mono fun t ht => HasDerivAt.sub (hasDerivAt_pi.1 ht _) (hasDerivAt_pi.1 ht _)
  have h1 : deriv (fun t => ‖γ t (S.s i) - γ t (S.s j)‖ ^ 2) =ᶠ[𝓝 0]
      fun t => 2 * ⟪γ t (S.s i) - γ t (S.s j), deriv γ t (S.s i) - deriv γ t (S.s j)⟫_ℝ :=
    hdt.mono fun t ht => (HasDerivAt.norm_sq ht).deriv
  rw [h1.deriv_eq]
  have hK : HasDerivAt
      (fun t => 2 * ⟪γ t (S.s i) - γ t (S.s j), deriv γ t (S.s i) - deriv γ t (S.s j)⟫_ℝ)
      (2 * (⟪γ 0 (S.s i) - γ 0 (S.s j),
          deriv (deriv γ) 0 (S.s i) - deriv (deriv γ) 0 (S.s j)⟫_ℝ +
        ⟪deriv γ 0 (S.s i) - deriv γ 0 (S.s j), deriv γ 0 (S.s i) - deriv γ 0 (S.s j)⟫_ℝ)) 0 :=
    (HasDerivAt.inner ℝ hdt.self_of_nhds
      (HasDerivAt.sub (hasDerivAt_pi.1 hdd _) (hasDerivAt_pi.1 hdd _))).const_mul 2
  rw [hK.deriv, real_inner_self_eq_norm_sq, hγ0, S.p0_s x hi, S.p0_s x h.le_m]
  have hq := so_deriv_mem_flexSpace hγ hγ0 hγM
  have e1 := hμ1 (deriv (deriv γ) 0)
  have e2 := hμ2 _ hq
  rw [S.pairForm_of_not_coincident x _ (S.so_not_coincident_of_unit hu)] at e1
  rw [S.so_κ_of_unit hu, one_mul] at e2
  have e3 : ∑ e, μ e * rigidityMap G (S.p0 x) (deriv (deriv γ) 0) e =
      -∑ e, μ e * edgeSqNorm G (deriv γ 0) e := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [rigidityMap_second_deriv hγ hγ0 hγM e, mul_neg]
  rw [e1, e3, ← e2]
  ring

/-- The linear form `r ↦ w · (r_y - r_z)`. -/
noncomputable def chordForm (w : ℂ) (y z : V) : (V → ℂ) →ₗ[ℝ] ℝ where
  toFun r := ⟪w, r y - r z⟫_ℝ
  map_add' r r' := by
    simp only [Pi.add_apply]
    rw [add_sub_add_comm, inner_add_right]
  map_smul' c r := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← smul_sub, real_inner_smul_right]

theorem chordForm_apply (w : ℂ) (y z : V) (r : V → ℂ) :
    chordForm w y z r = ⟪w, r y - r z⟫_ℝ := rfl

/-- **Proposition 6.7 (ii)**. -/
theorem secondOrder_coincident {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β)
    (hc : S.IsCoincident i j) (x : ι → ℝ) {γ : ℝ → V → ℂ} (hγ : ContDiffAt ℝ 2 γ 0)
    (hγ0 : γ 0 = S.p0 x) (hγM : ∀ᶠ t in 𝓝 0, γ t ∈ unitSet G) :
    deriv (deriv (fun t => ⟪Complex.I * S.u x i, γ t (S.s i) - γ t (S.s j)⟫_ℝ)) 0 =
      -(2 / Real.sqrt 3) * S.Phi i j α β x (deriv γ 0) := by
  obtain ⟨μ, hμ1, hμ2⟩ := S.secondOrder_multipliers h x
  have hq := so_deriv_mem_flexSpace hγ hγ0 hγM
  have e2 := hμ2 _ hq
  rw [S.so_κ_of_coincident hc, zero_mul, zero_sub] at e2
  have h3 : -(2 / Real.sqrt 3) * -(Real.sqrt 3 / 2) = 1 := by
    have := sqrt3_ne_zero; field_simp
  have hℓ : ∀ r, chordForm (Complex.I * S.u x i) (S.s i) (S.s j) r =
      ∑ e, (-(2 / Real.sqrt 3) * μ e) * rigidityMap G (S.p0 x) r e := by
    intro r
    have e1 := hμ1 r
    rw [S.pairForm_of_coincident x r hc] at e1
    have hs : ∑ e, (-(2 / Real.sqrt 3) * μ e) * rigidityMap G (S.p0 x) r e =
        -(2 / Real.sqrt 3) * ∑ e, μ e * rigidityMap G (S.p0 x) r e := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hs, ← e1, chordForm_apply, ← mul_assoc, h3, one_mul]
  have h2 := second_order_functional hℓ hγ hγ0 hγM
  have hfun : (fun t => ⟪Complex.I * S.u x i, γ t (S.s i) - γ t (S.s j)⟫_ℝ) =
      fun t => chordForm (Complex.I * S.u x i) (S.s i) (S.s j) (γ t) := rfl
  have hs : ∑ e, (-(2 / Real.sqrt 3) * μ e) * edgeSqNorm G (deriv γ 0) e =
      -(2 / Real.sqrt 3) * ∑ e, μ e * edgeSqNorm G (deriv γ 0) e := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hfun, h2, hs, ← e2]
  ring

/-- **Proposition 6.7**, last assertion: if `Φ_ij` is not identically zero on the flexes at a
regular point, the pair is separated (by Lemma 2.5, respectively its coincident analogue
`separated_of_second_order_coincident`). -/
theorem separated_of_Phi {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {x : ι → ℝ}
    (hreg : IsRegular G (S.p0 x)) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x))
    (hΦ : S.Phi i j α β x q ≠ 0) : Separated G (S.p0 x) (S.s i) (S.s j) := by
  obtain ⟨μ, hμ1, hμ2⟩ := S.secondOrder_multipliers h x
  have hi : i ≤ S.m := by have := h.two_le; have := h.le_m; omega
  have e2 := hμ2 q hq
  rcases h.kind with hu | hc
  · refine separated_of_second_order (S.unit x) hreg ?_ (μ := μ) (fun r => ?_) hq ?_
    · rw [S.p0_s x hi, S.p0_s x h.le_m]; exact S.norm_u_sub_of_unit x hu
    · rw [S.p0_s x hi, S.p0_s x h.le_m,
        ← S.pairForm_of_not_coincident x r (S.so_not_coincident_of_unit hu)]
      exact hμ1 r
    · rw [S.so_κ_of_unit hu, one_mul] at e2; rw [e2]; exact hΦ
  · refine separated_of_second_order_coincident (S.unit x) hreg ?_
      ((-(Real.sqrt 3 / 2) : ℝ) • (Complex.I * S.u x i)) (μ := μ) (fun r => ?_) hq ?_
    · rw [S.p0_s x hi, S.p0_s x h.le_m, S.u_eq_of_coincident x hc]
    · rw [real_inner_smul_left, ← S.pairForm_of_coincident x r hc]; exact hμ1 r
    · rw [S.so_κ_of_coincident hc, zero_mul, zero_sub] at e2
      intro h0; apply hΦ; rw [← e2, h0, neg_zero]

end DenseSetting

end FaithfulUnitDistance
