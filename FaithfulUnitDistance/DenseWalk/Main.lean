module

public import FaithfulUnitDistance.DenseWalk.Analytic

@[expose] public section

/-!
# Path components: all pairs (Theorem 7.1)

The helpers are in the namespace `DenseSetting.DWM`.

## Lean route

The proof follows the proof of Theorem 7.1 in the paper, pair type by pair type.

* *Coincident pairs* (`separated_coincident`). If the load `W` or `u_i[a_i] - u_i[a_j]` is outside
  `span(ρ₀, ρₘ)`, (C3) and (C1) (`generic_exists_flex_pairing_ne`) and Lemma 6.3 give a flex with
  `Y_i ≠ Y_j`, respectively `X_i ≠ X_j`, hence `q_{s_i} ≠ q_{s_j}`, and Lemma 2.4 (b) applies.
  Otherwise the pair is degenerate. If `a_i ≠ a_j`, Lemma 7.2 (`radial`) shows that `i`, `j` are
  own. If `a_i = a_j ∉ A_P`, then `i ≠ 0`, and the list of Lemma 6.4 shows that the pair has
  type (U0); Lemma 6.9 gives either a flex with `q_{s_i} ≠ q_{s_j}` (if `W_y ≠ 0`; first order) or
  a flex with `Φ_ij ≠ 0` (if `W_y = 0`). In the remaining cases `i`, `j` are own, and
  Proposition 7.4 or Proposition 7.6 gives a flex with `Φ_ij ≠ 0` (`DWM.generic_Phi`); then
  Proposition 6.7 (`separated_of_Phi`) applies.
* *Unit pairs* (`separated_unit`): the same, with Lemma 2.4 (a).
* *Sites and anchors* (`separated_site_anchor`). The distance is `1` at `p₀`. The first-order form
  is `u_l · (U_{a_l} - U_y)`. For a terminal it is non-zero on `K` by (C4) (`generic_C4_zero`,
  `generic_C4_last`); for an inner position with load outside the span by (C3). Otherwise
  Lemma 7.2 shows that `a_l` and `y` are the two anchors of a terminal `t` and `u_l = ±u_t`. On
  `M`, near `p₀`, at points with `p(a_l) ≠ p(y)` and `|p(s_l) - p(y)| = 1`, two unit circles give
  `p(s_l) = p(t)` or `p(s_l) + p(t) = p(a_l) + p(y)` (`two_unit_circles`, `DWM.circle_step`). For
  `u_l = u_t` the second alternative fails near `p₀`, and `|p(s_l) - p(t)|²` is not identically
  zero by the coincident case (for this we note that `|l - t| ≥ 2`, as consecutive directions
  differ). For `u_l = -u_t` the first alternative fails near `p₀`, and Lemma 7.7 (`opposite`)
  supplies the second function. `|p(a_l) - p(y)|²` is not identically zero by (C2) and
  Lemma 2.4 (b). The product of the two functions vanishes near `p₀` on `M`, contradicting
  `not_eventually_mul_eq_zero` (the chart of Lemma 2.2). The paper phrases this with the zero sets
  in a chart `B`; the germ formulation is equivalent.
* `main` collects the finitely many generic conditions (`Generic.finset_forall`); a pair of sites
  at distance neither `0` nor `1` at `p₀` is separated by `separated_of_dist`, and a pair
  `l' = l + 1` is adjacent.
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

namespace DWM

/-! ### Helpers -/

theorem norm_rot_eq_one (θ : ℝ) : ‖rot θ‖ = 1 := by
  unfold rot
  exact Complex.norm_exp_ofReal_mul_I θ

theorem rot_ne_zero (θ : ℝ) : rot θ ≠ 0 := by
  unfold rot
  exact Complex.exp_ne_zero _

theorem p0_sub (x : ι → ℝ) {i j : ℕ} (hi : i ≤ S.m) (hj : j ≤ S.m) :
    S.p0 x (S.s i) - S.p0 x (S.s j) = rot (x S.φ) * (S.u0 i - S.u0 j) := by
  rw [S.p0_s x hi, S.p0_s x hj]
  simp only [DenseSetting.u]
  ring

theorem norm_p0_sub (x : ι → ℝ) {i j : ℕ} (hi : i ≤ S.m) (hj : j ≤ S.m) :
    ‖S.p0 x (S.s i) - S.p0 x (S.s j)‖ = ‖S.u0 i - S.u0 j‖ := by
  rw [DWM.p0_sub S x hi hj, norm_mul, DWM.norm_rot_eq_one, one_mul]

/-- The load `W` of a pair is supported on `A°`. -/
theorem pairLoad_supp (i j : ℕ) (hj : j ≤ S.m) : ∀ v, v ∉ S.Ao → S.pairLoad i j v = 0 := by
  intro v hv
  simp only [DenseSetting.pairLoad, Finset.sum_apply, Pi.smul_apply]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' : k ≤ S.m := by rw [Finset.mem_Icc] at hk; omega
  have h3 : v ≠ S.anc k := fun h => hv (h ▸ S.anc_mem_Ao hk')
  rw [DWM.single_apply_ne h3, smul_zero]

/-- A load `u[y] - u[z]` with `y, z ∈ A°` is supported on `A°`. -/
theorem termRow_supp {u : ℂ} {y z : V} (hy : y ∈ S.Ao) (hz : z ∈ S.Ao) :
    ∀ v, v ∉ S.Ao → termRow u y z v = 0 := by
  intro v hv
  have h1 : v ≠ y := fun h => hv (h ▸ hy)
  have h2 : v ≠ z := fun h => hv (h ▸ hz)
  simp only [termRow, Pi.sub_apply, DWM.single_apply_ne h1, DWM.single_apply_ne h2, sub_zero]

theorem pairing_single_eq (w : ℂ) {y : V} (hy : y ∈ S.Ao) (q : V → ℂ) :
    ∑ v ∈ S.Ao, ⟪single y w v, q v⟫_ℝ = ⟪w, q y⟫_ℝ := by
  rw [Finset.sum_eq_single y (fun v _ hv => by rw [DWM.single_apply_ne hv, inner_zero_left])
    (fun h => absurd hy h), DWM.single_apply_eq]

/-- The pairing with the rotated load `u[y] - u[z]`. -/
theorem pairing_rotLoad_termRow (x : ι → ℝ) (u : ℂ) {y z : V} (hy : y ∈ S.Ao) (hz : z ∈ S.Ao)
    (q : V → ℂ) :
    pairing S.Ao (S.rotLoad x (termRow u y z)) q = ⟪rot (x S.φ) * u, q y - q z⟫_ℝ := by
  have hfun : S.rotLoad x (termRow u y z) =
      fun v => single y (rot (x S.φ) * u) v - single z (rot (x S.φ) * u) v := by
    funext v
    simp only [DenseSetting.rotLoad, termRow, Pi.sub_apply, mul_sub, single, Pi.single_apply,
      mul_ite, mul_zero]
  rw [pairing, hfun]
  simp only [inner_sub_left, Finset.sum_sub_distrib, DWM.pairing_single_eq S _ hy,
    DWM.pairing_single_eq S _ hz, inner_sub_right]

/-- The inner products of `u` and `J u` for a unit vector `u`. -/
theorem inner_u_facts (x : ι → ℝ) (i : ℕ) :
    ⟪S.u x i, S.u x i⟫_ℝ = 1 ∧ ⟪S.u x i, Complex.I * S.u x i⟫_ℝ = 0 ∧
      ⟪Complex.I * S.u x i, S.u x i⟫_ℝ = 0 ∧
      ⟪Complex.I * S.u x i, Complex.I * S.u x i⟫_ℝ = 1 := by
  refine ⟨by rw [real_inner_self_eq_norm_sq, S.norm_u, one_pow],
    by rw [real_inner_comm, innerI_self_eq_zero], innerI_self_eq_zero _,
    by rw [innerI_innerI_eq_sq, S.norm_u, one_pow]⟩

/-- If `q_{s_i} - q_{s_j} = A u_i + B J u_i` with `(A, B) ≠ 0`, then `q_{s_i} ≠ q_{s_j}`. -/
theorem ne_of_coords {x : ι → ℝ} {q : V → ℂ} {i j : ℕ} {A B : ℝ}
    (h : q (S.s i) - q (S.s j) = A • S.u x i + B • (Complex.I * S.u x i))
    (hAB : A ≠ 0 ∨ B ≠ 0) : q (S.s i) ≠ q (S.s j) := by
  intro he
  rw [he, sub_self] at h
  obtain ⟨h1, h2, h3, h4⟩ := DWM.inner_u_facts S x i
  have hA := congrArg (fun z => ⟪S.u x i, z⟫_ℝ) h
  have hB := congrArg (fun z => ⟪Complex.I * S.u x i, z⟫_ℝ) h
  simp only [inner_zero_right, inner_add_right, real_inner_smul_right, h1, h2, h3, h4] at hA hB
  rcases hAB with hAB | hAB
  · exact hAB (by linarith)
  · exact hAB (by linarith)

omit [Fintype V] in
/-- The anchor pair of a terminal, in either order. -/
theorem pair_eq_cases {c₁ c₂ a a' : V} (h : ({c₁, c₂} : Finset V) = {a, a'}) (hc : c₁ ≠ c₂) :
    (c₁ = a ∧ c₂ = a') ∨ (c₁ = a' ∧ c₂ = a) := by
  have h1 : c₁ ∈ ({a, a'} : Finset V) := by rw [← h]; simp
  have h2 : c₂ ∈ ({a, a'} : Finset V) := by rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.trans h2.symm) hc
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact absurd (h1.trans h2.symm) hc

/-- The degenerate case: Proposition 7.4 or Proposition 7.6. -/
theorem generic_Phi {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β)
    (hij : S.IsCoincident i j → S.IsOwn i ∧ S.IsOwn j) :
    Generic (fun x => ∃ q ∈ flexSpace G (S.p0 x), S.Phi i j α β x q ≠ 0) := by
  by_cases hN : ∃ l ∈ S.partSet i j, ¬ S.IsOwn l
  · exact (S.foreign h hij hN).mono fun x ⟨q, hq, hΦ, _⟩ => ⟨q, hq, hΦ⟩
  · push_neg at hN
    exact (S.extendsAt_generic.and S.loadExtAt_generic).mono fun x ⟨hx, hx'⟩ =>
      S.own h hN hij hx hx'

/-- Proposition 6.7 (ii), (iii) for generic parameters. -/
theorem separated_of_generic_Phi {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β)
    (hg : Generic (fun x => ∃ q ∈ flexSpace G (S.p0 x), S.Phi i j α β x q ≠ 0)) :
    Generic (fun x => Separated G (S.p0 x) (S.s i) (S.s j)) :=
  (hg.and S.regular).mono fun _ ⟨⟨_, hq, hΦ⟩, hreg⟩ => S.separated_of_Phi h hreg hq hΦ

/-- A coincident pair with `i ≠ 0` has type (U0). -/
theorem hasType_U0 {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (hc : S.IsCoincident i j)
    (hi : i ≠ 0) : S.HasType i j .U0 := by
  obtain ⟨T, hT⟩ := (S.pairList_iff hij hj).1 (Or.inl hc)
  cases T with
  | U0 => exact hT
  | U1 => exact absurd hc (S.pairList_U1 hij hj hT).2.1
  | U5 => exact absurd hc (S.pairList_U5 hij hj hT).2.1
  | T1 => exact absurd hc (S.pairList_T1 hij hj hT).2.2.1
  | T2 => exact absurd (S.pairList_T2 hij hj hT).1 hi
  | T3 => exact absurd hc (S.pairList_T3 hij hj hT).2.2.1

/-- (C2) and Lemma 2.4 (b) for anchors `y, z ∈ A°`. -/
theorem not_eventually_anchors_coincide {x : ι → ℝ} (hreg : IsRegular G (S.p0 x))
    (hext : S.ExtendsAt x) {y z : V} (hy : y ∈ S.Ao) (hz : z ∈ S.Ao)
    (hU : ∃ U ∈ S.K x, U y ≠ U z) :
    ¬ ∀ᶠ p in 𝓝[unitSet G] (S.p0 x), ‖p y - p z‖ ^ 2 = 0 := by
  obtain ⟨U, hU, hne⟩ := hU
  obtain ⟨q, hq, hqU, -⟩ := hext U hU 0
  have hsep := separated_of_first_order_coincident (x := y) (y := z) (S.unit x) hreg
    (by rw [S.Ao_zero x _ hy, S.Ao_zero x _ hz]) hq (by rw [hqU _ hy, hqU _ hz]; exact hne)
  intro hev
  exact hsep.1 (hev.mono fun p hp => (pow_eq_zero_iff two_ne_zero).1 hp)

theorem generic_sep_zero :
    Generic (fun x => ¬ ∀ᶠ p in 𝓝[unitSet G] (S.p0 x), ‖p S.a - p S.a'‖ ^ 2 = 0) := by
  refine ((S.generic_exists_ne_zero.and S.extendsAt_generic).and S.regular).mono ?_
  rintro x ⟨⟨hU, hext⟩, hreg⟩
  exact DWM.not_eventually_anchors_coincide S hreg hext
    (DWM.mem_Ao_of_mem_N S (Nat.zero_le _) (DWM.a_mem_N S))
    (DWM.mem_Ao_of_mem_N S (Nat.zero_le _) (DWM.a'_mem_N S)) hU

theorem generic_sep_last :
    Generic (fun x => ¬ ∀ᶠ p in 𝓝[unitSet G] (S.p0 x), ‖p S.b - p S.b'‖ ^ 2 = 0) := by
  refine ((S.generic_exists_ne_last.and S.extendsAt_generic).and S.regular).mono ?_
  rintro x ⟨⟨hU, hext⟩, hreg⟩
  exact DWM.not_eventually_anchors_coincide S hreg hext
    (DWM.mem_Ao_of_mem_N S le_rfl (DWM.b_mem_N S)) (DWM.mem_Ao_of_mem_N S le_rfl (DWM.b'_mem_N S)) hU

/-- The two unit circles at the end of the proof of Theorem 7.1: if `s ~ c₁` and `t ~ c₁, c₂`,
and `|p(s) - p(c₂)| = 1` near `p₀` on `M`, then at the points with `p(c₁) ≠ p(c₂)` either
`p(s) = p(t)` or `p(s) + p(t) = p(c₁) + p(c₂)`; so if `g` vanishes near `p₀` wherever one of these
holds, `|p(c₁) - p(c₂)|² g` vanishes near `p₀` on `M`, which is impossible if neither factor
vanishes identically near `p₀` on `M`. -/
theorem circle_step {p₀ : V → ℂ} (hp : p₀ ∈ unitSet G) (hreg : IsRegular G p₀) {s t c₁ c₂ : V}
    (hsc : G.Adj s c₁) (htc₁ : G.Adj t c₁) (htc₂ : G.Adj t c₂)
    (hc : ¬ ∀ᶠ p in 𝓝[unitSet G] p₀, ‖p c₁ - p c₂‖ ^ 2 = 0)
    {g : (V → ℂ) → ℝ} (hg : AnalyticOnNhd ℝ g Set.univ)
    (hg0 : ¬ ∀ᶠ p in 𝓝[unitSet G] p₀, g p = 0)
    (hsplit : ∀ᶠ p in 𝓝 p₀, (p s = p t ∨ p s + p t = p c₁ + p c₂) → g p = 0) :
    ¬ ∀ᶠ p in 𝓝[unitSet G] p₀, ‖p s - p c₂‖ = 1 := by
  intro hev
  refine chart_not_eventually_mul_eq_zero (f := fun p : V → ℂ => ‖p c₁ - p c₂‖ ^ 2) hp hreg
    (analyticOnNhd_normSq_sub c₁ c₂) hg hc hg0 ?_
  filter_upwards [hev, self_mem_nhdsWithin, nhdsWithin_le_nhds hsplit] with p h1 hpM hsp
  have hM : ∀ u v, G.Adj u v → ‖p u - p v‖ = 1 := hpM
  show ‖p c₁ - p c₂‖ ^ 2 * g p = 0
  by_cases h12 : p c₁ = p c₂
  · rw [h12, sub_self, norm_zero]
    ring
  · rw [hsp (two_unit_circles h12 (hM _ _ hsc) h1 (hM _ _ htc₁) (hM _ _ htc₂)), mul_zero]

/-- Sites against anchors, `u_l = u_t`. -/
theorem site_anchor_coinc {l k : ℕ} (hl : l ≤ S.m) (hk : k ≤ S.m) {c₁ c₂ : V}
    (hsc : G.Adj (S.s l) c₁) (htc₁ : G.Adj (S.s k) c₁) (htc₂ : G.Adj (S.s k) c₂)
    (hc₁ : c₁ ∈ S.Ao) (hc₂ : c₂ ∈ S.Ao) (hu : S.u0 l = S.u0 k)
    (hsep : Generic (fun x => Separated G (S.p0 x) (S.s l) (S.s k)))
    (hC2 : Generic (fun x => ¬ ∀ᶠ p in 𝓝[unitSet G] (S.p0 x), ‖p c₁ - p c₂‖ ^ 2 = 0)) :
    Generic (fun x => ¬ ∀ᶠ p in 𝓝[unitSet G] (S.p0 x), ‖p (S.s l) - p c₂‖ = 1) := by
  refine ((hsep.and hC2).and S.regular).mono ?_
  rintro x ⟨⟨hs, hc⟩, hreg⟩
  refine DWM.circle_step (S.unit x) hreg hsc htc₁ htc₂ hc
    (analyticOnNhd_normSq_sub (S.s l) (S.s k)) ?_ ?_
  · intro hev
    exact hs.1 (hev.mono fun p hp => (pow_eq_zero_iff two_ne_zero).1 hp)
  · have hne : S.p0 x (S.s l) + S.p0 x (S.s k) - S.p0 x c₁ - S.p0 x c₂ ≠ 0 := by
      rw [S.p0_s x hl, S.p0_s x hk, S.Ao_zero x _ hc₁, S.Ao_zero x _ hc₂]
      simp only [DenseSetting.u]
      rw [hu]
      intro h
      have h' : rot (x S.φ) * S.u0 k = 0 := by linear_combination (1 / 2 : ℂ) * h
      rcases mul_eq_zero.1 h' with h' | h'
      · exact DWM.rot_ne_zero _ h'
      · exact DWM.u0_ne_zero S k h'
    have hcont : Continuous (fun p : V → ℂ => p (S.s l) + p (S.s k) - p c₁ - p c₂) := by
      fun_prop
    have hev : ∀ᶠ p in 𝓝 (S.p0 x), p (S.s l) + p (S.s k) - p c₁ - p c₂ ≠ 0 :=
      hcont.continuousAt.eventually_ne hne
    filter_upwards [hev] with p hp h
    rcases h with h | h
    · simp [h]
    · exact absurd (by rw [h]; ring) hp

/-- Sites against anchors, `u_l = -u_t`. -/
theorem site_anchor_opp {l k : ℕ} (hl : l ≤ S.m) (hk : k ≤ S.m) {c₁ c₂ : V}
    (hsc : G.Adj (S.s l) c₁) (htc₁ : G.Adj (S.s k) c₁) (htc₂ : G.Adj (S.s k) c₂)
    (hu : S.u0 l = -S.u0 k) (w : (ι → ℝ) → ℂ)
    (hopp : Generic (fun x => ¬ ∀ᶠ p in 𝓝[unitSet G] (S.p0 x),
      ⟪w x, p (S.s l) + p (S.s k) - p c₁ - p c₂⟫_ℝ = 0))
    (hC2 : Generic (fun x => ¬ ∀ᶠ p in 𝓝[unitSet G] (S.p0 x), ‖p c₁ - p c₂‖ ^ 2 = 0)) :
    Generic (fun x => ¬ ∀ᶠ p in 𝓝[unitSet G] (S.p0 x), ‖p (S.s l) - p c₂‖ = 1) := by
  refine ((hopp.and hC2).and S.regular).mono ?_
  rintro x ⟨⟨ho, hc⟩, hreg⟩
  refine DWM.circle_step (S.unit x) hreg hsc htc₁ htc₂ hc
    (analyticOnNhd_inner_four (w x) (S.s l) (S.s k) c₁ c₂) ho ?_
  have hne : S.p0 x (S.s l) - S.p0 x (S.s k) ≠ 0 := by
    rw [DWM.p0_sub S x hl hk, hu]
    intro h
    rcases mul_eq_zero.1 h with h' | h'
    · exact DWM.rot_ne_zero _ h'
    · exact DWM.u0_ne_zero S k (by linear_combination (-1 / 2 : ℂ) * h')
  have hcont : Continuous (fun p : V → ℂ => p (S.s l) - p (S.s k)) := by fun_prop
  have hev : ∀ᶠ p in 𝓝 (S.p0 x), p (S.s l) - p (S.s k) ≠ 0 :=
    hcont.continuousAt.eventually_ne hne
  filter_upwards [hev] with p hp h
  rcases h with h | h
  · exact absurd (by rw [h, sub_self]) hp
  · have h0 : p (S.s l) + p (S.s k) - p c₁ - p c₂ = 0 := by rw [h]; ring
    rw [h0, inner_zero_right]

end DWM

/-- **Theorem 7.1**, coincident pairs of sites of `P`. -/
theorem separated_coincident {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m)
    (hc : S.IsCoincident i j) :
    Generic (fun x => Separated G (S.p0 x) (S.s i) (S.s j)) := by
  have hi : i ≤ S.m := by omega
  have hd : ∀ x, S.p0 x (S.s i) = S.p0 x (S.s j) := fun x => by
    rw [S.p0_s x hi, S.p0_s x hj]
    simp only [DenseSetting.u]
    rw [show S.u0 i = S.u0 j from hc]
  -- the first-order test
  have first : Generic (fun x => ∃ q ∈ flexSpace G (S.p0 x), q (S.s i) ≠ q (S.s j)) →
      Generic (fun x => Separated G (S.p0 x) (S.s i) (S.s j)) := fun hg =>
    (hg.and S.regular).mono fun x ⟨⟨q, hq, hne⟩, hreg⟩ =>
      separated_of_first_order_coincident (S.unit x) hreg (hd x) hq hne
  by_cases hW : S.pairLoad i j ∈ S.rowSpan
  · by_cases hR : termRow (S.u0 i) (S.anc i) (S.anc j) ∈ S.rowSpan
    · -- a degenerate pair
      obtain ⟨α, β, hD⟩ := IsDegenerate.exists_degenPair S hij hj (Or.inr ⟨hc, hW, hR⟩)
      have ownCase : S.IsOwn i ∧ S.IsOwn j →
          Generic (fun x => Separated G (S.p0 x) (S.s i) (S.s j)) := fun hown =>
        DWM.separated_of_generic_Phi S hD (DWM.generic_Phi S hD fun _ => hown)
      by_cases hne : S.anc i = S.anc j
      · by_cases hy : S.anc i ∈ S.AP
        · exact ownCase ⟨hy, by show S.anc j ∈ S.AP; rw [← hne]; exact hy⟩
        · -- `a_i = a_j ∉ A_P`: Lemma 6.9
          have hi0 : i ≠ 0 := by
            rintro rfl
            rw [DWM.anc_zero] at hy
            exact hy (by simp [DenseSetting.AP])
          have hU0 := DWM.hasType_U0 S hij hj hc hi0
          by_cases hWy : S.pairLoad i j (S.anc i) = 0
          · exact DWM.separated_of_generic_Phi S hD
              (S.sameAnchor_nonzero hD hU0 hy rfl hne.symm hWy)
          · exact first (S.sameAnchor_ne hij hj hU0 hy rfl hne.symm hWy)
      · -- `a_i ≠ a_j`: Lemma 7.2
        refine ownCase ?_
        rcases S.radial i hne hR with ⟨hp, -⟩ | ⟨hp, -⟩
        · rcases DWM.pair_eq_cases hp hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by simp [DenseSetting.IsOwn, DenseSetting.AP, h1],
              by simp [DenseSetting.IsOwn, DenseSetting.AP, h2]⟩
          · exact ⟨by simp [DenseSetting.IsOwn, DenseSetting.AP, h1],
              by simp [DenseSetting.IsOwn, DenseSetting.AP, h2]⟩
        · rcases DWM.pair_eq_cases hp hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by simp [DenseSetting.IsOwn, DenseSetting.AP, h1],
              by simp [DenseSetting.IsOwn, DenseSetting.AP, h2]⟩
          · exact ⟨by simp [DenseSetting.IsOwn, DenseSetting.AP, h1],
              by simp [DenseSetting.IsOwn, DenseSetting.AP, h2]⟩
    · -- `u_i[a_i] - u_i[a_j]` outside the span: `X_i ≠ X_j`
      refine first ((S.generic_exists_flex_pairing_ne
        (DWM.termRow_supp S (S.anc_mem_Ao hi) (S.anc_mem_Ao hj)) hR).mono ?_)
      rintro x ⟨q, hq, hne⟩
      obtain ⟨e1, e2, -, -⟩ := S.firstOrder_coincident hij hj hc x hq
      exact ⟨q, hq, DWM.ne_of_coords S e1 (Or.inl (by rw [e2]; exact hne))⟩
  · -- the load outside the span: `Y_i ≠ Y_j`
    refine first ((S.generic_exists_flex_pairing_ne (DWM.pairLoad_supp S i j hj) hW).mono ?_)
    rintro x ⟨q, hq, hne⟩
    obtain ⟨e1, -, e3, e4⟩ := S.firstOrder_coincident hij hj hc x hq
    have hY : -(Real.sqrt 3 / 2) * (S.Y x q i - S.Y x q j) ≠ 0 := by rw [e3, e4]; exact hne
    exact ⟨q, hq, DWM.ne_of_coords S e1 (Or.inr (right_ne_zero_of_mul hY))⟩

/-- **Theorem 7.1**, unit pairs of sites of `P`. -/
theorem separated_unit {i j : ℕ} (hij : i + 2 ≤ j) (hj : j ≤ S.m) (hu : S.IsUnitPair i j) :
    Generic (fun x => Separated G (S.p0 x) (S.s i) (S.s j)) := by
  have hi : i ≤ S.m := by omega
  have hd : ∀ x, ‖S.p0 x (S.s i) - S.p0 x (S.s j)‖ = 1 := fun x => by
    rw [DWM.norm_p0_sub S x hi hj]; exact hu
  have hnc : ¬ S.IsCoincident i j := fun hc => by
    have h1 : ‖S.u0 i - S.u0 j‖ = 1 := hu
    rw [show S.u0 i = S.u0 j from hc, sub_self, norm_zero] at h1
    exact zero_ne_one h1
  by_cases hW : S.pairLoad i j ∈ S.rowSpan
  · obtain ⟨α, β, hD⟩ := IsDegenerate.exists_degenPair S hij hj (Or.inl ⟨hu, hW⟩)
    exact DWM.separated_of_generic_Phi S hD (DWM.generic_Phi S hD fun hc => absurd hc hnc)
  · refine ((S.generic_exists_flex_pairing_ne (DWM.pairLoad_supp S i j hj) hW).and
      S.regular).mono ?_
    rintro x ⟨⟨q, hq, hne⟩, hreg⟩
    obtain ⟨e1, e2⟩ := S.firstOrder_unit hij hj hu x hq
    refine separated_of_first_order_unit (S.unit x) hreg (hd x) hq ?_
    rw [S.p0_s x hi, S.p0_s x hj, e1, e2]
    exact hne

/-- **Theorem 7.1**, a site of `P` against an anchor of `A°` not adjacent to it. -/
theorem separated_site_anchor {l : ℕ} (hl : l ≤ S.m) {y : V} (hy : y ∈ S.Ao)
    (hny : ¬ G.Adj (S.s l) y) :
    Generic (fun x => Separated G (S.p0 x) (S.s l) y) := by
  have hd : ∀ x, ‖S.p0 x (S.s l) - S.p0 x y‖ = 1 := fun x => by
    rw [S.p0_s x hl, S.Ao_zero x y hy, sub_zero, S.norm_u]
  suffices H : Generic (fun x => ¬ ∀ᶠ p in 𝓝[unitSet G] (S.p0 x), ‖p (S.s l) - p y‖ = 1) by
    exact H.mono fun x hx =>
      ⟨not_eventually_norm_eq (S.unit x) (by rw [hd x]; exact one_ne_zero), hx⟩
  have hsc : G.Adj (S.s l) (S.anc l) := (mem_N.1 (S.anc_mem_N hl)).1
  have hne : S.anc l ≠ y := fun h => hny (h ▸ hsc)
  have hancAo := S.anc_mem_Ao hl
  -- the first-order test, with the form `u_l · (U_{a_l} - U_y)`
  have hfo : ∀ x, IsRegular G (S.p0 x) → ∀ q ∈ flexSpace G (S.p0 x),
      ⟪S.u x l, q (S.anc l) - q y⟫_ℝ ≠ 0 →
        ¬ ∀ᶠ p in 𝓝[unitSet G] (S.p0 x), ‖p (S.s l) - p y‖ = 1 := by
    intro x hreg q hq hne'
    refine (separated_of_first_order_unit (S.unit x) hreg (hd x) hq ?_).2
    have hsp : ⟪S.u x l, q (S.s l)⟫_ℝ = ⟪S.u x l, q (S.anc l)⟫_ℝ :=
      S.flex_spoke x hq hl (S.anc_mem_N hl)
    rw [S.p0_s x hl, S.Ao_zero x y hy, sub_zero, inner_sub_right, hsp, ← inner_sub_right]
    exact hne'
  -- the generic version of the first-order test, for (C4)
  have hC4 : Generic (fun x => ∃ U ∈ S.K x, ⟪S.u x l, U (S.anc l) - U y⟫_ℝ ≠ 0) →
      Generic (fun x => ¬ ∀ᶠ p in 𝓝[unitSet G] (S.p0 x), ‖p (S.s l) - p y‖ = 1) := fun hg =>
    ((hg.and S.extendsAt_generic).and S.regular).mono fun x ⟨⟨⟨U, hU, hUne⟩, hext⟩, hreg⟩ => by
      obtain ⟨q, hq, hqU, -⟩ := hext U hU 0
      refine hfo x hreg q hq ?_
      rw [hqU _ hancAo, hqU _ hy]
      exact hUne
  rcases Nat.eq_zero_or_pos l with hl0 | hl0
  · -- `s_l = s₀`: (C4)
    subst hl0
    have hy' : y ∉ ({S.a, S.a'} : Finset V) := by
      intro h
      have h' : y = S.a ∨ y = S.a' := by simpa using h
      rcases h' with h' | h'
      · exact hny (h' ▸ (mem_N.1 (DWM.a_mem_N S)).1)
      · exact hny (h' ▸ (mem_N.1 (DWM.a'_mem_N S)).1)
    refine hC4 ((S.generic_C4_zero (y := S.a) (by simp) hy hy').mono fun x h => ?_)
    rw [DWM.anc_zero]
    exact h
  rcases eq_or_lt_of_le hl with hlm | hlm
  · -- `s_l = sₘ`: (C4)
    subst hlm
    have hy' : y ∉ ({S.b, S.b'} : Finset V) := by
      intro h
      have h' : y = S.b ∨ y = S.b' := by simpa using h
      rcases h' with h' | h'
      · exact hny (h' ▸ (mem_N.1 (DWM.b_mem_N S)).1)
      · exact hny (h' ▸ (mem_N.1 (DWM.b'_mem_N S)).1)
    refine hC4 ((S.generic_C4_last (y := S.b) (by simp) hy hy').mono fun x h => ?_)
    rw [DWM.anc_last]
    exact h
  -- an inner site
  by_cases hR : termRow (S.u0 l) (S.anc l) y ∈ S.rowSpan
  · rcases S.radial l hne hR with ⟨hpair, hu⟩ | ⟨hpair, hu⟩
    · -- `a_l` and `y` are the anchors of `s₀`
      have hcc := DWM.pair_eq_cases hpair hne
      have htc₁ : G.Adj (S.s 0) (S.anc l) := by
        rcases hcc with ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [h1]; exact (mem_N.1 (DWM.a_mem_N S)).1
        · rw [h1]; exact (mem_N.1 (DWM.a'_mem_N S)).1
      have htc₂ : G.Adj (S.s 0) y := by
        rcases hcc with ⟨-, h2⟩ | ⟨-, h2⟩
        · rw [h2]; exact (mem_N.1 (DWM.a'_mem_N S)).1
        · rw [h2]; exact (mem_N.1 (DWM.a_mem_N S)).1
      have hC2 : Generic (fun x => ¬ ∀ᶠ p in 𝓝[unitSet G] (S.p0 x),
          ‖p (S.anc l) - p y‖ ^ 2 = 0) := by
        refine (DWM.generic_sep_zero S).mono fun x hx hev => hx (hev.mono fun p hp => ?_)
        rcases hcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at hp; exact hp
        · rw [h1, h2, norm_sub_rev] at hp; exact hp
      rcases hu with hu | hu
      · -- `u_l = u₀`
        have hl2 : 2 ≤ l := by
          by_contra h
          have hl1 : l = 1 := by omega
          subst hl1
          exact DWM.u0_succ_ne S 0 hu
        exact DWM.site_anchor_coinc S hl (Nat.zero_le _) hsc htc₁ htc₂ hancAo hy hu
          ((S.separated_coincident (by omega) hl hu.symm).mono fun x h => separated_swap h) hC2
      · -- `u_l = -u₀`: Lemma 7.7 for the opposite pair `(0, l)`
        have hop : S.OppPair 0 l := ⟨hl0, hl, Or.inl ⟨rfl, hlm⟩, hu⟩
        have hadj : G.Adj (S.s (oppInner 0 l)) (S.oppX 0) ∨
            G.Adj (S.s (oppInner 0 l)) (S.oppX' 0) := by
          have hin : oppInner 0 l = l := by simp [DenseSetting.oppInner]
          rw [hin, DWM.oppX_zero, DWM.oppX'_zero]
          rcases hcc with ⟨h1, -⟩ | ⟨h1, -⟩
          · left; rw [← h1]; exact hsc
          · right; rw [← h1]; exact hsc
        have hEq : ∀ p : V → ℂ, p (S.s 0) + p (S.s l) - p S.a - p S.a' =
            p (S.s l) + p (S.s 0) - p (S.anc l) - p y := by
          intro p
          rcases hcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]; ring
          · rw [h1, h2]; ring
        refine DWM.site_anchor_opp S hl (Nat.zero_le _) hsc htc₁ htc₂ hu
          (fun x => Complex.I * S.u x (S.oppTerm 0 l)) ?_ hC2
        refine (S.opposite hop hadj).mono fun x hx hev => hx (hev.mono fun p hp => ?_)
        rw [DWM.oppX_zero, DWM.oppX'_zero, hEq p]
        exact hp
    · -- `a_l` and `y` are the anchors of `sₘ`
      have hcc := DWM.pair_eq_cases hpair hne
      have htc₁ : G.Adj (S.s S.m) (S.anc l) := by
        rcases hcc with ⟨h1, -⟩ | ⟨h1, -⟩
        · rw [h1]; exact (mem_N.1 (DWM.b_mem_N S)).1
        · rw [h1]; exact (mem_N.1 (DWM.b'_mem_N S)).1
      have htc₂ : G.Adj (S.s S.m) y := by
        rcases hcc with ⟨-, h2⟩ | ⟨-, h2⟩
        · rw [h2]; exact (mem_N.1 (DWM.b'_mem_N S)).1
        · rw [h2]; exact (mem_N.1 (DWM.b_mem_N S)).1
      have hC2 : Generic (fun x => ¬ ∀ᶠ p in 𝓝[unitSet G] (S.p0 x),
          ‖p (S.anc l) - p y‖ ^ 2 = 0) := by
        refine (DWM.generic_sep_last S).mono fun x hx hev => hx (hev.mono fun p hp => ?_)
        rcases hcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2] at hp; exact hp
        · rw [h1, h2, norm_sub_rev] at hp; exact hp
      rcases hu with hu | hu
      · -- `u_l = uₘ`
        have hl2 : l + 2 ≤ S.m := by
          by_contra h
          have h' : l + 1 = S.m := by omega
          apply DWM.u0_succ_ne S l
          rw [h']
          exact hu.symm
        exact DWM.site_anchor_coinc S hl le_rfl hsc htc₁ htc₂ hancAo hy hu
          (S.separated_coincident hl2 le_rfl hu) hC2
      · -- `u_l = -uₘ`: Lemma 7.7 for the opposite pair `(l, m)`
        have hl0' : l ≠ 0 := by omega
        have hop : S.OppPair l S.m := ⟨hlm, le_rfl, Or.inr ⟨hl0, rfl⟩, by rw [hu, neg_neg]⟩
        have hadj : G.Adj (S.s (oppInner l S.m)) (S.oppX l) ∨
            G.Adj (S.s (oppInner l S.m)) (S.oppX' l) := by
          have hin : oppInner l S.m = l := by simp [DenseSetting.oppInner, hl0']
          rw [hin, DWM.oppX_pos S hl0', DWM.oppX'_pos S hl0']
          rcases hcc with ⟨h1, -⟩ | ⟨h1, -⟩
          · left; rw [← h1]; exact hsc
          · right; rw [← h1]; exact hsc
        have hEq : ∀ p : V → ℂ, p (S.s l) + p (S.s S.m) - p S.b - p S.b' =
            p (S.s l) + p (S.s S.m) - p (S.anc l) - p y := by
          intro p
          rcases hcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [h1, h2]
          · rw [h1, h2]; ring
        refine DWM.site_anchor_opp S hl le_rfl hsc htc₁ htc₂ hu
          (fun x => Complex.I * S.u x (S.oppTerm l S.m)) ?_ hC2
        refine (S.opposite hop hadj).mono fun x hx hev => hx (hev.mono fun p hp => ?_)
        rw [DWM.oppX_pos S hl0', DWM.oppX'_pos S hl0', hEq p]
        exact hp
  · -- the load `u_l[a_l] - u_l[y]` outside the span: (C3)
    refine ((S.generic_exists_flex_pairing_ne (DWM.termRow_supp S hancAo hy) hR).and
      S.regular).mono ?_
    rintro x ⟨⟨q, hq, hne'⟩, hreg⟩
    refine hfo x hreg q hq ?_
    rw [DWM.pairing_rotLoad_termRow S x _ hancAo hy] at hne'
    exact hne'

namespace DWM

/-- Pairs of sites, in increasing order. -/
theorem separated_sites_lt {i j : ℕ} (hij : i < j) (hj : j ≤ S.m) :
    Generic (fun x => ¬ G.Adj (S.s i) (S.s j) → Separated G (S.p0 x) (S.s i) (S.s j)) := by
  by_cases h1 : j = i + 1
  · subst h1
    exact Generic.of_forall fun x hadj => absurd (S.s_adj i (by omega)) hadj
  have hij2 : i + 2 ≤ j := by omega
  by_cases hc : S.IsCoincident i j
  · exact (S.separated_coincident hij2 hj hc).mono fun x h _ => h
  by_cases hu : S.IsUnitPair i j
  · exact (S.separated_unit hij2 hj hu).mono fun x h _ => h
  have hd := S.pairList_other hij2 hj (by rintro (h | h); exact hc h; exact hu h)
  have h3 : Real.sqrt 3 ≠ 1 := by
    intro h
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
    rw [h] at this
    norm_num at this
  have h0 : ‖S.u0 i - S.u0 j‖ ≠ 0 := by
    rcases hd with hd | hd
    · rw [hd]; exact sqrt3_pos.ne'
    · rw [hd]; norm_num
  have h1' : ‖S.u0 i - S.u0 j‖ ≠ 1 := by
    rcases hd with hd | hd
    · rw [hd]; exact h3
    · rw [hd]; norm_num
  refine Generic.of_forall fun x _ => separated_of_dist (S.unit x) ?_ ?_
  · rw [DWM.norm_p0_sub S x (by omega) hj]; exact h0
  · rw [DWM.norm_p0_sub S x (by omega) hj]; exact h1'

/-- Pairs of sites. -/
theorem separated_sites {l l' : ℕ} (hl : l ≤ S.m) (hl' : l' ≤ S.m) :
    Generic (fun x => S.s l ≠ S.s l' → ¬ G.Adj (S.s l) (S.s l') →
      Separated G (S.p0 x) (S.s l) (S.s l')) := by
  rcases lt_trichotomy l l' with h | rfl | h
  · exact (DWM.separated_sites_lt S h hl').mono fun x hx _ hadj => hx hadj
  · exact Generic.of_forall fun x hne => absurd rfl hne
  · exact (DWM.separated_sites_lt S h hl).mono fun x hx _ hadj =>
      separated_swap (hx (fun h' => hadj h'.symm))

end DWM

/-- **Theorem 7.1.** For generic parameters every non-adjacent pair that consists of two sites of
`P`, or of a site of `P` and an anchor in `A°`, is separated at `p₀`. -/
theorem main :
    Generic (fun x => ∀ v w : V, v ≠ w → ¬ G.Adj v w →
      ((S.IsSite v ∧ S.IsSite w) ∨ (S.IsSite v ∧ w ∈ S.Ao)) →
        Separated G (S.p0 x) v w) := by
  have h1 := Generic.finset_forall ((range (S.m + 1)) ×ˢ (range (S.m + 1)))
    (R := fun k x => S.s k.1 ≠ S.s k.2 → ¬ G.Adj (S.s k.1) (S.s k.2) →
      Separated G (S.p0 x) (S.s k.1) (S.s k.2))
    (fun k hk => by
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hk
      exact DWM.separated_sites S (by omega) (by omega))
  have h2 := Generic.finset_forall ((range (S.m + 1)) ×ˢ S.Ao)
    (R := fun k x => ¬ G.Adj (S.s k.1) k.2 → Separated G (S.p0 x) (S.s k.1) k.2)
    (fun k hk => by
      rw [Finset.mem_product, Finset.mem_range] at hk
      by_cases hadj : G.Adj (S.s k.1) k.2
      · exact Generic.of_forall fun x h => absurd hadj h
      · exact (S.separated_site_anchor (by omega) hk.2 hadj).mono fun x h _ => h)
  refine (h1.and h2).mono ?_
  rintro x ⟨hx1, hx2⟩ v w hvw hadj (⟨⟨l, hl, rfl⟩, ⟨l', hl', rfl⟩⟩ | ⟨⟨l, hl, rfl⟩, hw⟩)
  · exact hx1 (l, l') (by rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]; omega)
      hvw hadj
  · exact hx2 (l, w) (by rw [Finset.mem_product, Finset.mem_range]; exact ⟨by omega, hw⟩) hadj

end DenseSetting

end FaithfulUnitDistance
