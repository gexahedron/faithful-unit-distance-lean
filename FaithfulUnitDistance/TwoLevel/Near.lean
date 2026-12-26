module

public import FaithfulUnitDistance.TwoLevel.Forms

@[expose] public section

/-!
# Lemma 5.6 of the paper (pairs near distance `0` or `1`), (C6) of Theorem 5.8, and the sentence
on simultaneous choices

* `NearKind`: the kinds (N1)–(N6) of Lemma 5.6, for an ordered pair (each kind that is not
  symmetric is listed in both orders).
* `near`: **Lemma 5.6.** For generic parameters every pair of distinct non-adjacent vertices whose
  distance in `p₀` is `0` or `1` is of one of the kinds (N1)–(N6).
* `chart_C6`: **(C6) of Theorem 5.8.**
* `chart_simultaneous_flex`: the sentence after Theorem 5.8 on simultaneous choices, from
  `chart_simultaneous` (Theorem 3.18) applied to the space of flexes.

## Deviations from the paper

In the proof of Lemma 5.6 the paper argues that each remaining squared distance is a non-constant
analytic function. Here each case gets an explicit parameter value at which the distance exceeds
`1` (`exists_far`); the analytic function `d²(d² - 1)` is then non-zero somewhere, hence
generically non-zero. (N3) is stated as "two sites outside the packets in one component of
`G - A`"; two distinct such sites lie in a component with at least two sites, a path component.
(N5) for a site `t_e` and a corner `k` of its packet is stated without `k ∉ e`: for a non-adjacent
pair this holds automatically.
-/

set_option linter.unusedSectionVars false

namespace FaithfulUnitDistance

namespace TwoLevel

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-! ### Analyticity of the positions -/

theorem an_zOf (v : V) : An (fun x : Param G A → ℝ => zOf x v) := by
  unfold zOf
  cases pkOf G A v with
  | some C => exact An.expI _
  | none => exact An.const _

theorem an_p0 (W : HexWalk G A) (v : V) : An (fun x => p0 W x v) := by
  classical
  have hz := an_zOf (G := G) (A := A) v
  by_cases hv : v ∈ A
  · by_cases hc : IsCorner G A v
    · simp only [p0, hv, hc, ↓reduceIte]
      exact An.add hz (An.mul (An.expI _) hz)
    · simp only [p0, hv, hc, ↓reduceIte]
      exact An.const _
  · by_cases hp : IsPacketSite G A v
    · simp only [p0, udir, hv, hp, ↓reduceIte]
      exact hz
    · simp only [p0, udir, hv, hp, ↓reduceIte]
      exact An.mul (An.expI _) (An.const _)

/-! ### The kinds of vertices -/

theorem vertex_cases (v : V) : v ∈ Acirc G A ∨ (∃ C : Pk G A, v ∈ C.1) ∨
    (∃ C : Pk G A, IsSiteOf G C.1 v) ∨ IsOutside G A v := by
  by_cases hv : v ∈ A
  · by_cases hc : IsCorner G A v
    · obtain ⟨C, hC, hvC⟩ := hc
      exact Or.inr (Or.inl ⟨⟨C, hC⟩, hvC⟩)
    · exact Or.inl (mem_Acirc.2 ⟨hv, hc⟩)
  · by_cases hp : IsPacketSite G A v
    · exact Or.inr (Or.inr (Or.inl hp.exists_pk))
    · exact Or.inr (Or.inr (Or.inr ⟨hv, hp⟩))

/-- The kinds (N1)–(N6) of Lemma 5.6, for the ordered pair `(u, v)`. -/
def NearKind (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (u v : V) : Prop :=
  -- (N1) two anchors in `A°`
  (u ∈ Acirc G A ∧ v ∈ Acirc G A) ∨
  -- (N2) an anchor in `A°` and a site outside the packets
  (u ∈ Acirc G A ∧ IsOutside G A v) ∨ (IsOutside G A u ∧ v ∈ Acirc G A) ∨
  -- (N3) two sites of one component of `G - A` (outside the packets)
  (IsOutside G A u ∧ IsOutside G A v ∧ comp G A u = comp G A v) ∨
  -- (N4) two sites of one packet
  (∃ C : Pk G A, IsSiteOf G C.1 u ∧ IsSiteOf G C.1 v) ∨
  -- (N5) a site of a packet and a corner of the packet
  (∃ C : Pk G A, IsSiteOf G C.1 u ∧ v ∈ C.1) ∨ (∃ C : Pk G A, u ∈ C.1 ∧ IsSiteOf G C.1 v) ∨
  -- (N6) a site `t` of a packet and an anchor `x ∈ A°`, `x ≠ r_t`
  (IsPacketSite G A u ∧ v ∈ Acirc G A ∧ v ≠ third G A u) ∨
  (u ∈ Acirc G A ∧ IsPacketSite G A v ∧ u ≠ third G A v)

/-! ### Explicit parameter values -/

theorem exp_neg_arg_mul {u : ℂ} (hu : ‖u‖ = 1) : Complex.exp (↑(-arg u) * I) * u = 1 := by
  have e := Complex.norm_mul_exp_arg_mul_I u
  rw [hu, Complex.ofReal_one, one_mul] at e
  calc Complex.exp (↑(-arg u) * I) * u
      = Complex.exp (↑(-arg u) * I) * Complex.exp (↑(arg u) * I) := by rw [e]
    _ = 1 := by
      rw [← Complex.exp_add, show (↑(-arg u) : ℂ) * I + ↑(arg u) * I = 0 by push_cast; ring,
        Complex.exp_zero]

theorem exp_pi_sub_arg_mul {u : ℂ} (hu : ‖u‖ = 1) :
    Complex.exp (↑(Real.pi - arg u) * I) * u = -1 := by
  have e := Complex.norm_mul_exp_arg_mul_I u
  rw [hu, Complex.ofReal_one, one_mul] at e
  calc Complex.exp (↑(Real.pi - arg u) * I) * u
      = Complex.exp (↑(Real.pi - arg u) * I) * Complex.exp (↑(arg u) * I) := by rw [e]
    _ = -1 := by
      rw [← Complex.exp_add, show (↑(Real.pi - arg u) : ℂ) * I + ↑(arg u) * I = ↑Real.pi * I by
        push_cast; ring, Complex.exp_pi_mul_I]

theorem one_lt_norm_of_eq {z : ℂ} {r : ℝ} (h : z = r) (hr : 1 < |r|) : 1 < ‖z‖ := by
  rw [h, Complex.norm_real, Real.norm_eq_abs]
  exact hr

theorem p0_corner (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (x : Param G A → ℝ) {C : Pk G A} {i : V} (hi : i ∈ C.1) :
    p0 W x i = Complex.exp (↑(x (.inr (.inl C))) * I) +
      Complex.exp (↑(x (.inr (.inr i))) * I) * Complex.exp (↑(x (.inr (.inl C))) * I) := by
  rw [p0_of_isCorner W x (isCorner_of_mem hi), vvec, zOf_eq_of_mem hG hA x hi]
  rfl

theorem p0_site (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (x : Param G A → ℝ) {C : Pk G A} {t : V} (ht : IsSiteOf G C.1 t) :
    p0 W x t = Complex.exp (↑(x (.inr (.inl C))) * I) := by
  rw [p0_of_isPacketSite W x (isPacketSite_of_isSiteOf ht), zOf_eq_of_isSiteOf hG hA x ht]
  rfl

theorem p0_outside (W : HexWalk G A) (x : Param G A → ℝ) {s : V} (hs : IsOutside G A s) :
    p0 W x s = Complex.exp (↑(x (.inl (comp G A s))) * I) * W.u s := by
  rw [p0_of_isOutside W x hs]
  rfl

/-- For a pair not of the kinds (N1)–(N6), not adjacent and distinct, some parameter value puts
the two vertices at distance greater than `1`. -/
theorem exists_far (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A) {u v : V}
    (hne : u ≠ v) (hadj : ¬ G.Adj u v) (hk : ¬ NearKind G A u v) :
    ∃ x, 1 < ‖p0 W x u - p0 W x v‖ := by
  classical
  -- the symmetric cases
  have hsymm : ∀ {u v : V}, (∃ x, 1 < ‖p0 W x v - p0 W x u‖) → ∃ x, 1 < ‖p0 W x u - p0 W x v‖ :=
    fun ⟨x, hx⟩ => ⟨x, by rwa [norm_sub_rev]⟩
  -- witnesses for the basic configurations
  have wAC : ∀ {a i : V} {C : Pk G A}, a ∈ Acirc G A → i ∈ C.1 →
      ∃ x, 1 < ‖p0 W x a - p0 W x i‖ := by
    intro a i C ha hi
    refine ⟨0, one_lt_norm_of_eq (r := -2) ?_ (by norm_num)⟩
    rw [p0_of_mem_Acirc W _ ha, p0_corner hG hA W _ hi]
    norm_num
  have wCC : ∀ {i j : V} {C C' : Pk G A}, i ∈ C.1 → j ∈ C'.1 → i ≠ j →
      ∃ x, 1 < ‖p0 W x i - p0 W x j‖ := by
    intro i j C C' hi hj hij
    refine ⟨Function.update 0 (.inr (.inr j)) Real.pi, one_lt_norm_of_eq (r := 2) ?_
      (by norm_num)⟩
    rw [p0_corner hG hA W _ hi, p0_corner hG hA W _ hj]
    simp [hij, Complex.exp_pi_mul_I]
    norm_num
  have wCS : ∀ {i t : V} {C C' : Pk G A}, i ∈ C.1 → IsSiteOf G C'.1 t → C ≠ C' →
      ∃ x, 1 < ‖p0 W x i - p0 W x t‖ := by
    intro i t C C' hi ht hCC
    refine ⟨Function.update 0 (.inr (.inl C')) Real.pi, one_lt_norm_of_eq (r := 3) ?_
      (by norm_num)⟩
    rw [p0_corner hG hA W _ hi, p0_site hG hA W _ ht]
    simp [hCC, Complex.exp_pi_mul_I]
    norm_num
  have wCO : ∀ {i s : V} {C : Pk G A}, i ∈ C.1 → IsOutside G A s →
      ∃ x, 1 < ‖p0 W x i - p0 W x s‖ := by
    intro i s C hi hs
    refine ⟨Function.update 0 (.inl (comp G A s)) (Real.pi - arg (W.u s)),
      one_lt_norm_of_eq (r := 3) ?_ (by norm_num)⟩
    rw [p0_corner hG hA W _ hi, p0_outside W _ hs, Function.update_self,
      exp_pi_sub_arg_mul (W.norm_u s hs.1)]
    simp
    norm_num
  have wSS : ∀ {t t' : V} {C C' : Pk G A}, IsSiteOf G C.1 t → IsSiteOf G C'.1 t' → C ≠ C' →
      ∃ x, 1 < ‖p0 W x t - p0 W x t'‖ := by
    intro t t' C C' ht ht' hCC
    refine ⟨Function.update 0 (.inr (.inl C')) Real.pi, one_lt_norm_of_eq (r := 2) ?_
      (by norm_num)⟩
    rw [p0_site hG hA W _ ht, p0_site hG hA W _ ht']
    simp [hCC, Complex.exp_pi_mul_I]
    norm_num
  have wSO : ∀ {t s : V} {C : Pk G A}, IsSiteOf G C.1 t → IsOutside G A s →
      ∃ x, 1 < ‖p0 W x t - p0 W x s‖ := by
    intro t s C ht hs
    refine ⟨Function.update 0 (.inl (comp G A s)) (Real.pi - arg (W.u s)),
      one_lt_norm_of_eq (r := 2) ?_ (by norm_num)⟩
    rw [p0_site hG hA W _ ht, p0_outside W _ hs, Function.update_self,
      exp_pi_sub_arg_mul (W.norm_u s hs.1)]
    simp
    norm_num
  have wOO : ∀ {s s' : V}, IsOutside G A s → IsOutside G A s' → comp G A s ≠ comp G A s' →
      ∃ x, 1 < ‖p0 W x s - p0 W x s'‖ := by
    intro s s' hs hs' hc
    refine ⟨Function.update (Function.update 0 (.inl (comp G A s)) (-arg (W.u s)))
      (.inl (comp G A s')) (Real.pi - arg (W.u s')), one_lt_norm_of_eq (r := 2) ?_
        (by norm_num)⟩
    have hc' : (Sum.inl (comp G A s) : Param G A) ≠ Sum.inl (comp G A s') :=
      fun h => hc (Sum.inl_injective h)
    rw [p0_outside W _ hs, p0_outside W _ hs', Function.update_self,
      exp_pi_sub_arg_mul (W.norm_u s' hs'.1), Function.update_of_ne hc', Function.update_self,
      exp_neg_arg_mul (W.norm_u s hs.1)]
    norm_num
  rcases vertex_cases (G := G) (A := A) u with hu | ⟨C, hu⟩ | ⟨C, hu⟩ | hu <;>
    rcases vertex_cases (G := G) (A := A) v with hv | ⟨C', hv⟩ | ⟨C', hv⟩ | hv
  -- `u ∈ A°`
  · exact absurd (Or.inl ⟨hu, hv⟩) hk
  · exact wAC hu hv
  · by_cases h : u = third G A v
    · exact absurd (h ▸ adj_third hG hA hv) hadj
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hu, isPacketSite_of_isSiteOf hv, h⟩)))))))) hk
  · exact absurd (Or.inr (Or.inl ⟨hu, hv⟩)) hk
  -- `u` a corner
  · exact hsymm (wAC hv hu)
  · exact wCC hu hv hne
  · by_cases h : C = C'
    · subst h
      exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨C, hu, hv⟩)))))))
        hk
    · exact wCS hu hv h
  · exact wCO hu hv
  -- `u` a site of a packet
  · by_cases h : v = third G A u
    · exact absurd (h ▸ (adj_third hG hA hu).symm) hadj
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨isPacketSite_of_isSiteOf hu, hv, h⟩)))))))) hk
  · by_cases h : C' = C
    · subst h
      exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨C', hu, hv⟩)))))) hk
    · exact hsymm (wCS hv hu h)
  · by_cases h : C = C'
    · subst h
      exact absurd (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨C, hu, hv⟩))))) hk
    · exact wSS hu hv h
  · exact wSO hu hv
  -- `u` outside the packets
  · exact absurd (Or.inr (Or.inr (Or.inl ⟨hu, hv⟩))) hk
  · exact hsymm (wCO hv hu)
  · exact hsymm (wSO hv hu)
  · by_cases h : comp G A u = comp G A v
    · exact absurd (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu, hv, h⟩)))) hk
    · exact wOO hu hv h

/-- **Lemma 5.6.** For generic parameters every pair of distinct non-adjacent vertices whose
distance in `p₀` is `0` or `1` is of one of the kinds (N1)–(N6). -/
theorem near (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A) :
    Generic (fun x => ∀ u v, u ≠ v → ¬ G.Adj u v →
      (‖p0 W x u - p0 W x v‖ = 0 ∨ ‖p0 W x u - p0 W x v‖ = 1) → NearKind G A u v) := by
  classical
  have h := Generic.finset_forall (univ : Finset (V × V)) (R := fun p x => p.1 ≠ p.2 →
    ¬ G.Adj p.1 p.2 → (‖p0 W x p.1 - p0 W x p.2‖ = 0 ∨ ‖p0 W x p.1 - p0 W x p.2‖ = 1) →
      NearKind G A p.1 p.2) fun p _ => ?_
  · exact h.mono fun x hx u v => hx (u, v) (mem_univ _)
  by_cases hgood : p.1 ≠ p.2 ∧ ¬ G.Adj p.1 p.2 ∧ ¬ NearKind G A p.1 p.2
  · obtain ⟨x₀, hx₀⟩ := exists_far hG hA W hgood.1 hgood.2.1 hgood.2.2
    have hD : An (fun x => p0 W x p.1 - p0 W x p.2) := An.sub (an_p0 W p.1) (an_p0 W p.2)
    have hf : An (fun x => ‖p0 W x p.1 - p0 W x p.2‖ ^ 2 *
        (‖p0 W x p.1 - p0 W x p.2‖ ^ 2 - 1)) :=
      An.rmul (An.normSq hD) (An.sub (An.normSq hD) (An.const 1))
    refine (Generic.of_analytic hf ⟨x₀, ?_⟩).mono fun x hx _ _ hd => ?_
    · have h1 : 1 < ‖p0 W x₀ p.1 - p0 W x₀ p.2‖ ^ 2 := by nlinarith
      exact mul_ne_zero (show (0 : ℝ) < _ by linarith).ne' (show (0 : ℝ) < _ by linarith).ne'
    · exfalso
      rcases hd with hd | hd <;> rw [hd] at hx <;> norm_num at hx
  · refine Generic.of_forall fun x h1 h2 _ => ?_
    by_contra hk
    exact hgood ⟨h1, h2, hk⟩

/-! ### (C6) -/

/-- **(C6) of Theorem 5.8.** For generic parameters: every non-adjacent pair at distance `0` or
`1` in `p₀` is of one of the kinds (N1)–(N6); for every pair `t, t'` of kind (N4) some flex has
`q_t ≠ q_{t'}`; and for every pair of kind (N5) or (N6) some flex `q` has
`(p₀(x) - p₀(y)) · (q_x - q_y) ≠ 0`. -/
theorem chart_C6 (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (hTP : ∀ Q, ¬ IsTerminalPacket G A Q) (W : HexWalk G A) (hW : W.Nonparallel) :
    Generic (fun x =>
      (∀ u v, u ≠ v → ¬ G.Adj u v →
        (‖p0 W x u - p0 W x v‖ = 0 ∨ ‖p0 W x u - p0 W x v‖ = 1) → NearKind G A u v) ∧
      (∀ (C : Pk G A) (t t' : V), IsSiteOf G C.1 t → IsSiteOf G C.1 t' → t ≠ t' →
        ∃ q ∈ flexSpace G (p0 W x), q t ≠ q t') ∧
      (∀ (C : Pk G A) (t k : V), IsSiteOf G C.1 t → k ∈ C.1 → ¬ G.Adj k t →
        ∃ q ∈ flexSpace G (p0 W x), ⟪p0 W x k - p0 W x t, q k - q t⟫_ℝ ≠ 0) ∧
      (∀ (C : Pk G A) (t b : V), IsSiteOf G C.1 t → b ∈ Acirc G A → b ≠ third G A t →
        ∃ q ∈ flexSpace G (p0 W x), ⟪p0 W x t - p0 W x b, q t - q b⟫_ℝ ≠ 0)) := by
  classical
  refine (near hG hA W).and ((?_ : Generic _).and ((?_ : Generic _).and (?_ : Generic _)))
  · refine (Generic.finset_forall (univ : Finset (Pk G A × V × V)) (R := fun p x =>
      IsSiteOf G p.1.1 p.2.1 → IsSiteOf G p.1.1 p.2.2 → p.2.1 ≠ p.2.2 →
        ∃ q ∈ flexSpace G (p0 W x), q p.2.1 ≠ q p.2.2) fun p _ => ?_).mono
          fun x hx C t t' => hx (C, t, t') (mem_univ _)
    by_cases h : IsSiteOf G p.1.1 p.2.1 ∧ IsSiteOf G p.1.1 p.2.2 ∧ p.2.1 ≠ p.2.2
    · exact (forms_a_generic hG hA hTP W hW h.1 h.2.1 h.2.2).mono fun x ⟨q, hq, hne⟩ _ _ _ =>
        ⟨q, hq, fun e => hne (by rw [e, sub_self, inner_zero_right])⟩
    · exact Generic.of_forall fun x h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  · refine (Generic.finset_forall (univ : Finset (Pk G A × V × V)) (R := fun p x =>
      IsSiteOf G p.1.1 p.2.1 → p.2.2 ∈ p.1.1 → ¬ G.Adj p.2.2 p.2.1 →
        ∃ q ∈ flexSpace G (p0 W x), ⟪p0 W x p.2.2 - p0 W x p.2.1, q p.2.2 - q p.2.1⟫_ℝ ≠ 0)
          fun p _ => ?_).mono fun x hx C t k => hx (C, t, k) (mem_univ _)
    by_cases h : IsSiteOf G p.1.1 p.2.1 ∧ p.2.2 ∈ p.1.1 ∧ ¬ G.Adj p.2.2 p.2.1
    · exact (forms_b_generic hG hA hTP W hW h.1 h.2.1 h.2.2).mono fun x hx _ _ _ => hx
    · exact Generic.of_forall fun x h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
  · refine (Generic.finset_forall (univ : Finset (Pk G A × V × V)) (R := fun p x =>
      IsSiteOf G p.1.1 p.2.1 → p.2.2 ∈ Acirc G A → p.2.2 ≠ third G A p.2.1 →
        ∃ q ∈ flexSpace G (p0 W x), ⟪p0 W x p.2.1 - p0 W x p.2.2, q p.2.1 - q p.2.2⟫_ℝ ≠ 0)
          fun p _ => ?_).mono fun x hx C t b => hx (C, t, b) (mem_univ _)
    by_cases h : IsSiteOf G p.1.1 p.2.1 ∧ p.2.2 ∈ Acirc G A ∧ p.2.2 ≠ third G A p.2.1
    · exact (forms_c_generic hG hA hTP W hW h.1 h.2.1 h.2.2).mono fun x hx _ _ _ => hx
    · exact Generic.of_forall fun x h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h

/-! ### Simultaneous choices -/

/-- **Simultaneous choices** (the sentence after Theorem 5.8). Fix finitely many non-vanishing
conclusions, each of the form "some flex `q` has `ℓ_i(q) ≠ 0`" for a linear form `ℓ_i` depending
on the parameters (the conclusions of (C2)–(C4) become of this form through the extension of (C1),
those of (C6) are of this form). Then for generic parameters each `ker ℓ_i` meets the flex space in
a proper subspace, and the flexes outside these finitely many proper subspaces, which exist,
satisfy all the conclusions simultaneously. -/
theorem chart_simultaneous_flex (W : HexWalk G A) {κ : Type*} [Fintype κ]
    (ℓ : κ → (Param G A → ℝ) → (V → ℂ) →ₗ[ℝ] ℝ)
    (h : ∀ i, Generic (fun x => ∃ q ∈ flexSpace G (p0 W x), ℓ i x q ≠ 0)) :
    Generic (fun x => (∀ i, flexSpace G (p0 W x) ⊓ LinearMap.ker (ℓ i x) < flexSpace G (p0 W x)) ∧
      ∃ q ∈ flexSpace G (p0 W x), ∀ i, ℓ i x q ≠ 0) := by
  refine (chart_simultaneous (fun x => flexSpace G (p0 W x)) (fun i x => LinearMap.ker (ℓ i x))
    fun i => (h i).mono fun x ⟨q, hq, hne⟩ hle => hne (LinearMap.mem_ker.1 (hle hq))).mono fun x hx => ⟨hx.1, ?_⟩
  obtain ⟨q, hq, hall⟩ := hx.2
  exact ⟨q, hq, fun i e => hall i (LinearMap.mem_ker.2 e)⟩

/-! ### Without packets -/

section NoPacket

variable (hnp : ∀ Q, ¬ IsPacket G A Q)
include hnp

theorem not_isCorner_of_noPacket (v : V) : ¬ IsCorner G A v := fun ⟨C, hC, _⟩ => hnp C hC.1

theorem not_isPacketSite_of_noPacket (v : V) : ¬ IsPacketSite G A v :=
  fun ⟨C, hC, _⟩ => hnp C hC.1

/-- Without packets, `A° = A` (the remark before Theorem 5.8). -/
theorem Acirc_eq_of_noPacket : Acirc G A = A := by
  ext a
  rw [mem_Acirc]
  exact ⟨fun h => h.1, fun h => ⟨h, not_isCorner_of_noPacket hnp a⟩⟩

/-- Without packets, `T° = T`. -/
theorem Tcirc_eq_of_noPacket : Tcirc G A = Tset G A := by
  ext t
  rw [mem_Tcirc]
  constructor
  · intro h
    simpa [Tset] using h.1
  · intro h
    exact ⟨by simpa [Tset] using h, not_isPacketSite_of_noPacket hnp t⟩

/-- Without packets, `p₀` is the collapsed configuration. -/
theorem p0_eq_collapsed_of_noPacket (W : HexWalk G A) (x : Param G A → ℝ) :
    p0 W x = W.p0 (phase x) := by
  funext v
  by_cases hv : v ∈ A
  · rw [collapsed_p0_of_mem W hv,
      p0_of_mem_Acirc W x (by rw [Acirc_eq_of_noPacket hnp]; exact hv)]
  · rw [collapsed_p0_of_not_mem W hv,
      p0_of_isOutside W x ⟨hv, not_isPacketSite_of_noPacket hnp v⟩]

/-- Without packets, `K° = K` (`K(T)` of Section 3), so (C1)–(C4) and the last sentence of (C5)
are the statements of Theorem 3.18 for `T' = T`. -/
theorem Kcirc_eq_of_noPacket (W : HexWalk G A) (x : Param G A → ℝ) :
    Kcirc W x = Kspace G A (W.dir (phase x)) (Tset G A) := by
  ext U
  rw [mem_Kcirc, KT, Acirc_eq_of_noPacket hnp, Tcirc_eq_of_noPacket hnp]
  exact ⟨fun h => h.1, fun h => ⟨h, fun C => absurd C.2.1 (hnp C.1)⟩⟩

end NoPacket

end TwoLevel

end FaithfulUnitDistance
