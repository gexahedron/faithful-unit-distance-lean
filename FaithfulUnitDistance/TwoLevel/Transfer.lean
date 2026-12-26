module

public import FaithfulUnitDistance.TwoLevel.HSpace
public import FaithfulUnitDistance.Collapsed.Regular
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

/-!
# Transfer from `K(T°)` to `K°` (Proposition 5.5 of the paper), relative to Lemma 5.3

`Onto W x` is the conclusion of Lemma 5.3 at the parameters `x`: the map
`K(T°) → ⊕_C ℝ^{E_C}, U ↦ (X^C(U))_C` is onto. Lemma 5.3 itself (`Onto` for generic parameters) is
proved in `FaithfulUnitDistance.TwoLevel.Onto`; this file proves Proposition 5.5 from it.

* `isRegular_p0`: **Proposition 5.5 (a)**, regularity of `p₀`, at every parameter at which the
  collapsed configuration is regular (Theorem 3.7), `Onto` holds and the shapes are admissible.
* `rowsK W x`: the rows of `K°` — the rows belonging to `T°` (one row `u_t · (U_a - U_{b_t})` for
  every `t ∈ T°` and every `a ∈ N_t` other than a fixed anchor `b_t = tlBase t`) and the
  normalised triangle rows (21). `linearIndependent_rowsK`: they are independent at every such
  parameter (**Proposition 5.5 (a)**, first assertion); `mem_Kcirc_iff_rowsK`: `K°` is their common
  kernel.
* `exists_shape`: the core of **Proposition 5.5 (b)**; `transfer_b_of`, `transfer_b'_of`:
  Proposition 5.5 (b) relative to `Onto` (with and without further parameters `ϑ ∈ ℝ^ι`).

## Deviations from the paper

* Regularity of `p₀` is proved by solving the rigidity system directly (given the right-hand
  sides on all edges, a solution of the collapsed system is corrected at the packets with the help
  of `Onto` and the outside extension of Lemma 5.2), instead of the dimension count of Lemma 5.2.
* The further parameter `ϑ` of Proposition 5.5 (b) ranges over `ℝ^ι` (instead of a connected
  real-analytic manifold); "does not depend on the shapes" is the hypothesis that replacing all
  shapes does not change the load.
-/

set_option linter.unusedSectionVars false

namespace FaithfulUnitDistance

namespace TwoLevel

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- **The conclusion of Lemma 5.3** at the parameters `x`: every family of values on the packet
sites is attained by `X(U) = (z_C · U_{r_e})`, `U ∈ K(T°)`. -/
def Onto (W : HexWalk G A) (x : Param G A → ℝ) : Prop :=
  ∀ f : V → ℝ, ∃ U ∈ KT W x, ∀ t, IsPacketSite G A t → Xc x U t = f t

/-! ### The two corners of a packet site -/

section Corners

/-- The second corner adjacent to a packet site. -/
noncomputable def corner2 (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (t : V) : V := by
  classical
  exact if h : ∃ j, IsCorner G A j ∧ G.Adj j t ∧ j ≠ corner1 G A t then h.choose else t

theorem corner2_spec (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {t : V}
    (ht : IsPacketSite G A t) :
    IsCorner G A (corner2 G A t) ∧ G.Adj (corner2 G A t) t ∧ corner2 G A t ≠ corner1 G A t := by
  classical
  obtain ⟨C, hC⟩ := ht.exists_pk
  obtain ⟨h1, h1t⟩ := corner1_spec ht
  have h1C := mem_of_adj_isSiteOf hG hA hC h1 h1t
  obtain ⟨j, hj, hji, hjt⟩ := hC.exists_other h1C h1t
  have h : ∃ j, IsCorner G A j ∧ G.Adj j t ∧ j ≠ corner1 G A t :=
    ⟨j, isCorner_of_mem hj, hjt, hji⟩
  unfold corner2
  rw [dif_pos h]
  exact h.choose_spec

theorem corner_cases (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {t i : V}
    (ht : IsPacketSite G A t) (hi : IsCorner G A i) (hit : G.Adj i t) :
    i = corner1 G A t ∨ i = corner2 G A t := by
  obtain ⟨C, hC⟩ := ht.exists_pk
  obtain ⟨h1, h1t⟩ := corner1_spec ht
  obtain ⟨h2, h2t, h21⟩ := corner2_spec hG hA ht
  have h1C := mem_of_adj_isSiteOf hG hA hC h1 h1t
  have h2C := mem_of_adj_isSiteOf hG hA hC h2 h2t
  have hiC := mem_of_adj_isSiteOf hG hA hC hi hit
  have hts : t = site G (corner1 G A t) (corner2 G A t) := eq_site hG h21.symm h1t h2t
  have hf := filter_adj_site hG C h1C h2C h21.symm
  rw [← hts] at hf
  have hmem : i ∈ C.1.filter (fun k => G.Adj k t) := mem_filter.mpr ⟨hiC, hit⟩
  rw [hf] at hmem
  simpa using hmem

theorem kappa_corner_ne (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    {x : Param G A → ℝ} (hx : Admissible x) {t : V} (ht : IsPacketSite G A t) :
    kappa x (corner1 G A t) ≠ kappa x (corner2 G A t) := by
  obtain ⟨C, hC⟩ := ht.exists_pk
  obtain ⟨h1, h1t⟩ := corner1_spec ht
  obtain ⟨h2, h2t, h21⟩ := corner2_spec hG hA ht
  exact hx.2 C _ (mem_of_adj_isSiteOf hG hA hC h1 h1t) _ (mem_of_adj_isSiteOf hG hA hC h2 h2t)
    h21.symm

end Corners

/-! ### The rigidity map -/

section Rigidity

theorem rigidity_solve {p : V → ℂ} (h : IsRegular G p) (b : G.edgeSet → ℝ) :
    ∃ q : V → ℂ, ∀ u v (huv : G.Adj u v), ⟪p u - p v, q u - q v⟫_ℝ = b ⟨s(u, v), huv⟩ := by
  obtain ⟨q, hq⟩ := h b
  refine ⟨q, fun u v huv => ?_⟩
  have := congrFun hq ⟨s(u, v), huv⟩
  simpa [rigidityMap, edgeRow] using this

theorem isRegular_of_solve {p : V → ℂ}
    (h : ∀ b : G.edgeSet → ℝ, ∃ q : V → ℂ, ∀ u v (huv : G.Adj u v),
      ⟪p u - p v, q u - q v⟫_ℝ = b ⟨s(u, v), huv⟩) : IsRegular G p := by
  intro b
  obtain ⟨q, hq⟩ := h b
  refine ⟨q, funext fun e => ?_⟩
  obtain ⟨e, he⟩ := e
  induction e using Sym2.ind with
  | _ u v => simpa [rigidityMap, edgeRow] using hq u v he

end Rigidity

/-! ### Roots of the components -/

open scoped Classical in
/-- A site outside the packets in every component that has one. -/
noncomputable def outRoot (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (P : (forestGraph G A).ConnectedComponent) : V :=
  if h : ∃ s, IsOutside G A s ∧ comp G A s = P then h.choose else Quot.out P

theorem outRoot_spec (P : (forestGraph G A).ConnectedComponent)
    (h : ∃ s, IsOutside G A s ∧ comp G A s = P) :
    IsOutside G A (outRoot G A P) ∧ comp G A (outRoot G A P) = P := by
  classical
  unfold outRoot
  rw [dif_pos h]
  exact h.choose_spec

/-! ### Proposition 5.5 (a): regularity -/

section Regular

/-- **Proposition 5.5 (a)**, regularity. If the collapsed configuration is regular, `Onto` holds
and the shapes are admissible, then the two-level configuration is regular. -/
theorem isRegular_p0 (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (x : Param G A → ℝ) (hreg : IsRegular G (W.p0 (phase x))) (hon : Onto W x)
    (hadm : Admissible x) : IsRegular G (p0 W x) := by
  classical
  apply isRegular_of_solve
  intro b
  let bb : V → V → ℝ := fun u v => if h : G.Adj u v then b ⟨s(u, v), h⟩ else 0
  have hbb : ∀ u v (h : G.Adj u v), b ⟨s(u, v), h⟩ = bb u v := fun u v h => by simp [bb, h]
  have hbbs : ∀ u v, bb u v = bb v u := by
    intro u v
    by_cases h : G.Adj u v
    · simp only [bb, dif_pos h, dif_pos h.symm]
      congr 1
      exact Subtype.ext Sym2.eq_swap
    · simp only [bb, dif_neg h, dif_neg (fun h' : G.Adj v u => h h'.symm)]
  obtain ⟨q', hq'⟩ := rigidity_solve hreg b
  let sn : V → ℝ := fun i => Real.sin (shape x i)
  let Ξ : V → ℝ := fun t =>
    (bb (corner2 G A t) t / sn (corner2 G A t) - bb (corner1 G A t) t / sn (corner1 G A t)) /
      (kappa x (corner1 G A t) - kappa x (corner2 G A t))
  obtain ⟨U₁, hU₁, hXU₁⟩ := hon (fun t => Ξ t - bb t (third G A t) -
    ⟪zOf x t, q' (third G A t)⟫_ℝ)
  obtain ⟨q₁, hq₁e, hq₁U, -⟩ := exists_outside_flex hG hA W x hU₁ (outRoot G A)
    (fun P hP => outRoot_spec P hP) 0
  let Y : V → ℝ := fun t =>
    -(bb (corner1 G A t) t / sn (corner1 G A t)) - kappa x (corner1 G A t) * Ξ t
  have hY : ∀ t i, IsPacketSite G A t → IsCorner G A i → G.Adj i t →
      Y t = -(bb i t / sn i) - kappa x i * Ξ t := by
    intro t i ht hi hit
    rcases corner_cases hG hA ht hi hit with rfl | rfl
    · rfl
    · have hk := sub_ne_zero.mpr (kappa_corner_ne hG hA hadm ht)
      have hΞ : (kappa x (corner1 G A t) - kappa x (corner2 G A t)) * Ξ t =
          bb (corner2 G A t) t / sn (corner2 G A t) - bb (corner1 G A t) t /
            sn (corner1 G A t) := by
        simp only [Ξ]
        field_simp
      simp only [Y]
      linear_combination -hΞ
  let q : V → ℂ := fun v => if IsCorner G A v then 0 else if IsPacketSite G A v then
    ↑(Ξ v) * zOf x v + ↑(Y v) * (I * zOf x v) else q' v + q₁ v
  have hqc : ∀ i, IsCorner G A i → q i = 0 := fun i hi => by simp [q, hi]
  have hqs : ∀ t, IsPacketSite G A t → q t = ↑(Ξ t) * zOf x t + ↑(Y t) * (I * zOf x t) :=
    fun t ht => by
      have : ¬ IsCorner G A t := fun hc => ht.notMem_anchor hc.mem
      simp [q, this, ht]
  have hqo : ∀ v, IsOutVertex G A v → q v = q' v + q₁ v := fun v hv => by
    simp [q, hv.not_isCorner, hv.not_isPacketSite]
  have hout : ∀ u v, G.Adj u v → IsOutVertex G A u → IsOutVertex G A v →
      ⟪p0 W x u - p0 W x v, q u - q v⟫_ℝ = bb u v := by
    intro u v huv hu hv
    rw [hqo u hu, hqo v hv, show q' u + q₁ u - (q' v + q₁ v) = (q' u - q' v) + (q₁ u - q₁ v) by
      ring, inner_add_right, hq₁e u v huv hu hv, add_zero]
    have h1 := hq' u v huv
    rwa [collapsed_p0_eq W W x (fun _ _ => rfl) hu, collapsed_p0_eq W W x (fun _ _ => rfl) hv,
      hbb] at h1
  -- the edge from a packet site to its third anchor
  have hthird : ∀ t, IsPacketSite G A t →
      ⟪p0 W x t - p0 W x (third G A t), q t - q (third G A t)⟫_ℝ = bb t (third G A t) := by
    intro t ht
    have hr := third_mem_Acirc' hG hA ht
    rw [p0_of_isPacketSite W x ht, p0_of_mem_Acirc W x hr, sub_zero, hqs t ht,
      hqo _ (Or.inl hr), hq₁U _ hr, inner_sub_right, (inner_combo (norm_zOf x t) _ _).1,
      inner_add_right]
    have h2 := hXU₁ t ht
    simp only [Xc] at h2
    rw [h2]
    ring
  -- the edge from a corner to a site
  have hcorner : ∀ i t, IsCorner G A i → G.Adj i t →
      ⟪p0 W x i - p0 W x t, q i - q t⟫_ℝ = bb i t := by
    intro i t hi hit
    have ht := (zOf_corner_eq x hG hA hi hit).2
    rw [edge_corner W x hG hA hi hit, hqc i hi, hqs t ht, (inner_combo (norm_zOf x t) _ _).1,
      (inner_combo (norm_zOf x t) _ _).2, hY t i ht hi hit, inner_zero_right]
    have hs := hadm.1 i hi
    have hk := kappa_mul_sin hs
    have hsb : sn i * (bb i t / sn i) = bb i t := mul_div_cancel₀ _ hs
    simp only [sn] at hsb
    linear_combination (Ξ t) * hk + hsb
  have hswap : ∀ u v, ⟪p0 W x u - p0 W x v, q u - q v⟫_ℝ =
      ⟪p0 W x v - p0 W x u, q v - q u⟫_ℝ := fun u v => by
    rw [← neg_sub (p0 W x v), ← neg_sub (q v), inner_neg_neg]
  refine ⟨q, fun u v huv => ?_⟩
  rw [hbb]
  rcases adj_cases hG hA huv with ⟨-, hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, hv⟩ | ⟨hu, rfl⟩ |
      ⟨rfl, hv⟩ | ⟨C, hu, hv⟩ | ⟨C, hu, hv⟩
  · exact hout u v huv (Or.inr hu) (Or.inr hv)
  · exact hout u v huv (Or.inr hu) (Or.inl hv)
  · exact hout u v huv (Or.inl hu) (Or.inr hv)
  · exact hthird u hu
  · rw [hswap, hthird v hv, hbbs]
  · exact hcorner u v (isCorner_of_mem hu) huv
  · rw [hswap, hcorner v u (isCorner_of_mem hv) huv.symm, hbbs]

end Regular

/-! ### Changing the shapes -/

section Shapes

/-- The parameters `x` with the shapes replaced by `θ`. -/
def withShape (x : Param G A → ℝ) (θ : V → ℝ) : Param G A → ℝ :=
  Sum.elim (fun P => x (.inl P)) (Sum.elim (fun C => x (.inr (.inl C))) θ)

theorem phase_withShape (x : Param G A → ℝ) (θ : V → ℝ) : phase (withShape x θ) = phase x := rfl

theorem shape_withShape (x : Param G A → ℝ) (θ : V → ℝ) (i : V) :
    shape (withShape x θ) i = θ i := rfl

theorem KT_withShape (W : HexWalk G A) (x : Param G A → ℝ) (θ : V → ℝ) :
    KT W (withShape x θ) = KT W x := rfl

theorem zOf_withShape (x : Param G A → ℝ) (θ : V → ℝ) (v : V) :
    zOf (withShape x θ) v = zOf x v := by
  unfold zOf
  cases pkOf G A v <;> rfl

theorem Xc_withShape (x : Param G A → ℝ) (θ : V → ℝ) : Xc (withShape x θ) = Xc x := by
  funext U t
  simp only [Xc, zOf_withShape]

theorem onto_withShape (W : HexWalk G A) (x : Param G A → ℝ) (θ : V → ℝ) :
    Onto W (withShape x θ) ↔ Onto W x := by
  simp only [Onto, KT_withShape, Xc_withShape]

/-- The shape with `κ_i = k`, `sin θ_i > 0`. -/
noncomputable def shapeOf (k : ℝ) : ℝ := Real.pi / 2 - Real.arctan k

theorem sin_shapeOf (k : ℝ) : 0 < Real.sin (shapeOf k) := by
  rw [shapeOf, Real.sin_pi_div_two_sub]
  exact Real.cos_arctan_pos k

theorem cot_shapeOf (k : ℝ) : Real.cot (shapeOf k) = k := by
  rw [Real.cot_eq_cos_div_sin, shapeOf, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
    ← Real.tan_eq_sin_div_cos, Real.tan_arctan]

/-- Default distinct values of `κ` on every packet. -/
noncomputable def defaultKappa (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (v : V) :
    ℝ :=
  match pkOf G A v with
  | some C => ((corIdx C v : ℕ) : ℝ)
  | none => 0

theorem defaultKappa_inj (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (C : Pk G A)
    {i j : V} (hi : i ∈ C.1) (hj : j ∈ C.1) (hij : i ≠ j) :
    defaultKappa G A i ≠ defaultKappa G A j := by
  simp only [defaultKappa, pkOf_eq_of_mem hG hA hi, pkOf_eq_of_mem hG hA hj]
  intro h
  have h' : (corIdx C i : ℕ) = corIdx C j := by exact_mod_cast h
  apply hij
  rw [← cor_corIdx C hi, ← cor_corIdx C hj, Fin.ext h']

theorem admissible_withShape (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (x : Param G A → ℝ) (κ : V → ℝ)
    (hκ : ∀ C : Pk G A, ∀ i ∈ C.1, ∀ j ∈ C.1, i ≠ j → κ i ≠ κ j) :
    Admissible (withShape x (fun v => shapeOf (κ v))) ∧
      ∀ v, kappa (withShape x (fun v => shapeOf (κ v))) v = κ v := by
  have hk : ∀ v, kappa (withShape x (fun v => shapeOf (κ v))) v = κ v := fun v => by
    simp only [kappa, shape_withShape, cot_shapeOf]
  refine ⟨⟨fun i _ => (sin_shapeOf _).ne', fun C i hi j hj hij => ?_⟩, hk⟩
  rw [hk, hk]
  exact hκ C i hi j hj hij

end Shapes

/-! ### The rows of `K°` -/

section Rows

/-- A fixed anchor `b_t ∈ N_t`. -/
noncomputable def tlBase (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (t : V) : V := by
  classical
  exact if h : (N G A t).Nonempty then h.choose else t

theorem tlBase_mem (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {t : V}
    (ht : t ∈ Tcirc G A) : tlBase G A t ∈ N G A t := by
  classical
  have h := hA.1.N_nonempty hG (Tcirc.notMem_anchor ht)
  unfold tlBase
  rw [dif_pos h]
  exact h.choose_spec

/-- The incidences `(t, a)`, `t ∈ T°`, `a ∈ N_t ∖ {b_t}`: the rows belonging to `T°`. -/
def IsTRow (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (p : V × V) : Prop :=
  p.1 ∈ Tcirc G A ∧ p.2 ∈ (N G A p.1).erase (tlBase G A p.1)

/-- The index set of the rows belonging to `T°`. -/
abbrev TRow (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) := {p : V × V // IsTRow G A p}

noncomputable instance : Fintype (TRow G A) := Fintype.ofFinite _

/-- The index set of the rows of `K°`. -/
abbrev RowIdx (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) :=
  TRow G A ⊕ (Pk G A × Fin 3)

/-- **The rows of `K°`**: the rows belonging to `T°` and the normalised triangle rows. -/
noncomputable def rowsK (W : HexWalk G A) (x : Param G A → ℝ) : RowIdx G A → V → ℂ
  | .inl i => termRow (W.dir (phase x) i.1.1) i.1.2 (tlBase G A i.1.1)
  | .inr i => triRow x i.1 i.2

theorem pairing_termRow {S : Finset V} {a b : V} (ha : a ∈ S) (hb : b ∈ S) (u : ℂ)
    (U : V → ℂ) : pairing S (termRow u a b) U = ⟪u, U a⟫_ℝ - ⟪u, U b⟫_ℝ := by
  rw [termRow, pairing_sub_left, pairing_single_mem ha, pairing_single_mem hb]

theorem IsTRow.mem_Acirc (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {p : V × V}
    (h : IsTRow G A p) : p.2 ∈ Acirc G A ∧ tlBase G A p.1 ∈ Acirc G A :=
  ⟨mem_Acirc_of_mem_N hG (Tcirc.not_isPacketSite h.1) (mem_of_mem_erase h.2),
    mem_Acirc_of_mem_N hG (Tcirc.not_isPacketSite h.1) (tlBase_mem hG hA h.1)⟩

theorem pairing_rowsK_inl (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (x : Param G A → ℝ) (i : TRow G A) (U : V → ℂ) :
    pairing (Acirc G A) (rowsK W x (.inl i)) U =
      ⟪W.dir (phase x) i.1.1, U i.1.2 - U (tlBase G A i.1.1)⟫_ℝ := by
  rw [rowsK, pairing_termRow (i.2.mem_Acirc hG hA).1 (i.2.mem_Acirc hG hA).2, inner_sub_right]

theorem rowsK_supp (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (x : Param G A → ℝ) (k : RowIdx G A) (v : V) (hv : v ∉ Acirc G A) : rowsK W x k v = 0 := by
  have hs : ∀ a w, a ∈ Acirc G A → single a w v = 0 := fun a w ha => by
    rw [single, Pi.single_apply, if_neg]
    rintro rfl
    exact hv ha
  rcases k with i | ⟨C, k⟩
  · simp only [rowsK, termRow, Pi.sub_apply]
    rw [hs _ _ (i.2.mem_Acirc hG hA).1, hs _ _ (i.2.mem_Acirc hG hA).2, sub_zero]
  · simp only [rowsK, triRow, Pi.add_apply, Pi.smul_apply]
    rw [hs _ _ (rr_mem_Acirc hG hA C (triJ_ne_zero k).symm),
      hs _ _ (rr_mem_Acirc hG hA C (triJ_ne_triL k)), hs _ _ (rr_mem_Acirc hG hA C
        (triL_ne_zero k))]
    simp

/-- `K°` is the common kernel of its rows (for shapes with `sin θ_i ≠ 0`). -/
theorem mem_Kcirc_iff_rowsK (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    {x : Param G A → ℝ} (hx : SinNe x) {U : V → ℂ} (hU : ∀ v, v ∉ Acirc G A → U v = 0) :
    U ∈ Kcirc W x ↔ ∀ k, pairing (Acirc G A) (rowsK W x k) U = 0 := by
  rw [mem_Kcirc_iff_rows hG hA W hx]
  constructor
  · rintro ⟨hKT, htri⟩ k
    rcases k with i | ⟨C, k⟩
    · rw [pairing_rowsK_inl hG hA]
      have hnp := Tcirc.not_isPacketSite i.2.1
      refine hKT.2 _ i.2.1 _ ?_ _ ?_
      · rw [N_Acirc hG hnp]
        exact mem_of_mem_erase i.2.2
      · rw [N_Acirc hG hnp]
        exact tlBase_mem hG hA i.2.1
    · exact htri C k
  · intro h
    refine ⟨⟨hU, fun t ht a ha b hb => ?_⟩, fun C k => h (.inr (C, k))⟩
    have hnp := Tcirc.not_isPacketSite ht
    rw [N_Acirc hG hnp] at ha hb
    have hrow : ∀ c ∈ N G A t, ⟪W.dir (phase x) t, U c - U (tlBase G A t)⟫_ℝ = 0 := by
      intro c hc
      by_cases hcb : c = tlBase G A t
      · rw [hcb, sub_self, inner_zero_right]
      · have := h (.inl ⟨(t, c), ht, mem_erase.mpr ⟨hcb, hc⟩⟩)
        rwa [pairing_rowsK_inl hG hA] at this
    have h1 := hrow a ha
    have h2 := hrow b hb
    rw [inner_sub_right] at h1 h2 ⊢
    linarith

/-- The rows belonging to `T°`, in dependence form (equation (8)), are independent as loads. -/
theorem trows_indep (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (u : V → ℂ)
    (hind : RowsIndep G A u (Tcirc G A)) (g : TRow G A → ℝ)
    (hg : ∑ i, g i • termRow (u i.1.1) i.1.2 (tlBase G A i.1.1) = 0) : ∀ i, g i = 0 := by
  classical
  let G' : V → V → ℝ := fun t a => if h : IsTRow G A (t, a) then g ⟨(t, a), h⟩ else 0
  have hG'0 : ∀ t a, ¬ IsTRow G A (t, a) → G' t a = 0 := fun t a h => by simp [G', h]
  have hsum : ∀ F : V → V → V → ℂ, ∑ i : TRow G A, g i • F i.1.1 i.1.2 =
      ∑ t, ∑ a, G' t a • F t a := by
    intro F
    rw [← Fintype.sum_prod_type']
    rw [← Finset.sum_filter_of_ne (p := IsTRow G A) (fun p _ hp => by
      by_contra h
      rw [hG'0 p.1 p.2 h, zero_smul] at hp
      exact hp rfl)]
    rw [Finset.sum_subtype (p := IsTRow G A) (univ.filter (IsTRow G A)) (fun p => by simp)
      (fun p => G' p.1 p.2 • F p.1 p.2)]
    refine Fintype.sum_congr _ _ fun i => ?_
    simp only [G', dif_pos i.2]
  have hg' := hsum (fun t a => termRow (u t) a (tlBase G A t))
  rw [hg] at hg'
  let S : V → ℝ := fun t => ∑ a, G' t a
  let c : V → V → ℝ := fun t a => G' t a - if a = tlBase G A t then S t else 0
  have hc0 : ∀ t a, a ∉ N G A t → c t a = 0 := by
    intro t a ha
    by_cases ht : t ∈ Tcirc G A
    · have hne : a ≠ tlBase G A t := fun h => ha (h ▸ tlBase_mem hG hA ht)
      simp only [c, if_neg hne]
      rw [hG'0 t a (fun h => ha (mem_of_mem_erase h.2)), sub_zero]
    · have hS : S t = 0 := Finset.sum_eq_zero fun a _ => hG'0 t a (fun h => ht h.1)
      simp only [c, hS, ite_self, sub_zero]
      exact hG'0 t a (fun h => ht h.1)
  have hdep : IsDep G A u (Tcirc G A) c := by
    refine ⟨fun t ht => ?_, fun a _ => ?_⟩
    · simp only [c]
      rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' (N G A t) (tlBase G A t),
        if_pos (tlBase_mem hG hA ht)]
      simp only [S]
      rw [sub_eq_zero]
      exact Finset.sum_subset (subset_univ _) fun b _ hb =>
        hG'0 t b (fun h => hb (mem_of_mem_erase h.2))
    · have hcT : ∀ t, t ∉ Tcirc G A → c t a = 0 := by
        intro t hT
        have hS : S t = 0 := Finset.sum_eq_zero fun a _ => hG'0 t a (fun h => hT h.1)
        simp only [c, hS, ite_self, sub_zero]
        exact hG'0 t a (fun h => hT h.1)
      have key : ∀ t, (∑ a', G' t a' • termRow (u t) a' (tlBase G A t)) a = c t a • u t := by
        intro t
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, termRow, single, Pi.sub_apply, Pi.single_apply, smul_sub,
          Finset.sum_sub_distrib]
        rw [← Finset.sum_smul]
        simp only [smul_ite, smul_zero]
        rw [Finset.sum_ite_eq, if_pos (mem_univ _)]
        simp only [c, S]
        split_ifs <;> simp [sub_smul]
      have hev := congrFun hg' a
      rw [Finset.sum_apply, Pi.zero_apply] at hev
      simp only [key] at hev
      rw [Finset.sum_subset (subset_univ _) fun t _ ht => ?_]
      · exact hev.symm
      · by_cases hT : t ∈ Tcirc G A
        · have hna : a ∉ N G A t := fun h => ht (mem_filter.mpr ⟨hT, h⟩)
          rw [hc0 t a hna, zero_smul]
        · rw [hcT t hT, zero_smul]
  have hz := hind c hdep
  intro i
  have h1 := hz i.1.1 i.2.1 i.1.2 (mem_of_mem_erase i.2.2)
  have hne : i.1.2 ≠ tlBase G A i.1.1 := ne_of_mem_erase i.2.2
  simp only [c, if_neg hne, sub_zero, G', dif_pos i.2] at h1
  exact h1

theorem sC_inj (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {C C' : Pk G A}
    {a b c d : Fin 4} (hab : a ≠ b) (hcd : c ≠ d) (h : sC C a b = sC C' c d) :
    C = C' ∧ ((a = c ∧ b = d) ∨ (a = d ∧ b = c)) := by
  have hCC : C = C' := Pk.eq_of_isSiteOf hG hA (sC_isSiteOf C hab) (h ▸ sC_isSiteOf C' hcd)
  subst hCC
  refine ⟨rfl, ?_⟩
  have hs := C.site_adj (cor_mem C a) (cor_mem C b) (cor_ne C hab)
  have hs' := C.site_adj (cor_mem C c) (cor_mem C d) (cor_ne C hcd)
  unfold sC at h
  rw [← h] at hs'
  have hd := C.2.1.distinct _ (cor_mem C a) _ (cor_mem C b) _ (cor_mem C c) _ (cor_mem C d) _
    (cor_ne C hab) (cor_ne C hcd) hs.1 hs.2 hs'.1 hs'.2
  have m1 : cor C a ∈ ({cor C c, cor C d} : Finset V) := by rw [← hd]; simp
  have m2 : cor C b ∈ ({cor C c, cor C d} : Finset V) := by rw [← hd]; simp
  simp only [mem_insert, mem_singleton] at m1 m2
  have inj := cor_injective C
  rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2
  · exact absurd (inj (m1.trans m2.symm)) hab
  · exact Or.inl ⟨inj m1, inj m2⟩
  · exact Or.inr ⟨inj m1, inj m2⟩
  · exact absurd (inj (m1.trans m2.symm)) hab

theorem tri_pair_eq {k k₀ : Fin 3}
    (h : (triJ k = triJ k₀ ∧ triL k = triL k₀) ∨ (triJ k = triL k₀ ∧ triL k = triJ k₀)) :
    k = k₀ := by
  fin_cases k <;> fin_cases k₀ <;> simp_all [triJ, triL]

/-- **Proposition 5.5 (a)**, first assertion: the rows of `K°` are independent at every parameter
at which the rows belonging to `T°` are independent, `Onto` holds and the shapes are
admissible. -/
theorem linearIndependent_rowsK (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (W : HexWalk G A) (x : Param G A → ℝ)
    (hind : RowsIndep G A (W.dir (phase x)) (Tcirc G A)) (hon : Onto W x)
    (hadm : Admissible x) : LinearIndependent ℝ (rowsK W x) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  -- pairing with `U ∈ K(T°)`
  have hpair : ∀ U ∈ KT W x, ∑ i : Pk G A × Fin 3,
      g (.inr i) * triN (thC x i.1) (Ymat i.1 (Xc x U)) i.2 = 0 := by
    intro U hU
    have h1 := congrArg (fun L => pairing (Acirc G A) L U) hg
    rw [pairing_sum_left, pairing_zero_left, Fintype.sum_sum_type] at h1
    have h2 : ∑ i : TRow G A, pairing (Acirc G A) (g (.inl i) • rowsK W x (.inl i)) U = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [pairing_smul_left, pairing_rowsK_inl hG hA]
      have hnp := Tcirc.not_isPacketSite i.2.1
      rw [hU.2 _ i.2.1 _ (by rw [N_Acirc hG hnp]; exact mem_of_mem_erase i.2.2) _
        (by rw [N_Acirc hG hnp]; exact tlBase_mem hG hA i.2.1), mul_zero]
    rw [h2, zero_add] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pairing_smul_left]
    simp only [rowsK]
    rw [pairing_triRow hG hA]
  have htri : ∀ i : Pk G A × Fin 3, g (.inr i) = 0 := by
    rintro ⟨C₀, k₀⟩
    let s₀ := sC C₀ (triJ k₀) (triL k₀)
    obtain ⟨U, hU, hXU⟩ := hon (fun t => if t = s₀ then 1 else 0)
    have hY : ∀ C a b, a ≠ b → Ymat C (Xc x U) a b = if sC C a b = s₀ then 1 else 0 :=
      fun C a b hab => hXU _ (isPacketSite_of_isSiteOf (sC_isSiteOf C hab))
    have hval : ∀ i : Pk G A × Fin 3, triN (thC x i.1) (Ymat i.1 (Xc x U)) i.2 =
        if i = (C₀, k₀) then Real.sin (thC x C₀ (triL k₀) - thC x C₀ (triJ k₀)) *
          Real.sin (thC x C₀ 0) else 0 := by
      rintro ⟨C, k⟩
      unfold triN
      rw [hY C 0 _ (triJ_ne_zero k).symm, hY C _ _ (triJ_ne_triL k),
        hY C _ 0 (triL_ne_zero k)]
      have e1 : sC C 0 (triJ k) ≠ s₀ := by
        intro h
        obtain ⟨-, h'⟩ := sC_inj hG hA (triJ_ne_zero k).symm (triJ_ne_triL k₀) h
        rcases h' with ⟨h', -⟩ | ⟨h', -⟩
        · exact triJ_ne_zero k₀ h'.symm
        · exact triL_ne_zero k₀ h'.symm
      have e3 : sC C (triL k) 0 ≠ s₀ := by
        intro h
        obtain ⟨-, h'⟩ := sC_inj hG hA (triL_ne_zero k) (triJ_ne_triL k₀) h
        rcases h' with ⟨-, h'⟩ | ⟨-, h'⟩
        · exact triL_ne_zero k₀ h'.symm
        · exact triJ_ne_zero k₀ h'.symm
      rw [if_neg e1, if_neg e3]
      by_cases hk : (C, k) = (C₀, k₀)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hk
        simp [s₀]
      · rw [if_neg hk]
        have e2 : sC C (triJ k) (triL k) ≠ s₀ := by
          intro h
          obtain ⟨hC, h'⟩ := sC_inj hG hA (triJ_ne_triL k) (triJ_ne_triL k₀) h
          exact hk (Prod.ext hC (tri_pair_eq h'))
        rw [if_neg e2]
        ring
    have := hpair U hU
    simp only [hval, mul_ite, mul_zero] at this
    rw [Finset.sum_ite_eq' univ (C₀, k₀), if_pos (mem_univ _)] at this
    have hs1 : Real.sin (thC x C₀ (triL k₀) - thC x C₀ (triJ k₀)) ≠ 0 :=
      sin_sub_ne_zero (sin_thC_ne hadm.1 C₀ _) (sin_thC_ne hadm.1 C₀ _)
        (hadm.2 C₀ _ (cor_mem C₀ _) _ (cor_mem C₀ _) (cor_ne C₀ (triJ_ne_triL k₀)))
    have hs2 := sin_thC_ne hadm.1 C₀ 0
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (mul_ne_zero hs1 hs2)
  -- the rows belonging to `T°`
  have hT : ∑ i : TRow G A, g (.inl i) • termRow (W.dir (phase x) i.1.1) i.1.2
      (tlBase G A i.1.1) = 0 := by
    rw [Fintype.sum_sum_type] at hg
    have h0 : ∑ i : Pk G A × Fin 3, g (.inr i) • rowsK W x (.inr i) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [htri i, zero_smul]
    rw [h0, add_zero] at hg
    exact hg
  have hTz := trows_indep hG hA _ hind _ hT
  rintro (i | i)
  · exact hTz i
  · exact htri i

/-- The rows of `K°` depend analytically on the parameters. -/
theorem rowsK_analytic (W : HexWalk G A) (k : RowIdx G A) :
    An (fun x : Param G A → ℝ => rowsK W x k) := by
  have hdir : ∀ t, An (fun x : Param G A → ℝ => W.dir (phase x) t) := fun t =>
    An.mul (An.expI (Sum.inl (comp G A t))) (An.const (W.u t))
  rcases k with i | ⟨C, k⟩
  · simp only [rowsK, termRow, single]
    exact An.sub (An.single _ (hdir _)) (An.single _ (hdir _))
  · simp only [rowsK, triRow, single]
    have hz : An (fun x : Param G A → ℝ => zdir x C) := An.expI (Sum.inr (Sum.inl C))
    have hth : ∀ a, An (fun x : Param G A → ℝ => thC x C a) := fun a =>
      An.coord (Sum.inr (Sum.inr (cor C a)))
    refine An.add (An.add ?_ ?_) ?_ <;>
      exact An.smul (An.rmul (An.rsin (An.sub (hth _) (hth _))) (An.rsin (hth _)))
        (An.single _ hz)

end Rows

/-! ### Generic statements from Section 3 -/

section GenericFacts

theorem generic_sinNe : Generic (fun x : Param G A → ℝ => SinNe x) := by
  classical
  refine (Generic.finset_forall (univ.filter (IsCorner G A)) (R := fun i x =>
    Real.sin (x (Sum.inr (Sum.inr i))) ≠ 0) fun i _ =>
      Generic.of_analytic (An.rsin (An.coord _)) ⟨fun _ => Real.pi / 2, by simp⟩).mono ?_
  intro x hx i hi
  exact hx i (mem_filter.mpr ⟨mem_univ _, hi⟩)

theorem generic_admissible : Generic (fun x : Param G A → ℝ => Admissible x) := by
  classical
  have h2 : Generic (fun x : Param G A → ℝ => ∀ p ∈ univ.filter (fun p : V × V => p.1 ≠ p.2),
      Real.sin (x (Sum.inr (Sum.inr p.2)) - x (Sum.inr (Sum.inr p.1))) ≠ 0) := by
    refine Generic.finset_forall _ fun p hp => Generic.of_analytic
      (An.rsin (An.sub (An.coord _) (An.coord _))) ⟨Sum.elim (fun _ => 0)
        (Sum.elim (fun _ => 0) (fun v => if v = p.2 then Real.pi / 2 else 0)), ?_⟩
    have hne : p.1 ≠ p.2 := (mem_filter.mp hp).2
    simp [hne]
  refine (generic_sinNe.and h2).mono fun x ⟨hs, hd⟩ => ⟨hs, fun C i hi j hj hij hk => ?_⟩
  have h := hd (i, j) (mem_filter.mpr ⟨mem_univ _, hij⟩)
  have e := cot_sub_mul (hs i (isCorner_of_mem hi)) (hs j (isCorner_of_mem hj))
  have hk' : Real.cot (shape x i) = Real.cot (shape x j) := hk
  rw [hk', sub_self, zero_mul, zero_mul] at e
  exact h e.symm

theorem generic_rowsIndep_Tcirc (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (W : HexWalk G A) (hW : W.Nonparallel) :
    Generic (fun x : Param G A → ℝ => RowsIndep G A (W.dir (phase x)) (Tcirc G A)) :=
  ((rowsIndep_generic hG hA W hW).comp_injective Sum.inl Sum.inl_injective).mono fun _ hx =>
    hx.mono Tcirc_subset

theorem generic_isRegular_collapsed (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (W : HexWalk G A) (hW : W.Nonparallel) :
    Generic (fun x : Param G A → ℝ => IsRegular G (W.p0 (phase x))) :=
  (isRegular_p0_generic hG hA W hW).comp_injective Sum.inl Sum.inl_injective

/-- **Proposition 5.5 (a)** relative to Lemma 5.3: regularity for generic parameters. -/
theorem isRegular_generic_of (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (W : HexWalk G A) (hW : W.Nonparallel) (hOnto : Generic (fun x => Onto W x)) :
    Generic (fun x => IsRegular G (p0 W x)) :=
  (((generic_isRegular_collapsed hG hA W hW).and hOnto).and generic_admissible).mono
    fun x h => isRegular_p0 hG hA W x h.1.1 h.1.2 h.2

/-- **Proposition 5.5 (a)** relative to Lemma 5.3: the rows of `K°` are independent for generic
parameters. -/
theorem linearIndependent_rowsK_generic_of (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (W : HexWalk G A) (hW : W.Nonparallel) (hOnto : Generic (fun x => Onto W x)) :
    Generic (fun x => LinearIndependent ℝ (rowsK W x)) := by
  obtain ⟨x₀, ⟨h1, h2⟩, h3⟩ :=
    ((hOnto.and (generic_rowsIndep_Tcirc hG hA W hW)).and generic_admissible).nonempty
  exact generic_linearIndependent (fun k x => rowsK W x k) (fun k => rowsK_analytic W k) x₀
    (linearIndependent_rowsK hG hA W x₀ h2 h1 h3)

end GenericFacts

/-! ### Proposition 5.5 (b) -/

section TransferB

theorem InH.congr_kappa {C : Pk G A} {κ κ' X : V → ℝ} (h : InH G κ C.1 X)
    (hκ : ∀ i ∈ C.1, κ i = κ' i) : InH G κ' C.1 X := by
  obtain ⟨η, hη⟩ := h
  exact ⟨η, fun i hi j hj hij => by rw [← hκ i hi, ← hκ j hj]; exact hη i hi j hj hij⟩

theorem Xc_sum (x : Param G A → ℝ) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (U : ι → V → ℂ)
    (t : V) : Xc x (∑ i ∈ s, c i • U i) t = ∑ i ∈ s, c i * Xc x (U i) t := by
  simp only [Xc, Finset.sum_apply, Pi.smul_apply, inner_sum, real_inner_smul_right]

theorem pairing_sum_right (S : Finset V) (L : V → ℂ) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (U : ι → V → ℂ) : pairing S L (∑ i ∈ s, c i • U i) = ∑ i ∈ s, c i * pairing S L (U i) := by
  have := map_sum (pairingL S L) (fun i => c i • U i) s
  simp only [map_smul, pairingL_apply, smul_eq_mul] at this
  exact this

/-- **The core of Proposition 5.5 (b).** If `Onto` holds at `x` and the load `L` does not vanish on
`K(T°)`, then for some admissible shapes (and the same phases and directions) `L` does not vanish
on `K°`. -/
theorem exists_shape (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (x : Param G A → ℝ) (hon : Onto W x) (L : V → ℂ)
    (hL : ¬ VanishesOn (Acirc G A) L (KT W x)) :
    ∃ θ : V → ℝ, Admissible (withShape x θ) ∧
      ¬ VanishesOn (Acirc G A) L (Kcirc W (withShape x θ)) := by
  classical
  by_contra hcon
  push_neg at hcon
  have hU := fun t => hon (fun s => if s = t then 1 else 0)
  choose Ut hUt hXUt using hU
  let γ : V → ℝ := fun t => pairing (Acirc G A) L (Ut t)
  -- a vector of `K(T°)` with prescribed packet coordinates, supported on the packet `C`
  have hγ : ∀ C : Pk G A, ∀ t ∈ siteSet G A C, γ t = 0 := by
    intro C
    refine span_H hG C γ fun κ hκ X hX => ?_
    let κ' : V → ℝ := fun v => if v ∈ C.1 then κ v else defaultKappa G A v
    have hκ' : ∀ C' : Pk G A, ∀ i ∈ C'.1, ∀ j ∈ C'.1, i ≠ j → κ' i ≠ κ' j := by
      intro C' i hi j hj hij
      by_cases hC : C' = C
      · subst hC
        simp only [κ', if_pos hi, if_pos hj]
        exact hκ i hi j hj hij
      · have hi' : i ∉ C.1 := fun h => hC (Pk.eq_of_mem hG hA hi h)
        have hj' : j ∉ C.1 := fun h => hC (Pk.eq_of_mem hG hA hj h)
        simp only [κ', if_neg hi', if_neg hj']
        exact defaultKappa_inj hG hA C' hi hj hij
    obtain ⟨hadm, hk⟩ := admissible_withShape hG hA x κ' hκ'
    let U : V → ℂ := ∑ t ∈ siteSet G A C, X t • Ut t
    have hUKT : U ∈ KT W x := Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hUt t)
    have hXU : ∀ s, IsPacketSite G A s → Xc x U s = if s ∈ siteSet G A C then X s else 0 := by
      intro s hs
      rw [Xc_sum]
      simp only [hXUt _ s hs, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq]
    have hUK : U ∈ Kcirc W (withShape x (fun v => shapeOf (κ' v))) := by
      refine ⟨hUKT, fun C' => ?_⟩
      rw [Xc_withShape]
      by_cases hC : C' = C
      · subst hC
        refine (hX.congr_kappa fun i hi => ?_).congr fun s hs => ?_
        · rw [hk]
          simp [κ', hi]
        · rw [hXU s (isPacketSite_of_isSiteOf hs), if_pos (mem_siteSet.mpr hs)]
      · refine InH.of_zero fun s hs => ?_
        rw [hXU s (isPacketSite_of_isSiteOf hs), if_neg]
        intro hs'
        exact hC (Pk.eq_of_isSiteOf hG hA hs (mem_siteSet.mp hs'))
    have h0 := hcon _ hadm U hUK
    rw [pairing_sum_right] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  apply hL
  intro U hU
  obtain ⟨hadm, -⟩ := admissible_withShape hG hA x (defaultKappa G A)
    (fun C i hi j hj hij => defaultKappa_inj hG hA C hi hj hij)
  let U' : V → ℂ := U - ∑ t ∈ PS G A, Xc x U t • Ut t
  have hU'KT : U' ∈ KT W x :=
    Submodule.sub_mem _ hU (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (hUt t))
  have hXU' : ∀ s, IsPacketSite G A s → Xc x U' s = 0 := by
    intro s hs
    have h1 : Xc x U' s = Xc x U s - Xc x (∑ t ∈ PS G A, Xc x U t • Ut t) s := by
      simp only [U', Xc, Pi.sub_apply, inner_sub_right]
    rw [h1, Xc_sum]
    simp only [hXUt _ s hs, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, if_pos (mem_PS.mpr hs), sub_self]
  have hU'K : U' ∈ Kcirc W (withShape x (fun v => shapeOf (defaultKappa G A v))) := by
    refine ⟨hU'KT, fun C => InH.of_zero fun s hs => ?_⟩
    rw [Xc_withShape]
    exact hXU' s (isPacketSite_of_isSiteOf hs)
  have h0 := hcon _ hadm U' hU'K
  have h1 : pairing (Acirc G A) L U' = pairing (Acirc G A) L U -
      ∑ t ∈ PS G A, Xc x U t * γ t := by
    simp only [U']
    rw [← pairingL_apply, map_sub, pairingL_apply, pairingL_apply, pairing_sum_right]
  have h2 : ∑ t ∈ PS G A, Xc x U t * γ t = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    obtain ⟨C, hC⟩ := (mem_PS.mp ht).exists_pk
    rw [hγ C t (mem_siteSet.mpr hC), mul_zero]
  rw [h1, h2, sub_zero] at h0
  exact h0

theorem an_restr {ι : Type*} [Fintype ι] (S : Finset V) {L : (ι → ℝ) → V → ℂ} (hL : An L) :
    An (fun y => restr S (L y)) := by
  refine AnalyticOnNhd.pi (f := fun v y => restr S (L y) v) fun v => ?_
  by_cases hv : v ∈ S
  · simp only [restr, if_pos hv]
    exact fun y _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : V => ℂ) v).analyticAt
      _).comp (hL y trivial)
  · simp only [restr, if_neg hv]
    exact An.const 0

theorem vanishesOn_restr_iff (S : Finset V) (L : V → ℂ) (K : Submodule ℝ (V → ℂ)) :
    VanishesOn S (restr S L) K ↔ VanishesOn S L K := by
  have h : ∀ U, pairing S (restr S L) U = pairing S L U := fun U =>
    pairing_congr_left S U fun a ha => restr_apply_mem ha
  simp only [VanishesOn, h]

/-- The parameters of `Kcirc` in a space with further parameters. -/
def parX {ι : Type*} (y : (Param G A ⊕ ι) → ℝ) : Param G A → ℝ := fun p => y (.inl p)

/-- **Proposition 5.5 (b)** relative to Lemma 5.3, with further parameters `ϑ ∈ ℝ^ι`. -/
theorem transfer_b_of {ι : Type*} [Fintype ι] (hG : IsCubicGirthFive G)
    (hA : IsMinimumSet G A) (W : HexWalk G A) (hW : W.Nonparallel)
    (hOnto : Generic (fun x => Onto W x)) (L : (Param G A ⊕ ι → ℝ) → V → ℂ) (hL : An L)
    (hLs : ∀ y (θ : V → ℝ), L (Sum.elim (withShape (parX y) θ) (fun i => y (.inr i))) = L y)
    (h : Generic (fun y => ¬ VanishesOn (Acirc G A) (L y) (KT W (parX y)))) :
    Generic (fun y => ¬ VanishesOn (Acirc G A) (L y) (Kcirc W (parX y))) := by
  classical
  have hO := hOnto.comp_injective (ι₁ := Param G A ⊕ ι) Sum.inl Sum.inl_injective
  have hR := (generic_rowsIndep_Tcirc hG hA W hW).comp_injective (ι₁ := Param G A ⊕ ι)
    Sum.inl Sum.inl_injective
  have hS := (generic_sinNe (G := G) (A := A)).comp_injective (ι₁ := Param G A ⊕ ι)
    Sum.inl Sum.inl_injective
  obtain ⟨y₁, ⟨h1, h2⟩, h3⟩ := ((h.and hO).and hR).nonempty
  obtain ⟨θ, hadm, hnv⟩ := exists_shape hG hA W (parX y₁) h2 (L y₁) h1
  let y₀ : Param G A ⊕ ι → ℝ := Sum.elim (withShape (parX y₁) θ) (fun i => y₁ (.inr i))
  have hX₀ : parX y₀ = withShape (parX y₁) θ := rfl
  have hLy₀ : L y₀ = L y₁ := hLs y₁ θ
  have hgen := generic_not_vanishesOn (Acirc G A) (fun k y => rowsK W (parX y) k)
    (fun y => restr (Acirc G A) (L y)) (fun y => Kcirc W (parX y)) (fun y => SinNe (parX y)) hS
    (fun k => An.comp_coord Sum.inl (rowsK_analytic W k)) (an_restr _ hL)
    (fun y k v hv => rowsK_supp hG hA W _ k v hv)
    (fun y v hv => restr_apply_not_mem hv)
    (fun y hy U hU hrows => (mem_Kcirc_iff_rowsK hG hA W hy hU).mpr hrows)
    y₀ (fun U hU k => by
      rw [hX₀] at hU ⊢
      have hU0 : ∀ v, v ∉ Acirc G A → U v = 0 := hU.1.1
      exact (mem_Kcirc_iff_rowsK hG hA W hadm.1 hU0).mp hU k)
    (by
      show LinearIndependent ℝ (rowsK W (parX y₀))
      rw [hX₀]
      exact linearIndependent_rowsK hG hA W _ h3 ((onto_withShape W _ θ).mpr h2) hadm)
    (by
      show ¬ VanishesOn (Acirc G A) (restr (Acirc G A) (L y₀)) (Kcirc W (parX y₀))
      rw [vanishesOn_restr_iff, hLy₀, hX₀]
      exact hnv)
  exact hgen.mono fun y hy => by rwa [vanishesOn_restr_iff] at hy

/-- **Proposition 5.5 (b)** relative to Lemma 5.3, without further parameters. -/
theorem transfer_b'_of (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) (hOnto : Generic (fun x => Onto W x)) (L : (Param G A → ℝ) → V → ℂ)
    (hL : An L) (hLs : ∀ x θ, L (withShape x θ) = L x)
    (h : Generic (fun x => ¬ VanishesOn (Acirc G A) (L x) (KT W x))) :
    Generic (fun x => ¬ VanishesOn (Acirc G A) (L x) (Kcirc W x)) := by
  have h' := transfer_b_of (ι := Empty) hG hA W hW hOnto (fun y => L (parX y))
    (An.comp_coord Sum.inl hL) (fun y θ => hLs (parX y) θ)
    (h.comp_injective (ι₁ := Param G A ⊕ Empty) Sum.inl Sum.inl_injective)
  have hg : Function.Injective (Sum.elim id Empty.elim : Param G A ⊕ Empty → Param G A) := by
    rintro (a | a) (b | b) hab
    · exact congrArg Sum.inl hab
    · exact b.elim
    · exact a.elim
    · exact a.elim
  exact h'.comp_injective _ hg

end TransferB

end TwoLevel

end FaithfulUnitDistance
