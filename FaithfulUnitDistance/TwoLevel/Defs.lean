module

public import FaithfulUnitDistance.Collapsed.Locality
public import FaithfulUnitDistance.Packets.Structure
public import FaithfulUnitDistance.Basic.Chart

@[expose] public section

/-!
# The two-level configuration: definitions (Section 5 of the paper)

Let `A` be a minimum set. The packets of `A` used in Section 5 are its isolate packets; when `A`
has no terminal packets these are all its packets (Lemma 3.9). We fix the following notation.

* `Pk G A`: the set `𝒞` of (isolate) packets, as a finite type.
* `Acirc G A`: `A° = A \ A_C`, the anchors that are not corners.
* `Tcirc G A`: `T°`, the elements of `T` that are not sites of a packet.
* `PS G A`: the sites of the packets.
* `IsOutside G A s`: `s` is a site outside the packets.
* `site G i j`: the common neighbour `t_ij` of two corners (junk for other pairs).
* `third G A t`: the third anchor `r_e` of a packet site `t = t_e` (junk for other vertices).
* `pkOf G A v`: the packet of which `v` is a corner or a site.

**Parameters.** The parameters are the phases of the components of `G - A`, the directions
`z_C = exp(i ψ_C)` of the packets and the shapes `θ_i` of the corners. We lift the torus to
`Param G A → ℝ` with `Param G A = ConnectedComponent ⊕ (Pk G A ⊕ V)`: the coordinate `.inl P` is
the phase of `P`, `.inr (.inl C)` the angle `ψ_C` of `z_C`, and `.inr (.inr i)` the shape angle
`θ_i` of the vertex `i`. The phases of the components that are sites of a packet and the shape
angles of vertices that are not corners are unused; this is harmless for genericity.

**Definition 5.1** (`p0`). `v_i = cos θ_i z_C + sin θ_i J z_C = exp(i θ_i) z_C` (`vvec`), and the
two-level configuration places the anchors of `A°` at `0`, a site `s` outside the packets at
`u_s` (`W.dir`), the sites of a packet `C` at `z_C`, and a corner `i ∈ C` at `z_C + v_i`.

`κ_i = cot θ_i` (`kappa`); `H_C` (`InH`, equation (19)); `X^C_e(U) = z_C · U_{r_e}` (`Xc`, indexed by
the site `t_e`); `K(T°)` (`KT`, as a subspace of the velocity vectors vanishing outside `A°`) and
`K°` (`Kcirc`).

## Deviations from the paper

* The set `E_C` of the six pairs of corners is represented by the six sites `t_e` of `C`: a vector
  `X ∈ ℝ^{E_C}` is a function `V → ℝ` read at the sites of `C`.
* `K(T°)` and `K°` are submodules of `V → ℂ`, consisting of vectors vanishing outside `A°`.
* Genericity is with respect to the lifted parameter space `Param G A → ℝ`
  (`FaithfulUnitDistance.Generic`).
-/

set_option linter.unusedSectionVars false

namespace FaithfulUnitDistance

namespace TwoLevel

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

section Defs

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A : Finset V)

/-- The set `𝒞` of packets: the isolate packets of `A`. -/
abbrev Pk := {C : Finset V // IsIsolatePacket G A C}

noncomputable instance instFintypePk : Fintype (Pk G A) := Fintype.ofFinite _

/-- The parameter index: phases of the components, directions of the packets, shapes of the
corners. -/
abbrev Param := (forestGraph G A).ConnectedComponent ⊕ (Pk G A ⊕ V)

open scoped Classical in
/-- `A° = A \ A_C`. -/
noncomputable def Acirc : Finset V := A.filter (fun a => ¬ IsCorner G A a)

open scoped Classical in
/-- `T°`: the elements of `T` that are not sites of a packet. -/
noncomputable def Tcirc : Finset V := (Tset G A).filter (fun t => ¬ IsPacketSite G A t)

open scoped Classical in
/-- The sites of the packets. -/
noncomputable def PS : Finset V := univ.filter (IsPacketSite G A)

/-- A site outside the packets. -/
def IsOutside (s : V) : Prop := s ∉ A ∧ ¬ IsPacketSite G A s

open scoped Classical in
/-- The common neighbour of `i` and `j`: the site `t_ij` of two corners of a packet. -/
noncomputable def site (i j : V) : V := if h : ∃ t, G.Adj i t ∧ G.Adj j t then h.choose else i

open scoped Classical in
/-- The third anchor `r_e` of a packet site `t_e`. -/
noncomputable def third (t : V) : V :=
  if h : ∃ r, ∃ C, IsThirdAnchorOf G A C t r then h.choose else t

open scoped Classical in
/-- The packet of which `v` is a corner or a site. -/
noncomputable def pkOf (v : V) : Option (Pk G A) :=
  if h : ∃ C : Pk G A, v ∈ C.1 ∨ IsSiteOf G C.1 v then some h.choose else none

/-- The sites of the packet `C`. -/
noncomputable def siteSet (C : Pk G A) : Finset V := by
  classical exact univ.filter (IsSiteOf G C.1)

end Defs

section Params

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- The phases of the components. -/
def phase (x : Param G A → ℝ) : Phase G A := fun P => x (.inl P)

/-- The angle `ψ_C` of the direction of `C`. -/
def psi (x : Param G A → ℝ) (C : Pk G A) : ℝ := x (.inr (.inl C))

/-- The shape angle `θ_i`. -/
def shape (x : Param G A → ℝ) (i : V) : ℝ := x (.inr (.inr i))

/-- The direction `z_C = exp(i ψ_C)` of the packet `C`. -/
noncomputable def zdir (x : Param G A → ℝ) (C : Pk G A) : ℂ := exp (↑(psi x C) * I)

/-- The direction `z_C` of the packet of a corner or a site (junk `1` for other vertices). -/
noncomputable def zOf (x : Param G A → ℝ) (v : V) : ℂ :=
  match pkOf G A v with
  | some C => zdir x C
  | none => 1

/-- `v_i = cos θ_i z_C + sin θ_i J z_C = exp(i θ_i) z_C`. -/
noncomputable def vvec (x : Param G A → ℝ) (i : V) : ℂ := exp (↑(shape x i) * I) * zOf x i

/-- `κ_i = cot θ_i`. -/
noncomputable def kappa (x : Param G A → ℝ) (i : V) : ℝ := Real.cot (shape x i)

open scoped Classical in
/-- The uniform direction `u_t` of Theorem 5.8: `z_C` for a site of a packet `C`, and `u_t` of the
hexagon walk otherwise. -/
noncomputable def udir (W : HexWalk G A) (x : Param G A → ℝ) (t : V) : ℂ :=
  if IsPacketSite G A t then zOf x t else W.dir (phase x) t

open scoped Classical in
/-- **Definition 5.1.** The two-level configuration: anchors of `A°` at `0`, sites outside the
packets at `u_s`, the sites of a packet `C` at `z_C`, and a corner `i ∈ C` at `z_C + v_i`. -/
noncomputable def p0 (W : HexWalk G A) (x : Param G A → ℝ) (v : V) : ℂ :=
  if v ∈ A then (if IsCorner G A v then zOf x v + vvec x v else 0) else udir W x v

/-- `K(T°)`, as a subspace of the velocity vectors vanishing outside `A°`. -/
noncomputable def KT (W : HexWalk G A) (x : Param G A → ℝ) : Submodule ℝ (V → ℂ) :=
  Kspace G (Acirc G A) (W.dir (phase x)) (Tcirc G A)

/-- `X^C_e(U) = z_C · U_{r_e}`, indexed by the site `t = t_e`. -/
noncomputable def Xc (x : Param G A → ℝ) (U : V → ℂ) (t : V) : ℝ :=
  ⟪zOf x t, U (third G A t)⟫_ℝ

end Params

section HDef

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Equation (19).** `X ∈ H_C`: there is `η` with `(κ_i - κ_j) X_ij = η_i - η_j` for all pairs
of distinct corners of `C`. -/
def InH (κ : V → ℝ) (C : Finset V) (X : V → ℝ) : Prop :=
  ∃ η : V → ℝ, ∀ i ∈ C, ∀ j ∈ C, i ≠ j → (κ i - κ j) * X (site G i j) = η i - η j

variable {G}

theorem InH.zero {κ : V → ℝ} {C : Finset V} : InH G κ C 0 :=
  ⟨0, fun _ _ _ _ _ => by simp⟩

theorem InH.add {κ : V → ℝ} {C : Finset V} {X X' : V → ℝ} (h : InH G κ C X)
    (h' : InH G κ C X') : InH G κ C (X + X') := by
  obtain ⟨η, hη⟩ := h
  obtain ⟨η', hη'⟩ := h'
  refine ⟨η + η', fun i hi j hj hij => ?_⟩
  have h1 := hη i hi j hj hij
  have h2 := hη' i hi j hj hij
  simp only [Pi.add_apply]
  linear_combination h1 + h2

theorem InH.smul {κ : V → ℝ} {C : Finset V} {X : V → ℝ} (c : ℝ) (h : InH G κ C X) :
    InH G κ C (c • X) := by
  obtain ⟨η, hη⟩ := h
  refine ⟨c • η, fun i hi j hj hij => ?_⟩
  have h1 := hη i hi j hj hij
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination c * h1

end HDef

section KDef

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

theorem Xc_add (x : Param G A → ℝ) (U U' : V → ℂ) : Xc x (U + U') = Xc x U + Xc x U' := by
  funext t
  simp [Xc, inner_add_right]

theorem Xc_smul (x : Param G A → ℝ) (c : ℝ) (U : V → ℂ) : Xc x (c • U) = c • Xc x U := by
  funext t
  simp only [Xc, Pi.smul_apply, real_inner_smul_right, smul_eq_mul]

theorem Xc_zero (x : Param G A → ℝ) : Xc x (0 : V → ℂ) = 0 := by
  funext t
  simp [Xc]

/-- `K° = {U ∈ K(T°) : X^C(U) ∈ H_C for every packet C}`. -/
noncomputable def Kcirc (W : HexWalk G A) (x : Param G A → ℝ) : Submodule ℝ (V → ℂ) where
  carrier := {U | U ∈ KT W x ∧ ∀ C : Pk G A, InH G (kappa x) C.1 (Xc x U)}
  add_mem' {U U'} hU hU' :=
    ⟨(KT W x).add_mem hU.1 hU'.1, fun C => by rw [Xc_add]; exact (hU.2 C).add (hU'.2 C)⟩
  zero_mem' := ⟨(KT W x).zero_mem, fun C => by rw [Xc_zero]; exact InH.zero⟩
  smul_mem' c U hU :=
    ⟨(KT W x).smul_mem c hU.1, fun C => by rw [Xc_smul]; exact (hU.2 C).smul c⟩

theorem mem_Kcirc {W : HexWalk G A} {x : Param G A → ℝ} {U : V → ℂ} :
    U ∈ Kcirc W x ↔ U ∈ KT W x ∧ ∀ C : Pk G A, InH G (kappa x) C.1 (Xc x U) := Iff.rfl

theorem Kcirc_le_KT (W : HexWalk G A) (x : Param G A → ℝ) : Kcirc W x ≤ KT W x :=
  fun _ h => h.1

/-- Shapes with `sin θ_i ≠ 0` for every corner. -/
def SinNe (x : Param G A → ℝ) : Prop := ∀ i, IsCorner G A i → Real.sin (shape x i) ≠ 0

/-- Admissible shapes: `sin θ_i ≠ 0` and the `κ_i` are distinct in every packet. -/
def Admissible (x : Param G A → ℝ) : Prop :=
  SinNe x ∧ ∀ C : Pk G A, ∀ i ∈ C.1, ∀ j ∈ C.1, i ≠ j → kappa x i ≠ kappa x j

end KDef

/-! ## Basic facts on corners, sites and third anchors -/

section Facts

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

theorem mem_Acirc {a : V} : a ∈ Acirc G A ↔ a ∈ A ∧ ¬ IsCorner G A a := by
  classical
  simp [Acirc]

theorem mem_Tcirc {t : V} : t ∈ Tcirc G A ↔ InT G A t ∧ ¬ IsPacketSite G A t := by
  classical
  simp [Tcirc, Tset]

theorem mem_PS {t : V} : t ∈ PS G A ↔ IsPacketSite G A t := by
  classical
  simp [PS]

theorem mem_siteSet {C : Pk G A} {t : V} : t ∈ siteSet G A C ↔ IsSiteOf G C.1 t := by
  classical
  simp [siteSet]

theorem Acirc_subset : Acirc G A ⊆ A := fun _ h => (mem_Acirc.mp h).1

theorem Tcirc_subset : Tcirc G A ⊆ Tset G A := by
  intro t ht
  classical
  simp only [Tset, mem_filter, mem_univ, true_and]
  exact (mem_Tcirc.mp ht).1

theorem _root_.FaithfulUnitDistance.IsPacketSite.notMem_anchor {t : V} (h : IsPacketSite G A t) :
    t ∉ A := h.isIsolate.1

theorem _root_.FaithfulUnitDistance.IsPacketSite.exists_pk {t : V} (h : IsPacketSite G A t) :
    ∃ C : Pk G A, IsSiteOf G C.1 t := by
  obtain ⟨C, hC, ht⟩ := h
  exact ⟨⟨C, hC⟩, ht⟩

theorem _root_.FaithfulUnitDistance.IsCorner.exists_pk {i : V} (h : IsCorner G A i) :
    ∃ C : Pk G A, i ∈ C.1 := by
  obtain ⟨C, hC, hi⟩ := h
  exact ⟨⟨C, hC⟩, hi⟩

theorem isCorner_of_mem {C : Pk G A} {i : V} (h : i ∈ C.1) : IsCorner G A i := ⟨C.1, C.2, h⟩

theorem isPacketSite_of_isSiteOf {C : Pk G A} {t : V} (h : IsSiteOf G C.1 t) :
    IsPacketSite G A t := ⟨C.1, C.2, h⟩

theorem Pk.mem_A (C : Pk G A) {i : V} (h : i ∈ C.1) : i ∈ A := C.2.1.subset h

theorem _root_.FaithfulUnitDistance.IsSiteOf.notMem_anchor {C : Pk G A} {t : V}
    (h : IsSiteOf G C.1 t) : t ∉ A :=
  (isPacketSite_of_isSiteOf h).notMem_anchor

theorem Pk.ext' {C C' : Pk G A} (h : C.1 = C'.1) : C = C' := Subtype.ext h

theorem Pk.eq_of_mem (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {C C' : Pk G A} {i : V}
    (h : i ∈ C.1) (h' : i ∈ C'.1) : C = C' :=
  Subtype.ext (C.2.eq_of_mem hG hA C'.2 h h')

theorem Pk.eq_of_isSiteOf (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {C C' : Pk G A}
    {t : V} (h : IsSiteOf G C.1 t) (h' : IsSiteOf G C'.1 t) : C = C' :=
  Subtype.ext (C.2.eq_of_isSiteOf hG hA C'.2 h h')

theorem pkOf_eq_of_mem (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {C : Pk G A} {v : V}
    (hv : v ∈ C.1) : pkOf G A v = some C := by
  classical
  have h : ∃ C : Pk G A, v ∈ C.1 ∨ IsSiteOf G C.1 v := ⟨C, Or.inl hv⟩
  unfold pkOf
  rw [dif_pos h]
  congr 1
  rcases h.choose_spec with h1 | h1
  · exact Pk.eq_of_mem hG hA h1 hv
  · exact absurd (C.mem_A hv) h1.notMem_anchor

theorem pkOf_eq_of_isSiteOf (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {C : Pk G A}
    {v : V} (hv : IsSiteOf G C.1 v) : pkOf G A v = some C := by
  classical
  have h : ∃ C : Pk G A, v ∈ C.1 ∨ IsSiteOf G C.1 v := ⟨C, Or.inr hv⟩
  unfold pkOf
  rw [dif_pos h]
  congr 1
  rcases h.choose_spec with h1 | h1
  · exact absurd (h.choose.mem_A h1) hv.notMem_anchor
  · exact Pk.eq_of_isSiteOf hG hA h1 hv

theorem zOf_eq_of_mem (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (x : Param G A → ℝ)
    {C : Pk G A} {v : V} (hv : v ∈ C.1) : zOf x v = zdir x C := by
  simp [zOf, pkOf_eq_of_mem hG hA hv]

theorem zOf_eq_of_isSiteOf (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (x : Param G A → ℝ) {C : Pk G A} {v : V} (hv : IsSiteOf G C.1 v) : zOf x v = zdir x C := by
  simp [zOf, pkOf_eq_of_isSiteOf hG hA hv]

theorem norm_exp_ofReal_mul_I' (a : ℝ) : ‖exp (↑a * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I a

theorem norm_zdir (x : Param G A → ℝ) (C : Pk G A) : ‖zdir x C‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem norm_zOf (x : Param G A → ℝ) (v : V) : ‖zOf x v‖ = 1 := by
  unfold zOf
  cases pkOf G A v with
  | none => simp
  | some C => exact norm_zdir x C

theorem norm_vvec (x : Param G A → ℝ) (i : V) : ‖vvec x i‖ = 1 := by
  rw [vvec, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_zOf, one_mul]

/-! ### Third anchors -/

theorem isThirdAnchorOf_third (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {C : Pk G A}
    {t : V} (ht : IsSiteOf G C.1 t) : IsThirdAnchorOf G A C.1 t (third G A t) := by
  classical
  obtain ⟨r, hr, -⟩ := C.2.existsUnique_thirdAnchor hG ht
  have h : ∃ r, ∃ C, IsThirdAnchorOf G A C t r := ⟨r, C.1, hr⟩
  unfold third
  rw [dif_pos h]
  obtain ⟨C', hC'⟩ := h.choose_spec
  have hCC : C' = C.1 := hC'.1.eq_of_isSiteOf hG hA C.2 hC'.2.1 ht
  rw [hCC] at hC'
  exact hC'

theorem third_mem (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {C : Pk G A} {t : V}
    (ht : IsSiteOf G C.1 t) : third G A t ∈ A :=
  (isThirdAnchorOf_third hG hA ht).2.2.1

theorem adj_third (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {C : Pk G A} {t : V}
    (ht : IsSiteOf G C.1 t) : G.Adj (third G A t) t :=
  (isThirdAnchorOf_third hG hA ht).2.2.2.1

theorem third_not_mem (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {C : Pk G A} {t : V}
    (ht : IsSiteOf G C.1 t) : third G A t ∉ C.1 :=
  (isThirdAnchorOf_third hG hA ht).2.2.2.2

theorem third_mem_Acirc (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {C : Pk G A} {t : V}
    (ht : IsSiteOf G C.1 t) : third G A t ∈ Acirc G A :=
  mem_Acirc.mpr ⟨third_mem hG hA ht, (isThirdAnchorOf_third hG hA ht).not_isCorner hG hA⟩

theorem third_mem_Acirc' (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {t : V}
    (ht : IsPacketSite G A t) : third G A t ∈ Acirc G A := by
  obtain ⟨C, hC⟩ := ht.exists_pk
  exact third_mem_Acirc hG hA hC

/-- The third anchors of different packet sites are different. -/
theorem third_inj (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {C C' : Pk G A} {t t' : V}
    (ht : IsSiteOf G C.1 t) (ht' : IsSiteOf G C'.1 t') (h : third G A t = third G A t') :
    t = t' := by
  have h1 := isThirdAnchorOf_third hG hA ht
  have h2 := isThirdAnchorOf_third hG hA ht'
  rw [h] at h1
  exact (h2.unique hG hA h1).2

theorem third_inj' (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {t t' : V}
    (ht : IsPacketSite G A t) (ht' : IsPacketSite G A t') (h : third G A t = third G A t') :
    t = t' := by
  obtain ⟨C, hC⟩ := ht.exists_pk
  obtain ⟨C', hC'⟩ := ht'.exists_pk
  exact third_inj hG hA hC hC' h

/-- The third anchor is the only anchor adjacent to `t` outside its packet. -/
theorem eq_third (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {C : Pk G A} {t r : V}
    (ht : IsSiteOf G C.1 t) (hr : r ∈ A) (hrt : G.Adj r t) (hrC : r ∉ C.1) : r = third G A t := by
  obtain ⟨r', -, hu⟩ := C.2.existsUnique_thirdAnchor hG ht
  exact (hu r ⟨C.2, ht, hr, hrt, hrC⟩).trans (hu _ (isThirdAnchorOf_third hG hA ht)).symm

/-! ### Sites -/

theorem site_spec {i j : V} (h : ∃ t, G.Adj i t ∧ G.Adj j t) :
    G.Adj i (site G i j) ∧ G.Adj j (site G i j) := by
  classical
  unfold site
  rw [dif_pos h]
  exact h.choose_spec

theorem Pk.site_adj (C : Pk G A) {i j : V} (hi : i ∈ C.1) (hj : j ∈ C.1) (hij : i ≠ j) :
    G.Adj i (site G i j) ∧ G.Adj j (site G i j) :=
  site_spec (C.2.1.site i hi j hj hij)

theorem Pk.isSiteOf_site (C : Pk G A) {i j : V} (hi : i ∈ C.1) (hj : j ∈ C.1) (hij : i ≠ j) :
    IsSiteOf G C.1 (site G i j) :=
  ⟨i, hi, j, hj, hij, (C.site_adj hi hj hij).1, (C.site_adj hi hj hij).2⟩

theorem eq_site (hG : IsCubicGirthFive G) {i j t : V} (hij : i ≠ j) (hit : G.Adj i t)
    (hjt : G.Adj j t) : t = site G i j := by
  have := site_spec ⟨t, hit, hjt⟩
  exact hG.common_neighbour_unique hij hit hjt this.1 this.2

theorem site_comm (hG : IsCubicGirthFive G) {i j : V} (hij : i ≠ j)
    (h : ∃ t, G.Adj i t ∧ G.Adj j t) : site G i j = site G j i := by
  have h1 := site_spec h
  exact eq_site hG hij.symm h1.2 h1.1

theorem Pk.site_comm (hG : IsCubicGirthFive G) (C : Pk G A) {i j : V} (hi : i ∈ C.1)
    (hj : j ∈ C.1) (hij : i ≠ j) : site G i j = site G j i :=
  TwoLevel.site_comm hG hij (C.2.1.site i hi j hj hij)

theorem _root_.FaithfulUnitDistance.IsSiteOf.exists_other {C : Pk G A} {t i : V} (ht : IsSiteOf G C.1 t) (hi : i ∈ C.1)
    (hit : G.Adj i t) : ∃ j ∈ C.1, j ≠ i ∧ G.Adj j t := by
  obtain ⟨a, ha, b, hb, hab, hat, hbt⟩ := ht
  by_cases hia : i = a
  · subst hia
    exact ⟨b, hb, hab.symm, hbt⟩
  · exact ⟨a, ha, Ne.symm hia, hat⟩

theorem Pk.isSiteOf_of_adj (hG : IsCubicGirthFive G) (C : Pk G A) {i w : V} (hi : i ∈ C.1)
    (h : G.Adj i w) : IsSiteOf G C.1 w :=
  C.2.1.isSiteOf_of_adj hG hi h

/-- A corner adjacent to a site of a packet belongs to that packet. -/
theorem mem_of_adj_isSiteOf (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {C : Pk G A}
    {t i : V} (ht : IsSiteOf G C.1 t) (hi : IsCorner G A i) (hit : G.Adj i t) : i ∈ C.1 := by
  obtain ⟨C', hC'⟩ := hi.exists_pk
  have := C'.isSiteOf_of_adj hG hC' hit
  rw [Pk.eq_of_isSiteOf hG hA this ht] at hC'
  exact hC'

/-! ### `T°` and `A°` -/

theorem mem_Acirc_of_mem_N (hG : IsCubicGirthFive G) {t a : V} (ht : ¬ IsPacketSite G A t)
    (ha : a ∈ N G A t) : a ∈ Acirc G A := by
  have h := mem_N.mp ha
  exact mem_Acirc.mpr ⟨h.2, not_isCorner_of_adj hG ht h.1⟩

theorem N_Acirc (hG : IsCubicGirthFive G) {t : V} (ht : ¬ IsPacketSite G A t) :
    N G (Acirc G A) t = N G A t := by
  ext a
  simp only [mem_N]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, Acirc_subset h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, mem_Acirc_of_mem_N hG ht (mem_N.mpr ⟨h1, h2⟩)⟩

theorem Tcirc.notMem_anchor {t : V} (ht : t ∈ Tcirc G A) : t ∉ A := (mem_Tcirc.mp ht).1.1

theorem Tcirc.not_isPacketSite {t : V} (ht : t ∈ Tcirc G A) : ¬ IsPacketSite G A t :=
  (mem_Tcirc.mp ht).2

theorem _root_.FaithfulUnitDistance.IsTerminal.mem_Tcirc {t : V} (ht : IsTerminal G A t) :
    t ∈ Tcirc G A :=
  TwoLevel.mem_Tcirc.mpr ⟨⟨ht.1, ht.2.le⟩, ht.not_isPacketSite⟩

/-- `T°` is closed under mates. -/
theorem Tcirc_closedUnderMates : ClosedUnderMates G A (Tcirc G A) :=
  fun _ _ _ hm => hm.2.1.mem_Tcirc

/-- Without terminal packets every packet is an isolate packet. -/
theorem isIsolatePacket_of_isPacket (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (hTP : ∀ Q, ¬ IsTerminalPacket G A Q) {Q : Finset V} (hQ : IsPacket G A Q) :
    IsIsolatePacket G A Q := by
  rcases hQ.structure hG hA with h | h
  · exact ⟨hQ, h⟩
  · exact absurd ⟨hQ, h.1⟩ (hTP Q)

/-- `T°` contains no packet (when `A` has no terminal packets). -/
theorem Tcirc_noPacket (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (hTP : ∀ Q, ¬ IsTerminalPacket G A Q) (Q : Finset V) (hQ : IsPacket G A Q) :
    ¬ ContainsPacket G (Tcirc G A) Q := by
  intro hc
  have hiso := isIsolatePacket_of_isPacket hG hA hTP hQ
  have h2 : 1 < Q.card := by rw [hQ.card]; norm_num
  obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp h2
  obtain ⟨t, hat, hbt⟩ := hQ.site a ha b hb hab
  exact Tcirc.not_isPacketSite (hc a ha b hb hab t hat hbt) ⟨Q, hiso, a, ha, b, hb, hab, hat, hbt⟩

/-- The component of an isolate is a single vertex. -/
theorem eq_of_comp_eq_isIsolate {s t : V} (ht : IsIsolate G A t)
    (h : comp G A s = comp G A t) : s = t := by
  have hr : (forestGraph G A).Reachable t s := (ConnectedComponent.eq.mp h).symm
  obtain ⟨p⟩ := hr
  cases p with
  | nil => rfl
  | cons hadj _ => exact absurd (ht.mem_of_adj hadj.1) hadj.2.2

/-! ### Classification of the edges -/

theorem anchor_adj_cases (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {a w : V}
    (ha : a ∈ A) (h : G.Adj a w) :
    (∃ C : Pk G A, a ∈ C.1 ∧ IsSiteOf G C.1 w) ∨
      (a ∈ Acirc G A ∧ IsPacketSite G A w ∧ a = third G A w) ∨
      (a ∈ Acirc G A ∧ IsOutside G A w) := by
  by_cases hc : IsCorner G A a
  · obtain ⟨C, hC⟩ := hc.exists_pk
    exact Or.inl ⟨C, hC, C.isSiteOf_of_adj hG hC h⟩
  · have haA : a ∈ Acirc G A := mem_Acirc.mpr ⟨ha, hc⟩
    have hw : w ∉ A := hA.1.not_mem_of_adj ha h
    by_cases hp : IsPacketSite G A w
    · obtain ⟨C, hC⟩ := hp.exists_pk
      have haC : a ∉ C.1 := fun h' => hc (isCorner_of_mem h')
      exact Or.inr (Or.inl ⟨haA, hp, eq_third hG hA hC ha h haC⟩)
    · exact Or.inr (Or.inr ⟨haA, hw, hp⟩)

/-- Every edge of `G` is a path edge or a spoke outside the packets, an edge `t_e r_e`, or an edge
between a corner and a site of its packet. -/
theorem adj_cases (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {u v : V} (h : G.Adj u v) :
    ((forestGraph G A).Adj u v ∧ IsOutside G A u ∧ IsOutside G A v) ∨
      (IsOutside G A u ∧ v ∈ Acirc G A) ∨ (u ∈ Acirc G A ∧ IsOutside G A v) ∨
      (IsPacketSite G A u ∧ v = third G A u) ∨ (u = third G A v ∧ IsPacketSite G A v) ∨
      (∃ C : Pk G A, u ∈ C.1 ∧ IsSiteOf G C.1 v) ∨ (∃ C : Pk G A, IsSiteOf G C.1 u ∧ v ∈ C.1) := by
  by_cases hu : u ∈ A
  · rcases anchor_adj_cases hG hA hu h with h1 | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h1)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, h2⟩))))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · by_cases hv : v ∈ A
    · rcases anchor_adj_cases hG hA hv h.symm with ⟨C, h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨C, h2, h1⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h3⟩)))
      · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · have hf : (forestGraph G A).Adj u v := ⟨h, hu, hv⟩
      refine Or.inl ⟨hf, ⟨hu, fun hp => ?_⟩, ⟨hv, fun hp => ?_⟩⟩
      · exact hv (hp.isIsolate.mem_of_adj h)
      · exact hu (hp.isIsolate.mem_of_adj h.symm)

/-! ### Positions in `p₀` -/

variable (W : HexWalk G A) (x : Param G A → ℝ)

theorem p0_of_mem_Acirc {a : V} (ha : a ∈ Acirc G A) : p0 W x a = 0 := by
  have h := mem_Acirc.mp ha
  simp [p0, h.1, h.2]

theorem p0_of_isOutside {s : V} (hs : IsOutside G A s) : p0 W x s = W.dir (phase x) s := by
  simp [p0, udir, hs.1, hs.2]

theorem p0_of_isPacketSite {t : V} (ht : IsPacketSite G A t) : p0 W x t = zOf x t := by
  simp [p0, udir, ht.notMem_anchor, ht]

theorem p0_of_isCorner {i : V} (hi : IsCorner G A i) : p0 W x i = zOf x i + vvec x i := by
  simp [p0, hi.mem, hi]

theorem udir_of_isPacketSite {t : V} (ht : IsPacketSite G A t) : udir W x t = zOf x t := by
  simp [udir, ht]

theorem udir_of_not {t : V} (ht : ¬ IsPacketSite G A t) : udir W x t = W.dir (phase x) t := by
  simp [udir, ht]

theorem collapsed_p0_of_mem {a : V} (ha : a ∈ A) (φ : Phase G A) : W.p0 φ a = 0 := by
  simp [HexWalk.p0, ha]

theorem collapsed_p0_of_not_mem {s : V} (hs : s ∉ A) (φ : Phase G A) : W.p0 φ s = W.dir φ s := by
  simp [HexWalk.p0, hs]

theorem norm_dir (φ : Phase G A) {s : V} (hs : s ∉ A) : ‖W.dir φ s‖ = 1 := by
  rw [HexWalk.dir, norm_mul, Complex.norm_exp_ofReal_mul_I, W.norm_u s hs, one_mul]

end Facts

end TwoLevel

end FaithfulUnitDistance
