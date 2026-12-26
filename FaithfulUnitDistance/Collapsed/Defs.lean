module

public import FaithfulUnitDistance.Anchors.Defs
public import FaithfulUnitDistance.Basic.Flex
public import FaithfulUnitDistance.Basic.Generic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Span.Defs

@[expose] public section

/-!
# The collapsed configuration and the row spaces `K(T')` (Section 3.2–3.3 of the paper)

The plane is `ℂ`; `J` is multiplication by `I` and the rotation by `60°` is multiplication by
`ω = exp(iπ/3)`.

* `HexWalk G A`: a choice of hexagon walks for all path components (base directions `u s` of the
  sites; consecutive sites differ by a rotation by `±60°`). The phases are the rotations of the
  components: `Phase G A` is `ℝ`-valued on the components of `G - A`, and `W.dir φ s` is the
  rotated direction. Isolates are components too, so their directions are `exp(iφ) * u s`.
* `W.Nonparallel`: the two terminals of each path component have non-parallel directions
  (condition (3.2)).
* `W.p0 φ`: the collapsed configuration — anchors at `0`, the site `s` at `W.dir φ s`.
* `Kspace G A u T'`: the space `K(T')` of anchor velocities `U` (functions `V → ℂ` vanishing at the
  sites) with `u_t · (U_a - U_b) = 0` for `t ∈ T'`, `a, b ∈ N_t`.
* `pairing A W U = Σ_{a ∈ A} W_a · U_a`, `VanishesOn A W K`.
* `IsDep`, `RowsIndep`: dependences of the rows of `T'` and their independence.
* The pair graph `Π` (`PiEdge`), the shift sign of mates (`IsPosShift`), twin diamonds and
  compatible walks (Definition 3.13).

Deviation from the paper: the phase space is lifted from the torus to `ℝ^components`, and
"generic" means "outside the zero set of a real-analytic function that is not identically zero"
(`FaithfulUnitDistance.Generic`).
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
  (A : Finset V)

/-- The rotation by `60°`. -/
noncomputable def ω : ℂ := Complex.exp (↑(Real.pi / 3) * Complex.I)

/-- Hexagon walks for all path components of `G - A`. -/
structure HexWalk where
  /-- base direction of each site -/
  u : V → ℂ
  norm_u : ∀ s, s ∉ A → ‖u s‖ = 1
  step : ∀ s s', (forestGraph G A).Adj s s' → u s' = u s * ω ∨ u s' = u s * conj ω

/-- The phase space: one real parameter per component of `G - A`. -/
abbrev Phase := (forestGraph G A).ConnectedComponent → ℝ

namespace HexWalk

variable {G A}
variable (W : HexWalk G A)

/-- Condition (3.2): mates have non-parallel directions. -/
def Nonparallel : Prop :=
  ∀ t t', AreMates G A t t' → W.u t' ≠ W.u t ∧ W.u t' ≠ -W.u t

/-- The direction of a site for the phases `φ`. -/
noncomputable def dir (φ : Phase G A) (s : V) : ℂ :=
  Complex.exp (↑(φ (comp G A s)) * Complex.I) * W.u s

/-- The collapsed configuration: anchors at the origin, the site `s` at `W.dir φ s`. -/
noncomputable def p0 (φ : Phase G A) (v : V) : ℂ := if v ∈ A then 0 else W.dir φ v

/-- The sign `σ` of the step from `s` to `s'`: `+1` if `u s' = ω u s`. -/
noncomputable def sigma (s s' : V) : ℝ := if W.u s' = W.u s * ω then 1 else -1

/-- The reflected walks on the components where `r` is true. -/
noncomputable def reflect (r : (forestGraph G A).ConnectedComponent → Bool) : HexWalk G A where
  u s := if r (comp G A s) then conj (W.u s) else W.u s
  norm_u s hs := by
    split_ifs
    · rw [Complex.norm_conj]; exact W.norm_u s hs
    · exact W.norm_u s hs
  step s s' h := by
    have hc : comp G A s' = comp G A s :=
      ((SimpleGraph.ConnectedComponent.eq).2 (SimpleGraph.Adj.reachable h)).symm
    rw [hc]
    split_ifs
    · rcases W.step s s' h with h' | h'
      · right; rw [h', map_mul]
      · left; rw [h', map_mul, Complex.conj_conj]
    · exact W.step s s' h

end HexWalk

/-- The space `K(T')`. -/
def Kspace (u : V → ℂ) (T' : Finset V) : Submodule ℝ (V → ℂ) where
  carrier := {U | (∀ v, v ∉ A → U v = 0) ∧
    ∀ t ∈ T', ∀ a ∈ N G A t, ∀ b ∈ N G A t, ⟪u t, U a - U b⟫_ℝ = 0}
  add_mem' {U U'} hU hU' := by
    refine ⟨fun v hv => by simp [hU.1 v hv, hU'.1 v hv], fun t ht a ha b hb => ?_⟩
    have h1 := hU.2 t ht a ha b hb
    have h2 := hU'.2 t ht a ha b hb
    simp only [Pi.add_apply]
    rw [add_sub_add_comm, inner_add_right, h1, h2, add_zero]
  zero_mem' := ⟨fun _ _ => rfl, fun _ _ _ _ _ _ => by simp⟩
  smul_mem' c U hU := by
    refine ⟨fun v hv => by simp [hU.1 v hv], fun t ht a ha b hb => ?_⟩
    simp only [Pi.smul_apply]
    rw [← smul_sub, real_inner_smul_right, hU.2 t ht a ha b hb, mul_zero]

/-- A load acts on anchor velocities by `W · U = Σ_{a ∈ A} W_a · U_a`. -/
noncomputable def pairing (W U : V → ℂ) : ℝ := ∑ a ∈ A, ⟪W a, U a⟫_ℝ

/-- A load vanishes on a space of anchor velocities. -/
def VanishesOn (W : V → ℂ) (K : Submodule ℝ (V → ℂ)) : Prop := ∀ U ∈ K, pairing A W U = 0

/-- The load `w[a]`. -/
noncomputable def single (a : V) (w : ℂ) : V → ℂ := Pi.single a w

/-- A dependence of the rows belonging to `T'` (equation (3.6)), with coefficients `c t a` for
`t ∈ T'`, `a ∈ N_t`; values off these incidences are ignored. -/
def IsDep (u : V → ℂ) (T' : Finset V) (c : V → V → ℝ) : Prop :=
  (∀ t ∈ T', ∑ a ∈ N G A t, c t a = 0) ∧
    ∀ a ∈ A, ∑ t ∈ T'.filter (fun t => a ∈ N G A t), c t a • u t = 0

/-- The rows belonging to `T'` are linearly independent: every dependence is zero. -/
def RowsIndep (u : V → ℂ) (T' : Finset V) : Prop :=
  ∀ c, IsDep G A u T' c → ∀ t ∈ T', ∀ a ∈ N G A t, c t a = 0

/-- The number of rows belonging to `T'`: `Σ_{t ∈ T'} (|N_t| - 1)`. -/
def numRows (T' : Finset V) : ℕ := ∑ t ∈ T', ((N G A t).card - 1)

/-- The terminal `t` is an edge of the pair graph `Π` joining the anchors `a` and `b`. -/
def PiEdge (t a b : V) : Prop := IsTerminal G A t ∧ a ≠ b ∧ N G A t = {a, b}

/-- The shift from the line of `u e` to the line of `u f` is `+60°` (modulo `180°`). -/
def IsPosShift (u : V → ℂ) (e f : V) : Prop := u f = ω * u e ∨ u f = -(ω * u e)

/-- A twin diamond `{u, v, y, z}` (Definition 3.13): `e = uy`, `e' = uz`, `f`, `f'` the two
`Π`-edges at `v` towards `y, z`, `{e, f}` and `{e', f'}` mates, `yz` an edge of `Π`, `uv` not. -/
structure IsTwinDiamond (u v y z e e' f f' : V) : Prop where
  anchors : u ∈ A ∧ v ∈ A ∧ y ∈ A ∧ z ∈ A
  distinct : u ≠ v ∧ u ≠ y ∧ u ≠ z ∧ v ≠ y ∧ v ≠ z ∧ y ≠ z
  he : PiEdge G A e u y
  he' : PiEdge G A e' u z
  hff' : (PiEdge G A f v y ∧ PiEdge G A f' v z) ∨ (PiEdge G A f v z ∧ PiEdge G A f' v y)
  mates : AreMates G A e f ∧ AreMates G A e' f'
  hyz : ∃ t, PiEdge G A t y z
  huv : ¬ ∃ t, PiEdge G A t u v

namespace HexWalk

variable {G A}

/-- Compatible walks (Definition 3.13): condition (3.2) and opposite shifts at every twin
diamond. -/
def Compatible (W : HexWalk G A) : Prop :=
  W.Nonparallel ∧ ∀ u v y z e e' f f', IsTwinDiamond G A u v y z e e' f f' →
    (IsPosShift W.u e f ↔ ¬ IsPosShift W.u e' f')

end HexWalk

end FaithfulUnitDistance
