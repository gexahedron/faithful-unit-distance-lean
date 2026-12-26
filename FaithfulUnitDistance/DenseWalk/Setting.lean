module

public import FaithfulUnitDistance.Collapsed.Locality
public import FaithfulUnitDistance.Basic.Chart

@[expose] public section

/-!
# The setting of Sections 6 and 7: a path component carrying the dense walk

Sections 6 and 7 of the paper study one path component `P = s₀ s₁ ⋯ sₘ` (`m ≥ 1`) of `G - A` at
the two-level configuration `p₀` of Section 5, and use Theorem 5.8 (`thm:chart-two-level`) only in
the form stated in the paragraph before Lemma 6.2 (lines 2221–2232 of the source). The structure
`DenseSetting G ι` records exactly that form, together with the combinatorial description of `P`.

* The parameters are `x : ι → ℝ` (the torus of Section 5 lifted to `ℝ^ι`); "for generic
  parameters" is `FaithfulUnitDistance.Generic`.
* `p0 x : V → ℂ` is the two-level configuration, `K x` the space `K°` of anchor velocities, `Ao`
  the set `A°` of anchors at the origin ("anchor" in Sections 6–7 means an element of `Ao`).
* `φ : ι` is the coordinate of the phase of `P`. The position of `s_l` is
  `rot (x φ) * (base * walkVec σ l)`, where `σ l = ε * denseSign m l` are the signs of the dense
  walk (Definition 6.1) or, for `ε = -1`, of its reflection.
* `a, a'` and `b, b'` are the anchor pairs of `s₀` and `sₘ`; `ancIn l` is the anchor `a_l` of the
  inner site `s_l`.

The analytic content of Theorem 5.8 enters through four fields:
* `regular` and `extend` — (C1): `p₀` is regular, and every `U ∈ K` extends to a flex in which the
  tangential velocity `Y₀` of `s₀` is arbitrary;
* `locality` — (C3) for loads `W_v = rot φ · w_v` with `w` independent of the parameters;
* `extend_load` — (C5), in the form used in the proof of Proposition 7.6 (lines 3072–3074): a load
  `ξ` supported on `A°` may be added to `U ∈ K` as soon as `p₀(t) · (ξ_y - ξ_z) = 0` for every
  `t ∈ T` and all `y, z ∈ N_t` (the corners, which are not in `A°`, carry `ξ = 0`).
The field `T_phase` says that the direction `u_t = p₀(t)` of an element `t ∈ T` outside `P` is a
unit vector rotated by a parameter different from the phase of `P` (the phase of the component of
`t`, or the direction `z_C` of the packet of `t`); it is used at the end of the proof of Lemma 6.8.

(C2) and (C4) are used in Sections 6–7 only for the anchors of a terminal of `P`; there they follow
from (C3) and Lemma 6.2 (see `DenseWalk.SpanCriterion`), so they are not fields.
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

/-- The rotation by the angle `θ`. -/
noncomputable def rot (θ : ℝ) : ℂ := Complex.exp (↑θ * Complex.I)

/-- The signs of the dense walk (Definition 6.1) on a path with `m` steps: `σ_l = 1` for all `l`
if `3 ∤ m`; `σ₀ = 1` and `σ_l = -1` for `l ≥ 1` if `3 ∣ m`. -/
noncomputable def denseSign (m l : ℕ) : ℝ := if 3 ∣ m then (if l = 0 then 1 else -1) else 1

/-- The hexagon walk with signs `σ` starting at `1`: `w₀ = 1` and `w_{l+1} = Rot(σ_l 60°) w_l`
(the signs are `±1`; any sign other than `1` counts as `-1`). -/
noncomputable def walkVec (σ : ℕ → ℝ) : ℕ → ℂ
  | 0 => 1
  | l + 1 => walkVec σ l * (if σ l = 1 then ω else conj ω)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The setting of Sections 6 and 7.** A path component `P = s₀ ⋯ sₘ`, `m ≥ 1`, of `G - A` that
carries the dense walk or its reflection, at the two-level configuration, with the properties of
Theorem 5.8 in the form in which Sections 6 and 7 use them (lines 2192–2232 of the source). -/
structure DenseSetting (G : SimpleGraph V) [DecidableRel G.Adj] (ι : Type*) [Fintype ι] where
  /-- The minimum set of anchors. -/
  A : Finset V
  cubic : IsCubicGirthFive G
  anchorSet : IsAnchorSet G A
  /-- The anchors at the origin, `A° = A ∖ A_C`. -/
  Ao : Finset V
  Ao_subset : Ao ⊆ A
  /-- The two-level configuration as a function of the parameters. -/
  p0 : (ι → ℝ) → V → ℂ
  /-- The space `K°` of anchor velocities. -/
  K : (ι → ℝ) → Submodule ℝ (V → ℂ)
  /-- The coordinate of the phase of `P`. -/
  φ : ι
  /-- `P` has the sites `s₀, …, sₘ`. -/
  m : ℕ
  one_le_m : 1 ≤ m
  /-- `ε = 1`: the dense walk; `ε = -1`: its reflection. -/
  ε : ℝ
  ε_cases : ε = 1 ∨ ε = -1
  /-- The direction of `s₀` at phase `0`. -/
  base : ℂ
  norm_base : ‖base‖ = 1
  /-- The sites of `P` (only `s l` with `l ≤ m` matter). -/
  s : ℕ → V
  s_injOn : ∀ l ≤ m, ∀ l' ≤ m, s l = s l' → l = l'
  s_adj : ∀ l < m, G.Adj (s l) (s (l + 1))
  /-- The anchor pair `{a, a'}` of `s₀`. -/
  a : V
  a' : V
  /-- The anchor pair `{b, b'}` of `sₘ`. -/
  b : V
  b' : V
  N_zero : N G A (s 0) = {a, a'}
  a_ne : a ≠ a'
  N_last : N G A (s m) = {b, b'}
  b_ne : b ≠ b'
  /-- The anchor `a_l` of an inner site `s_l`. -/
  ancIn : ℕ → V
  N_inner : ∀ l, 0 < l → l < m → N G A (s l) = {ancIn l}
  /-- No corner of a packet is adjacent to a site of `P`. -/
  N_subset : ∀ l ≤ m, N G A (s l) ⊆ Ao
  /-- All edges have length one, for all parameters. -/
  unit : ∀ x, p0 x ∈ unitSet G
  /-- The anchors in `A°` lie at the origin. -/
  Ao_zero : ∀ x, ∀ v ∈ Ao, p0 x v = 0
  /-- The positions of the sites of `P`. -/
  pos : ∀ x, ∀ l ≤ m, p0 x (s l) = rot (x φ) * (base * walkVec (fun k => ε * denseSign m k) l)
  /-- The direction of an element of `T` outside `P` is a unit vector rotated by a parameter that
  is not the phase of `P`. -/
  T_phase : ∀ t ∈ Tset G A, (∀ l ≤ m, s l ≠ t) →
    ∃ ψ : ι, ψ ≠ φ ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ x, p0 x t = rot (x ψ) * c
  /-- (C1): `p₀` is a regular point for generic parameters. -/
  regular : Generic (fun x => IsRegular G (p0 x))
  /-- (C1): every `U ∈ K` extends to a flex, with an arbitrary tangential velocity `Y₀` of `s₀`. -/
  extend : Generic (fun x => ∀ U ∈ K x, ∀ η : ℝ, ∃ q ∈ flexSpace G (p0 x),
    (∀ v ∈ Ao, q v = U v) ∧ ⟪Complex.I * p0 x (s 0), q (s 0)⟫_ℝ = η)
  /-- (C3) for loads `W_v = rot φ · w_v` with `w` independent of the parameters: if
  `w ∉ span(ρ₀, ρₘ)` (rows at phase `0`), then for generic parameters `W` does not vanish on `K`. -/
  locality : ∀ w : V → ℂ, (∀ v, v ∉ Ao → w v = 0) →
    w ∉ Submodule.span ℝ {termRow (base * walkVec (fun k => ε * denseSign m k) 0) a a',
      termRow (base * walkVec (fun k => ε * denseSign m k) m) b b'} →
    Generic (fun x => ¬ VanishesOn Ao (fun v => rot (x φ) * w v) (K x))
  /-- (C5), in the form used in Proposition 7.6. -/
  extend_load : Generic (fun x => ∀ U ∈ K x, ∀ ξ : V → ℂ, (∀ v, v ∉ Ao → ξ v = 0) →
    (∀ t ∈ Tset G A, ∀ y ∈ N G A t, ∀ z ∈ N G A t, ⟪p0 x t, ξ y - ξ z⟫_ℝ = 0) → U + ξ ∈ K x)

namespace DenseSetting

variable {G : SimpleGraph V} [DecidableRel G.Adj] {ι : Type*} [Fintype ι]
variable (S : DenseSetting G ι)

/-- The sign `σ_l` of the step from `s_l` to `s_{l+1}`. -/
noncomputable def σ (l : ℕ) : ℝ := S.ε * denseSign S.m l

/-- The direction `u_l` of `s_l` at phase `0`. -/
noncomputable def u0 (l : ℕ) : ℂ := S.base * walkVec S.σ l

/-- The direction (= position) `u_l` of `s_l` for the parameters `x`. -/
noncomputable def u (x : ι → ℝ) (l : ℕ) : ℂ := rot (x S.φ) * S.u0 l

/-- A load at phase `0`, rotated by the phase of `P`. -/
noncomputable def rotLoad (x : ι → ℝ) (w : V → ℂ) : V → ℂ := fun v => rot (x S.φ) * w v

/-- The terminal row `ρ₀ = u₀[a] - u₀[a']` at phase `0`. -/
noncomputable def row0 : V → ℂ := termRow (S.u0 0) S.a S.a'

/-- The terminal row `ρₘ = uₘ[b] - uₘ[b']` at phase `0`. -/
noncomputable def rowm : V → ℂ := termRow (S.u0 S.m) S.b S.b'

/-- `span(ρ₀, ρₘ)` at phase `0`. -/
noncomputable def rowSpan : Submodule ℝ (V → ℂ) := Submodule.span ℝ {S.row0, S.rowm}

/-- `A_P = {a, a', b, b'}`. -/
def AP : Finset V := {S.a, S.a', S.b, S.b'}

/-- The anchor `a_l` of the position `l`: `a₀ = a`, `aₘ = b`, and the anchor of `s_l` for
`0 < l < m`. -/
def anc (l : ℕ) : V := if l = 0 then S.a else if l = S.m then S.b else S.ancIn l

/-- The position `l` is occupied by `y`: `s_l y` is an edge to an anchor. -/
def Occupies (y : V) (l : ℕ) : Prop := l ≤ S.m ∧ y ∈ N G S.A (S.s l)

/-- `v` is a site of `P`. -/
def IsSite (v : V) : Prop := ∃ l ≤ S.m, S.s l = v

/-- An anchor is free if none of its neighbours is a terminal or an isolate. -/
def IsFree (y : V) : Prop := ∀ t, G.Adj y t → t ∉ Tset G S.A

/-- An anchor is saturated if all its neighbours are sites of `P`. -/
def IsSaturated (y : V) : Prop := ∀ v, G.Adj y v → S.IsSite v

/-- A position is own if its anchor belongs to `A_P`. -/
def IsOwn (l : ℕ) : Prop := S.anc l ∈ S.AP

/-- The extension property of (C1) at the parameters `x`. -/
def ExtendsAt (x : ι → ℝ) : Prop :=
  ∀ U ∈ S.K x, ∀ η : ℝ, ∃ q ∈ flexSpace G (S.p0 x),
    (∀ v ∈ S.Ao, q v = U v) ∧ ⟪Complex.I * S.p0 x (S.s 0), q (S.s 0)⟫_ℝ = η

/-- The extension property (C5) at the parameters `x`. -/
def LoadExtAt (x : ι → ℝ) : Prop :=
  ∀ U ∈ S.K x, ∀ ξ : V → ℂ, (∀ v, v ∉ S.Ao → ξ v = 0) →
    (∀ t ∈ Tset G S.A, ∀ y ∈ N G S.A t, ∀ z ∈ N G S.A t, ⟪S.p0 x t, ξ y - ξ z⟫_ℝ = 0) →
      U + ξ ∈ S.K x

theorem extendsAt_generic : Generic S.ExtendsAt := S.extend

theorem loadExtAt_generic : Generic S.LoadExtAt := S.extend_load

/-- `V_y`: the velocities `v` with `u_t · v = 0` for every `t ∈ T` adjacent to the anchor `y`
(Section 6.4). -/
def velSpace (x : ι → ℝ) (y : V) : Set ℂ :=
  {v | ∀ t ∈ Tset G S.A, G.Adj y t → ⟪S.p0 x t, v⟫_ℝ = 0}

/-- A motion of the anchor `y` with velocity `v` (Section 6.4): a flex whose anchor velocities are
`v` at `y` and `0` at the other anchors of `A°`. (The paper also requires `v ∈ V_y`, which is what
makes motions exist; see `exists_motion`.) -/
def IsMotion (x : ι → ℝ) (y : V) (v : ℂ) (q : V → ℂ) : Prop :=
  q ∈ flexSpace G (S.p0 x) ∧ q y = v ∧ ∀ z ∈ S.Ao, z ≠ y → q z = 0

/-! ### Coordinates of a velocity vector along `P` -/

/-- `X_l = u_l · q_{s_l}`. -/
noncomputable def X (x : ι → ℝ) (q : V → ℂ) (l : ℕ) : ℝ := ⟪S.u x l, q (S.s l)⟫_ℝ

/-- `Y_l = J u_l · q_{s_l}`. -/
noncomputable def Y (x : ι → ℝ) (q : V → ℂ) (l : ℕ) : ℝ := ⟪Complex.I * S.u x l, q (S.s l)⟫_ℝ

/-- `T_l = J u_l · U_{a_l}`. -/
noncomputable def T (x : ι → ℝ) (q : V → ℂ) (l : ℕ) : ℝ := ⟪Complex.I * S.u x l, q (S.anc l)⟫_ℝ

/-- `T₀' = J u₀ · U_{a'}`. -/
noncomputable def T0' (x : ι → ℝ) (q : V → ℂ) : ℝ := ⟪Complex.I * S.u x 0, q S.a'⟫_ℝ

/-- `Tₘ' = J uₘ · U_{b'}`. -/
noncomputable def Tm' (x : ι → ℝ) (q : V → ℂ) : ℝ := ⟪Complex.I * S.u x S.m, q S.b'⟫_ℝ

/-- The form `E_l = (u_l - u_{l+1}) · (q_{s_l} - q_{s_{l+1}})` of the path edge `s_l s_{l+1}`
(equation (27)). -/
noncomputable def E (x : ι → ℝ) (q : V → ℂ) (l : ℕ) : ℝ :=
  ⟪S.u x l - S.u x (l + 1), q (S.s l) - q (S.s (l + 1))⟫_ℝ

end DenseSetting

end FaithfulUnitDistance
