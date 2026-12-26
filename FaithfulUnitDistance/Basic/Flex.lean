module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

/-!
# Placements with unit edges and infinitesimal flexes (Section 2.2 of the paper)

Internally the plane is `ℂ` with the real scalar product `⟪z, w⟫_ℝ = Re (conj z * w)`; rotations
are multiplications by unit complex numbers and `J` (the rotation by `90°`) is multiplication by
`I`. The transfer to `EuclideanSpace ℝ (Fin 2)` is in `FaithfulUnitDistance.Basic.Plane`.

* `unitSet G` is `M_G`, the placements in which every edge has length one.
* `flexSpace G p` is the space of infinitesimal flexes at `p`.
* `rigidityMap G p` is half the differential of the squared-edge-length map at `p`.
* `IsRegular G p`: the rigidity map is surjective.
* `Separated G p₀ x y`: neither `|p x - p y|²` nor `|p x - p y|² - 1` vanishes on a
  neighbourhood of `p₀` in `M_G` (equivalent to the paper's definition by the identity theorem,
  since charts are connected neighbourhoods).
-/

namespace FaithfulUnitDistance

open SimpleGraph Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} (G : SimpleGraph V)

/-- `M_G`: placements in `ℂ` in which every edge has length one. -/
def unitSet : Set (V → ℂ) := {p | ∀ u v, G.Adj u v → ‖p u - p v‖ = 1}

/-- The linear form `q ↦ (p u - p v) · (q u - q v)` of the edge `uv`. -/
noncomputable def edgeRow (p : V → ℂ) (u v : V) : (V → ℂ) →ₗ[ℝ] ℝ where
  toFun q := ⟪p u - p v, q u - q v⟫_ℝ
  map_add' q q' := by
    simp only [Pi.add_apply]
    rw [add_sub_add_comm, inner_add_right]
  map_smul' c q := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    rw [← smul_sub, real_inner_smul_right]

/-- The space of infinitesimal flexes at `p`. -/
def flexSpace (p : V → ℂ) : Submodule ℝ (V → ℂ) where
  carrier := {q | ∀ u v, G.Adj u v → ⟪p u - p v, q u - q v⟫_ℝ = 0}
  add_mem' {q q'} hq hq' u v h := by
    have h1 := hq u v h
    have h2 := hq' u v h
    simp only [Pi.add_apply]
    rw [add_sub_add_comm, inner_add_right]
    linarith
  zero_mem' u v _ := by simp
  smul_mem' c q hq u v h := by
    simp only [Pi.smul_apply]
    rw [← smul_sub, real_inner_smul_right, hq u v h, mul_zero]

lemma edgeRow_symm (p : V → ℂ) (u v : V) (q : V → ℂ) :
    edgeRow p u v q = edgeRow p v u q := by
  simp only [edgeRow, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← neg_sub (p u), ← neg_sub (q u), inner_neg_neg]

/-- Half the differential of the squared-edge-length map: on the edge `uv` it is
`(p u - p v) · (q u - q v)`. -/
noncomputable def rigidityMap (p : V → ℂ) : (V → ℂ) →ₗ[ℝ] (G.edgeSet → ℝ) where
  toFun q e := Sym2.lift ⟨fun u v => edgeRow p u v q, fun u v => edgeRow_symm p u v q⟩ e.1
  map_add' q q' := by
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => simp [map_add]
  map_smul' c q := by
    funext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v => simp [map_smul]

/-- A placement is regular if the forms of the edges are linearly independent, that is, the
rigidity map is surjective. -/
def IsRegular (p : V → ℂ) : Prop := Function.Surjective (rigidityMap G p)

/-- A faithful unit-distance placement in `ℂ`. -/
def IsFaithfulC (p : V → ℂ) : Prop :=
  Function.Injective p ∧ ∀ u v, ‖p u - p v‖ = 1 ↔ G.Adj u v

/-- A pair `x, y` is separated at `p₀`: neither `|p x - p y| = 0` nor `|p x - p y| = 1` holds on a
neighbourhood of `p₀` in `M_G`. -/
def Separated (p₀ : V → ℂ) (x y : V) : Prop :=
  ¬ (∀ᶠ p in 𝓝[unitSet G] p₀, ‖p x - p y‖ = 0) ∧ ¬ (∀ᶠ p in 𝓝[unitSet G] p₀, ‖p x - p y‖ = 1)

end FaithfulUnitDistance
