module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

/-!
# Generic parameters

The parameters of the configurations in the paper (phases, directions, shapes) range over a torus.
We lift the torus to `ι → ℝ`. A property holds *for generic parameters* if it holds outside the
zero set of a real-analytic function that is not identically zero; this is the paper's "outside a
proper real-analytic subset". The paper's "almost every" arguments are replaced by genericity:
analytic zero sets that are not everything are nowhere dense.
-/

namespace FaithfulUnitDistance

open Filter Topology

variable {ι : Type*} [Fintype ι]

/-- `P` holds for generic parameters: there is a real-analytic function on `ι → ℝ`, not
identically zero, outside whose zero set `P` holds. -/
def Generic (P : (ι → ℝ) → Prop) : Prop :=
  ∃ f : (ι → ℝ) → ℝ, AnalyticOnNhd ℝ f Set.univ ∧ (∃ x, f x ≠ 0) ∧ ∀ x, f x ≠ 0 → P x

namespace Generic

variable {P Q : (ι → ℝ) → Prop}

theorem mono (h : Generic P) (hPQ : ∀ x, P x → Q x) : Generic Q := by
  obtain ⟨f, hf, hne, hP⟩ := h
  exact ⟨f, hf, hne, fun x hx => hPQ x (hP x hx)⟩

theorem of_forall (h : ∀ x, P x) : Generic P :=
  ⟨fun _ => 1, analyticOnNhd_const, ⟨0, one_ne_zero⟩, fun x _ => h x⟩

/-- A finite intersection of generic sets is generic (analytic functions on a connected space
that are not identically zero form a multiplicatively closed set). -/
theorem and (hP : Generic P) (hQ : Generic Q) : Generic (fun x => P x ∧ Q x) := by
  sorry

/-- Generic sets are dense. -/
theorem dense (h : Generic P) : Dense {x | P x} := by
  sorry

theorem nonempty (h : Generic P) : ∃ x, P x := by
  sorry

/-- Finite conjunctions. -/
theorem finset_forall {κ : Type*} (s : Finset κ) {R : κ → (ι → ℝ) → Prop}
    (h : ∀ k ∈ s, Generic (R k)) : Generic (fun x => ∀ k ∈ s, R k x) := by
  sorry

/-- The basic source of generic properties: an analytic function that is non-zero somewhere is
non-zero generically. -/
theorem of_analytic {f : (ι → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) (hne : ∃ x, f x ≠ 0) :
    Generic (fun x => f x ≠ 0) :=
  ⟨f, hf, hne, fun _ h => h⟩

/-- Slices: if `P` holds generically on a product, then for generic `x` it holds for generic `y`.
(The paper's use of Fubini's theorem.) -/
theorem slice {κ : Type*} [Fintype κ] {P : (ι ⊕ κ → ℝ) → Prop} (h : Generic P) :
    Generic (fun x : ι → ℝ => Generic (fun y : κ → ℝ => P (Sum.elim x y))) := by
  sorry

end Generic

/-- Linear independence of an analytic family of vectors in a finite-dimensional space is generic
as soon as it holds at one point. -/
theorem generic_linearIndependent {n : Type*} [Fintype n] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (v : n → (ι → ℝ) → E)
    (hv : ∀ i, AnalyticOnNhd ℝ (v i) Set.univ) (x₀ : ι → ℝ)
    (h₀ : LinearIndependent ℝ (fun i => v i x₀)) :
    Generic (fun x => LinearIndependent ℝ (fun i => v i x)) := by
  sorry

end FaithfulUnitDistance
