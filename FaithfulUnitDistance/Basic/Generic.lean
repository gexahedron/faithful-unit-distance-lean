module

public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Dimension.Free

@[expose] public section

/-!
# Generic parameters

The parameters of the configurations in the paper (phases, directions, shapes) range over a torus.
We lift the torus to `ι → ℝ`. A property holds *for generic parameters* if it holds outside the
zero set of a real-analytic function that is not identically zero; this is the paper's "outside a
proper real-analytic subset". The paper's "almost every" arguments are replaced by genericity:
analytic zero sets that are not everything are nowhere dense.

Lean route. The key fact is `exists_ne_zero_of_isOpen`: by the identity theorem
(`AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero`) on the connected space `ι → ℝ`,
an analytic function that is not identically zero is non-zero somewhere in every non-empty open
set. Products of such functions are again of this kind, which gives `and` and `finset_forall`.
The paper's use of Fubini's theorem is replaced by `slice`: restricting a function that is non-zero
at `(x₀, y₀)` to the slice `y = y₀` gives the analytic function in `x`, and to the slice through a
point `x` with `f (x, y₀) ≠ 0` gives the analytic function in `y`. Linear independence
(`generic_linearIndependent`) is detected by the Gram determinant of the coordinate vectors in a
basis.
-/

namespace FaithfulUnitDistance

open Filter Topology

variable {ι : Type*} [Fintype ι]

/-- `P` holds for generic parameters: there is a real-analytic function on `ι → ℝ`, not
identically zero, outside whose zero set `P` holds. -/
def Generic (P : (ι → ℝ) → Prop) : Prop :=
  ∃ f : (ι → ℝ) → ℝ, AnalyticOnNhd ℝ f Set.univ ∧ (∃ x, f x ≠ 0) ∧ ∀ x, f x ≠ 0 → P x

/-- An analytic function on `ι → ℝ` that is not identically zero is non-zero somewhere in every
non-empty open set (identity theorem). -/
theorem exists_ne_zero_of_isOpen {f : (ι → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ)
    (hne : ∃ x, f x ≠ 0) {U : Set (ι → ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) :
    ∃ x ∈ U, f x ≠ 0 := by
  by_contra! h
  obtain ⟨z, hz⟩ := hUne
  have hz0 : f =ᶠ[𝓝 z] 0 := Filter.eventually_of_mem (hU.mem_nhds hz) (fun x hx => h x hx)
  have := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ z) hz0
  obtain ⟨x, hx⟩ := hne
  exact hx (this (Set.mem_univ x))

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
  obtain ⟨f, hf, ⟨x₀, hx₀⟩, hfP⟩ := hP
  obtain ⟨g, hg, hgne, hgQ⟩ := hQ
  refine ⟨fun x => f x * g x, fun x _ => (hf x trivial).mul (hg x trivial), ?_, ?_⟩
  · have hU : IsOpen {x | f x ≠ 0} := isOpen_ne_fun hf.continuous continuous_const
    obtain ⟨x, hx, hgx⟩ := exists_ne_zero_of_isOpen hg hgne hU ⟨x₀, hx₀⟩
    exact ⟨x, mul_ne_zero hx hgx⟩
  · intro x hx
    exact ⟨hfP x (left_ne_zero_of_mul hx), hgQ x (right_ne_zero_of_mul hx)⟩

/-- Generic sets are dense. -/
theorem dense (h : Generic P) : Dense {x | P x} := by
  obtain ⟨f, hf, hne, hP⟩ := h
  rw [dense_iff_inter_open]
  intro U hU hUne
  obtain ⟨x, hx, hfx⟩ := exists_ne_zero_of_isOpen hf hne hU hUne
  exact ⟨x, hx, hP x hfx⟩

theorem nonempty (h : Generic P) : ∃ x, P x := by
  obtain ⟨f, -, ⟨x, hx⟩, hP⟩ := h
  exact ⟨x, hP x hx⟩

/-- Finite conjunctions. -/
theorem finset_forall {κ : Type*} (s : Finset κ) {R : κ → (ι → ℝ) → Prop}
    (h : ∀ k ∈ s, Generic (R k)) : Generic (fun x => ∀ k ∈ s, R k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact of_forall (fun x k hk => absurd hk (Finset.notMem_empty k))
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun k hk => h k (Finset.mem_insert_of_mem hk))
    refine (h1.and h2).mono ?_
    intro x ⟨hx1, hx2⟩ k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · exact hx1
    · exact hx2 k hk

/-- The basic source of generic properties: an analytic function that is non-zero somewhere is
non-zero generically. -/
theorem of_analytic {f : (ι → ℝ) → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) (hne : ∃ x, f x ≠ 0) :
    Generic (fun x => f x ≠ 0) :=
  ⟨f, hf, hne, fun _ h => h⟩

/-- Slices: if `P` holds generically on a product, then for generic `x` it holds for generic `y`.
(The paper's use of Fubini's theorem.) -/
theorem slice {κ : Type*} [Fintype κ] {P : (ι ⊕ κ → ℝ) → Prop} (h : Generic P) :
    Generic (fun x : ι → ℝ => Generic (fun y : κ → ℝ => P (Sum.elim x y))) := by
  obtain ⟨f, hf, ⟨z₀, hz₀⟩, hP⟩ := h
  set x₀ : ι → ℝ := fun i => z₀ (Sum.inl i)
  set y₀ : κ → ℝ := fun k => z₀ (Sum.inr k)
  have hz : Sum.elim x₀ y₀ = z₀ := by
    funext j
    cases j <;> rfl
  have hx : ∀ y : κ → ℝ, ∀ x, AnalyticAt ℝ (fun x : ι → ℝ => Sum.elim x y) x := by
    intro y x
    refine AnalyticAt.pi (fun j => ?_)
    cases j with
    | inl i => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i).analyticAt x
    | inr k => exact analyticAt_const
  have hy : ∀ x : ι → ℝ, ∀ y, AnalyticAt ℝ (fun y : κ → ℝ => Sum.elim x y) y := by
    intro x y
    refine AnalyticAt.pi (fun j => ?_)
    cases j with
    | inl i => exact analyticAt_const
    | inr k => exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℝ) k).analyticAt y
  refine ⟨fun x => f (Sum.elim x y₀), fun x _ => (hf _ trivial).comp (hx y₀ x),
    ⟨x₀, by show f (Sum.elim x₀ y₀) ≠ 0; rwa [hz]⟩, fun x hfx => ?_⟩
  exact ⟨fun y => f (Sum.elim x y), fun y _ => (hf _ trivial).comp (hy x y), ⟨y₀, hfx⟩,
    fun y hy => hP _ hy⟩

end Generic

/-- Linear independence of an analytic family of vectors in a finite-dimensional space is generic
as soon as it holds at one point. -/
theorem generic_linearIndependent {n : Type*} [Fintype n] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (v : n → (ι → ℝ) → E)
    (hv : ∀ i, AnalyticOnNhd ℝ (v i) Set.univ) (x₀ : ι → ℝ)
    (h₀ : LinearIndependent ℝ (fun i => v i x₀)) :
    Generic (fun x => LinearIndependent ℝ (fun i => v i x)) := by
  classical
  open Matrix in
  -- coordinates in a basis
  let b := Module.finBasis ℝ E
  let c : E →L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    LinearMap.toContinuousLinearMap (b.equivFun : E →ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ))
  have hc : Function.Injective c := b.equivFun.injective
  -- the coordinate matrix and its Gram matrix
  let A : (ι → ℝ) → Matrix n (Fin (Module.finrank ℝ E)) ℝ := fun x i k => c (v i x) k
  let f : (ι → ℝ) → ℝ := fun x => (A x * (A x)ᵀ).det
  -- `Aᵀ *ᵥ g` is the coordinate vector of `∑ g i • v i x`
  have hAt : ∀ x (g : n → ℝ), (A x)ᵀ *ᵥ g = c (∑ i, g i • v i x) := by
    intro x g
    funext k
    simp only [Matrix.mulVec, dotProduct, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, A]
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)
  refine ⟨f, ?_, ⟨x₀, ?_⟩, fun x hx => ?_⟩
  · intro x _
    have hA : ∀ i k, AnalyticAt ℝ (fun x => A x i k) x := fun i k =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ E) => ℝ) k).comp
        c).analyticAt _ |>.comp (hv i x trivial)
    have hM : ∀ i j, AnalyticAt ℝ (fun x => (A x * (A x)ᵀ) i j) x := by
      intro i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact Finset.analyticAt_fun_sum _ (fun k _ => (hA i k).mul (hA j k))
    have : f = fun x => ∑ σ : Equiv.Perm n,
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, (A x * (A x)ᵀ) (σ i) i := by
      funext x
      simp only [f, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    rw [this]
    exact Finset.analyticAt_fun_sum _ (fun σ _ =>
      analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun i _ => hM (σ i) i)))
  · intro hdet
    obtain ⟨g, hg0, hg⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    have h1 : (A x₀)ᵀ *ᵥ g ⬝ᵥ (A x₀)ᵀ *ᵥ g = 0 := by
      have := congrArg (fun w => g ⬝ᵥ w) hg
      simp only [dotProduct_zero] at this
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose] at this
      exact this
    rw [dotProduct_self_eq_zero, hAt] at h1
    have h2 : ∑ i, g i • v i x₀ = 0 := hc (by rw [h1, map_zero])
    exact hg0 (funext (Fintype.linearIndependent_iff.1 h₀ g h2))
  · show LinearIndependent ℝ (fun i => v i x)
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have : (A x * (A x)ᵀ) *ᵥ g = 0 := by
      rw [← Matrix.mulVec_mulVec, hAt, hg, map_zero, Matrix.mulVec_zero]
    exact fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hx this) i

end FaithfulUnitDistance
