module

public import FaithfulUnitDistance.Statement
public import Mathlib.Geometry.Euclidean.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Module

@[expose] public section

/-!
# The hypothesis on short cycles (remarks of Section 1 of the paper)

* Two points of the plane have at most two common neighbours at distance one
  (`common_unit_neighbours`), and these two are symmetric about the midpoint of the two points
  (`rhombus`): the four points form a rhombus.
* `K_{2,3}` and `K_4` have no unit-distance drawing (`not_unitDistance_completeBipartite`,
  `not_unitDistance_complete`).
* No Möbius ladder has a unit-distance drawing (`not_unitDistance_mobiusLadder`): the rhombus
  relations make all rungs translates of one vector, and the twisted quadrilateral reverses it.
  The Wagner graph `mobiusLadder 4` is cubic and triangle-free (`mobiusLadder_four_cubic`,
  `mobiusLadder_four_triangleFree`).
* The cube with one edge `xy` removed has a unit-distance drawing (`unitDistance_cubeMinusEdge`)
  but no faithful one (`not_faithful_cubeMinusEdge`): the four faces avoiding `xy` are rhombi in
  every injective drawing with unit edges, which forces `|p(x) - p(y)| = 1`.

## Deviations from the paper

The paper derives the absence of drawings of `K_4` and `K_{2,3}` from the fact that two points have
at most two common neighbours at distance one. That fact settles `K_{2,3}`; for `K_4` (in which
every two vertices have exactly two common neighbours) we use the rhombus relation instead, as in
the paper's argument for Möbius ladders (`K_4` is the Möbius ladder with two rungs).

The Möbius ladder with `k` rungs is indexed from `0`: the rungs are `a_i b_i`, `i < k`, the other
edges `a_i a_{i+1}`, `b_i b_{i+1}` for `i + 1 < k` and `a_{k-1} b_0`, `b_{k-1} a_0`. The statement
is for `k ≥ 2`; for `k = 1` the definition degenerates to a single edge.
-/

namespace FaithfulUnitDistance

open SimpleGraph

/-! ### Two unit circles -/

/-- Two points of the plane have at most two common neighbours at distance one. -/
theorem common_unit_neighbours {a b x y z : Plane} (hab : a ≠ b) (hxy : x ≠ y)
    (hxa : dist x a = 1) (hxb : dist x b = 1) (hya : dist y a = 1) (hyb : dist y b = 1)
    (hza : dist z a = 1) (hzb : dist z b = 1) : z = x ∨ z = y :=
  EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two finrank_euclideanSpace_fin hab hxy
    hxa hya hza hxb hyb hzb

/-- Real vector spaces have no `2`-torsion. -/
theorem eq_of_add_self_eq {u v : Plane} (h : u + u = v + v) : u = v := by
  have h2 : (2 : ℝ) • u = (2 : ℝ) • v := by rw [two_smul, two_smul, h]
  exact smul_right_injective Plane two_ne_zero h2

/-- The rhombus relation: if `x ≠ y` are both at distance one from `a ≠ b`, then
`x + y = a + b`. -/
theorem rhombus {a b x y : Plane} (hab : a ≠ b) (hxy : x ≠ y) (hxa : dist x a = 1)
    (hxb : dist x b = 1) (hya : dist y a = 1) (hyb : dist y b = 1) : x + y = a + b := by
  have hz : ∀ z : Plane, dist z a = 1 → dist z b = 1 →
      dist (a + b - z) a = 1 ∧ dist (a + b - z) b = 1 := by
    intro z hza hzb
    constructor
    · rw [dist_eq_norm, show a + b - z - a = b - z by abel, ← dist_eq_norm, _root_.dist_comm, hzb]
    · rw [dist_eq_norm, show a + b - z - b = a - z by abel, ← dist_eq_norm, _root_.dist_comm, hza]
  obtain ⟨h1, h2⟩ := hz x hxa hxb
  rcases common_unit_neighbours hab hxy hxa hxb hya hyb h1 h2 with h | h
  · obtain ⟨h3, h4⟩ := hz y hya hyb
    rcases common_unit_neighbours hab hxy hxa hxb hya hyb h3 h4 with h' | h'
    · rw [← h']
      abel
    · exfalso
      apply hxy
      have e1 : a + b = x + x := sub_eq_iff_eq_add.mp h
      have e2 : a + b = y + y := sub_eq_iff_eq_add.mp h'
      exact eq_of_add_self_eq (e1.symm.trans e2)
  · rw [← h]
    abel

/-! ### `K_{2,3}` and `K_4` -/

/-- `K_{2,3}` has no unit-distance drawing. -/
theorem not_unitDistance_completeBipartite :
    ¬ ∃ p, IsUnitDistanceDrawing (completeBipartiteGraph (Fin 2) (Fin 3)) p := by
  rintro ⟨p, hinj, hp⟩
  have d : ∀ (i : Fin 2) (j : Fin 3), dist (p (.inr j)) (p (.inl i)) = 1 := fun i j => by
    rw [_root_.dist_comm]
    exact hp _ _ (by simp)
  have hab : p (.inl 0) ≠ p (.inl 1) := fun h => by simpa using hinj h
  have hxy : p (.inr 0) ≠ p (.inr 1) := fun h => by simpa using hinj h
  rcases common_unit_neighbours hab hxy (d 0 0) (d 1 0) (d 0 1) (d 1 1) (d 0 2) (d 1 2) with h | h
  · simpa using hinj h
  · simpa using hinj h

/-- `K_4` has no unit-distance drawing. -/
theorem not_unitDistance_complete : ¬ ∃ p, IsUnitDistanceDrawing (⊤ : SimpleGraph (Fin 4)) p := by
  rintro ⟨p, hinj, hp⟩
  have d : ∀ i j : Fin 4, i ≠ j → dist (p i) (p j) = 1 := fun i j h =>
    hp i j ((SimpleGraph.top_adj i j).2 h)
  have ne : ∀ i j : Fin 4, i ≠ j → p i ≠ p j := fun i j h h' => h (hinj h')
  have e1 : p 2 + p 3 = p 0 + p 1 := rhombus (ne 0 1 (by decide)) (ne 2 3 (by decide))
    (d 2 0 (by decide)) (d 2 1 (by decide)) (d 3 0 (by decide)) (d 3 1 (by decide))
  have e2 : p 1 + p 3 = p 0 + p 2 := rhombus (ne 0 2 (by decide)) (ne 1 3 (by decide))
    (d 1 0 (by decide)) (d 1 2 (by decide)) (d 3 0 (by decide)) (d 3 2 (by decide))
  apply ne 1 2 (by decide)
  apply eq_of_add_self_eq
  linear_combination (norm := module) e2 - e1

/-! ### Möbius ladders -/

/-- The relation defining the Möbius ladder with `k` rungs on `Bool × Fin k`; `a_i` is
`(false, i)` and `b_i` is `(true, i)`. -/
abbrev mobiusRel (k : ℕ) (x y : Bool × Fin k) : Prop :=
  (x.2 = y.2 ∧ x.1 ≠ y.1) ∨ (x.1 = y.1 ∧ x.2.val + 1 = y.2.val) ∨
    (x.1 ≠ y.1 ∧ x.2.val + 1 = k ∧ y.2.val = 0)

/-- The Möbius ladder with `k` rungs `a_i b_i`, `i < k`, and the edges `a_i a_{i+1}`,
`b_i b_{i+1}` for `i + 1 < k` and `a_{k-1} b_0`, `b_{k-1} a_0`. -/
def mobiusLadder (k : ℕ) : SimpleGraph (Bool × Fin k) := SimpleGraph.fromRel (mobiusRel k)

instance (k : ℕ) : DecidableRel (mobiusLadder k).Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel (mobiusRel k)).Adj)

theorem mobiusLadder_rung {k : ℕ} (i : Fin k) : (mobiusLadder k).Adj (false, i) (true, i) := by
  rw [mobiusLadder, fromRel_adj]
  exact ⟨by simp, Or.inl (Or.inl ⟨rfl, by simp⟩)⟩

theorem mobiusLadder_step {k : ℕ} (s : Bool) {i j : Fin k} (h : i.val + 1 = j.val) :
    (mobiusLadder k).Adj (s, i) (s, j) := by
  rw [mobiusLadder, fromRel_adj]
  refine ⟨fun he => ?_, Or.inl (Or.inr (Or.inl ⟨rfl, h⟩))⟩
  simp [Fin.ext_iff] at he
  omega

theorem mobiusLadder_twist_ab {k : ℕ} {i j : Fin k} (hi : i.val + 1 = k) (hj : j.val = 0) :
    (mobiusLadder k).Adj (false, i) (true, j) := by
  rw [mobiusLadder, fromRel_adj]
  exact ⟨by simp, Or.inl (Or.inr (Or.inr ⟨by simp, hi, hj⟩))⟩

theorem mobiusLadder_twist_ba {k : ℕ} {i j : Fin k} (hi : i.val + 1 = k) (hj : j.val = 0) :
    (mobiusLadder k).Adj (true, i) (false, j) := by
  rw [mobiusLadder, fromRel_adj]
  exact ⟨by simp, Or.inl (Or.inr (Or.inr ⟨by simp, hi, hj⟩))⟩

/-- No Möbius ladder has a unit-distance drawing. -/
theorem not_unitDistance_mobiusLadder {k : ℕ} (hk : 2 ≤ k) :
    ¬ ∃ p, IsUnitDistanceDrawing (mobiusLadder k) p := by
  rintro ⟨p, hinj, d⟩
  have hab : ∀ i j : Fin k, p (false, i) ≠ p (true, j) := fun i j h => by
    simpa using hinj h
  -- the rhombus `a_i a_{i+1} b_{i+1} b_i`: consecutive rungs are translates
  have hstep : ∀ i j : Fin k, i.val + 1 = j.val →
      p (true, j) - p (false, j) = p (true, i) - p (false, i) := by
    intro i j hij
    have h : p (false, i) + p (true, j) = p (false, j) + p (true, i) :=
      rhombus (hab j i) (hab i j) (d _ _ (mobiusLadder_step false hij))
        (d _ _ (mobiusLadder_rung i))
        (by rw [_root_.dist_comm]; exact d _ _ (mobiusLadder_rung j))
        (by rw [_root_.dist_comm]; exact d _ _ (mobiusLadder_step true hij))
    linear_combination (norm := module) h
  obtain ⟨i0, hi0⟩ : ∃ i : Fin k, i.val = 0 := ⟨⟨0, by omega⟩, rfl⟩
  obtain ⟨il, hil⟩ : ∃ i : Fin k, i.val + 1 = k := ⟨⟨k - 1, by omega⟩, show k - 1 + 1 = k by omega⟩
  have hall : ∀ n (hn : n < k),
      p (true, ⟨n, hn⟩) - p (false, ⟨n, hn⟩) = p (true, i0) - p (false, i0) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have : (⟨0, hn⟩ : Fin k) = i0 := Fin.ext hi0.symm
      rw [this]
    | succ n ih =>
      intro hn
      rw [hstep ⟨n, by omega⟩ ⟨n + 1, hn⟩ rfl, ih (by omega)]
  have hl : p (true, il) - p (false, il) = p (true, i0) - p (false, i0) := hall il.1 il.2
  -- the twisted rhombus `a_{k-1} b_0 a_0 b_{k-1}` reverses the rung vector
  have hne : il ≠ i0 := fun h => by
    have := congrArg Fin.val h
    omega
  have h : p (false, il) + p (false, i0) = p (true, i0) + p (true, il) :=
    rhombus (fun h' => hne (by simpa using (hinj h').symm))
      (fun h' => hne (by simpa using hinj h'))
      (d _ _ (mobiusLadder_twist_ab hil hi0)) (d _ _ (mobiusLadder_rung il))
      (d _ _ (mobiusLadder_rung i0))
      (by rw [_root_.dist_comm]; exact d _ _ (mobiusLadder_twist_ba hil hi0))
  apply hab i0 i0
  apply eq_of_add_self_eq
  linear_combination (norm := module) h + hl

/-- The Wagner graph, the Möbius ladder on eight vertices, is cubic. -/
theorem mobiusLadder_four_cubic : ∀ v, (mobiusLadder 4).degree v = 3 := by
  intro v
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  revert v
  decide

/-- The Wagner graph has no triangle. -/
theorem mobiusLadder_four_triangleFree :
    ∀ a b c, (mobiusLadder 4).Adj a b → (mobiusLadder 4).Adj b c → ¬ (mobiusLadder 4).Adj c a := by
  decide

/-! ### The cube with one edge removed -/

/-- Two vertices of the cube `Bool × Bool × Bool` are adjacent when they differ in exactly one
coordinate. -/
abbrev cubeRel (u v : Bool × Bool × Bool) : Prop :=
  (u.1 ≠ v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 = v.2.2) ∨ (u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ u.2.2 = v.2.2) ∨
    (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2)

/-- The graph of the cube. -/
def cubeGraph : SimpleGraph (Bool × Bool × Bool) := SimpleGraph.fromRel cubeRel

instance : DecidableRel cubeGraph.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel cubeRel).Adj)

/-- The graph `Q`: the cube with the edge `xy` deleted, `x = (false, false, false)`,
`y = (true, false, false)`. -/
def cubeMinusEdge : SimpleGraph (Bool × Bool × Bool) :=
  cubeGraph.deleteEdges {s((false, false, false), (true, false, false))}

theorem cubeMinusEdge_adj (u v : Bool × Bool × Bool) :
    cubeMinusEdge.Adj u v ↔ cubeGraph.Adj u v ∧
      ¬ ((u = (false, false, false) ∧ v = (true, false, false)) ∨
        (u = (true, false, false) ∧ v = (false, false, false))) := by
  rw [cubeMinusEdge, deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]

instance : DecidableRel cubeMinusEdge.Adj := fun u v =>
  decidable_of_iff _ (cubeMinusEdge_adj u v).symm

/-- The drawing of the cube: the vertex `(b₁, b₂, b₃)` goes to `b₁ e₁ + b₂ e₂ + b₃ e₃` for the unit
vectors `e₁ = 1`, `e₂ = i`, `e₃ = (3 + 4i)/5`. -/
noncomputable def cubeVertex : Bool × Bool × Bool → ℂ
  | (b₁, b₂, b₃) => (if b₁ then 1 else 0) + (if b₂ then Complex.I else 0) +
      (if b₃ then (⟨3 / 5, 4 / 5⟩ : ℂ) else 0)

theorem norm_eq_one_of_re_im {z : ℂ} (h : z.re * z.re + z.im * z.im = 1) : ‖z‖ = 1 := by
  rw [Complex.norm_def, Complex.normSq_apply, h, Real.sqrt_one]

/-- `Q` has a unit-distance drawing (the cube has one: a projection of the unit cube). -/
theorem unitDistance_cubeMinusEdge :
    ∃ p, IsUnitDistanceDrawing cubeMinusEdge p := by
  refine ⟨fun u => Complex.orthonormalBasisOneI.repr (cubeVertex u), ?_, ?_⟩
  · intro u v h
    have h' := Complex.orthonormalBasisOneI.repr.injective h
    rcases u with ⟨_ | _, _ | _, _ | _⟩ <;> rcases v with ⟨_ | _, _ | _, _ | _⟩ <;>
      first
        | rfl
        | (exfalso; norm_num [cubeVertex, Complex.ext_iff] at h')
  · intro u v h
    show dist (Complex.orthonormalBasisOneI.repr (cubeVertex u))
      (Complex.orthonormalBasisOneI.repr (cubeVertex v)) = 1
    rw [LinearIsometryEquiv.dist_map, dist_eq_norm]
    rcases u with ⟨_ | _, _ | _, _ | _⟩ <;> rcases v with ⟨_ | _, _ | _, _ | _⟩ <;>
      first
        | (exfalso; revert h; decide)
        | (apply norm_eq_one_of_re_im; norm_num [cubeVertex])

/-- `Q` has no faithful unit-distance drawing. -/
theorem not_faithful_cubeMinusEdge : ¬ ∃ p, IsFaithfulDrawing cubeMinusEdge p := by
  rintro ⟨p, ⟨hinj, d⟩, hf⟩
  have ne : ∀ u v, u ≠ v → p u ≠ p v := fun u v h h' => h (hinj h')
  -- the four faces of the cube avoiding `xy`, as rhombi `a + c = b + d`
  have F1 : p (false, true, false) + p (true, true, true) =
      p (true, true, false) + p (false, true, true) :=
    rhombus (ne _ _ (by decide)) (ne _ _ (by decide)) (d _ _ (by decide)) (d _ _ (by decide))
      (d _ _ (by decide)) (d _ _ (by decide))
  have F2 : p (false, false, true) + p (true, true, true) =
      p (true, false, true) + p (false, true, true) :=
    rhombus (ne _ _ (by decide)) (ne _ _ (by decide)) (d _ _ (by decide)) (d _ _ (by decide))
      (d _ _ (by decide)) (d _ _ (by decide))
  have F3 : p (false, false, false) + p (false, true, true) =
      p (false, true, false) + p (false, false, true) :=
    rhombus (ne _ _ (by decide)) (ne _ _ (by decide)) (d _ _ (by decide)) (d _ _ (by decide))
      (d _ _ (by decide)) (d _ _ (by decide))
  have F4 : p (true, false, false) + p (true, true, true) =
      p (true, true, false) + p (true, false, true) :=
    rhombus (ne _ _ (by decide)) (ne _ _ (by decide)) (d _ _ (by decide)) (d _ _ (by decide))
      (d _ _ (by decide)) (d _ _ (by decide))
  have key : p (false, false, false) - p (true, false, false) =
      p (false, true, true) - p (true, true, true) := by
    linear_combination (norm := module) F1 + F2 + F3 - F4
  have h1 : dist (p (false, false, false)) (p (true, false, false)) = 1 := by
    rw [dist_eq_norm, key, ← dist_eq_norm]
    exact d _ _ (by decide)
  exact absurd (hf _ _ h1) (by decide)

end FaithfulUnitDistance
