module

public import FaithfulUnitDistance.DenseWalk.Setting

@[expose] public section

/-!
# The dense walk and the path `P` (Definition 6.1, (23), (24), (39), Section 7.1)

Facts about the walk, about the anchors of `P` (girth conditions), about flexes along `P`
(equations (5), (6) and (27) restricted to `P`) and the existence of motions (Section 6.4).
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

instance : DecidablePred S.IsOwn := fun l => inferInstanceAs (Decidable (S.anc l ∈ S.AP))

/-! ### The walk -/

theorem σ_cases (l : ℕ) : S.σ l = 1 ∨ S.σ l = -1 := by
  sorry

theorem u0_zero : S.u0 0 = S.base := by
  sorry

theorem u0_succ (l : ℕ) : S.u0 (l + 1) = S.u0 l * (if S.σ l = 1 then ω else conj ω) := by
  sorry

theorem norm_u0 (l : ℕ) : ‖S.u0 l‖ = 1 := by
  sorry

theorem norm_u (x : ι → ℝ) (l : ℕ) : ‖S.u x l‖ = 1 := by
  sorry

theorem p0_s (x : ι → ℝ) {l : ℕ} (hl : l ≤ S.m) : S.p0 x (S.s l) = S.u x l := by
  sorry

/-- The total rotation from `u₀` to `uₘ` (after Definition 6.1): `m · 60°` if `3 ∤ m` and
`(2 - m) · 60°` if `3 ∣ m`, in the orientation of the dense walk. -/
theorem u0_last : S.u0 S.m =
    rot (S.ε * ((if 3 ∣ S.m then 2 - (S.m : ℝ) else (S.m : ℝ)) * (Real.pi / 3))) * S.u0 0 := by
  sorry

/-- **(23)** `u₀` and `uₘ` are linearly independent. -/
theorem terminals_linIndep {α β : ℝ} (h : α • S.u0 0 + β • S.u0 S.m = 0) : α = 0 ∧ β = 0 := by
  sorry

/-! ### The path and its anchors -/

theorem s_not_mem {l : ℕ} (hl : l ≤ S.m) : S.s l ∉ S.A := by
  sorry

theorem anc_mem_N {l : ℕ} (hl : l ≤ S.m) : S.anc l ∈ N G S.A (S.s l) := by
  sorry

theorem anc_mem_Ao {l : ℕ} (hl : l ≤ S.m) : S.anc l ∈ S.Ao := by
  sorry

theorem occupies_iff_anc {y : V} {l : ℕ} (h0 : 0 < l) (hm : l < S.m) :
    S.Occupies y l ↔ y = S.anc l := by
  sorry

theorem occupies_zero_iff {y : V} : S.Occupies y 0 ↔ y = S.a ∨ y = S.a' := by
  sorry

theorem occupies_last_iff {y : V} : S.Occupies y S.m ↔ y = S.b ∨ y = S.b' := by
  sorry

/-- The neighbours of a site of `P`: its anchors and its neighbours on `P`. -/
theorem adj_s_iff {l : ℕ} (hl : l ≤ S.m) {v : V} :
    G.Adj (S.s l) v ↔
      v ∈ N G S.A (S.s l) ∨ (0 < l ∧ v = S.s (l - 1)) ∨ (l < S.m ∧ v = S.s (l + 1)) := by
  sorry

/-- The only elements of `T` among the sites of `P` are its terminals. -/
theorem s_mem_Tset_iff {l : ℕ} (hl : l ≤ S.m) : S.s l ∈ Tset G S.A ↔ l = 0 ∨ l = S.m := by
  sorry

/-- The anchor pairs of `s₀` and `sₘ` share at most one anchor (no `4`-cycle). -/
theorem card_pairs_inter_le : (({S.a, S.a'} : Finset V) ∩ {S.b, S.b'}).card ≤ 1 := by
  sorry

/-- For `m = 1` the anchor pairs are disjoint (no triangle). -/
theorem pairs_disjoint_of_m_eq_one (h : S.m = 1) :
    Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'} := by
  sorry

theorem three_le_card_AP : 3 ≤ S.AP.card := by
  sorry

/-- **(24)** Two positions occupied by the same anchor differ by at least three. -/
theorem gap_three {y : V} {l l' : ℕ} (h : S.Occupies y l) (h' : S.Occupies y l') (hll' : l < l') :
    l + 3 ≤ l' := by
  sorry

/-- An anchor occupying three positions of `P`, none of them `0` or `m`, is free. -/
theorem isFree_of_three {y : V} {l₁ l₂ l₃ : ℕ} (h12 : l₁ < l₂) (h23 : l₂ < l₃) (h1 : 0 < l₁)
    (h3 : l₃ < S.m) (o1 : S.Occupies y l₁) (o2 : S.Occupies y l₂) (o3 : S.Occupies y l₃) :
    S.IsFree y := by
  sorry

/-- **(39)** `a₁, a₂ ∉ {a, a'}` whenever these positions are inner. -/
theorem near_zero {l : ℕ} (hl : l = 1 ∨ l = 2) (hlm : l < S.m) :
    S.anc l ≠ S.a ∧ S.anc l ≠ S.a' := by
  sorry

/-- **(39)** `a_{m-1}, a_{m-2} ∉ {b, b'}` whenever these positions are inner. -/
theorem near_last {l : ℕ} (hl : l + 1 = S.m ∨ l + 2 = S.m) (h0 : 0 < l) :
    S.anc l ≠ S.b ∧ S.anc l ≠ S.b' := by
  sorry

/-- Section 7.1: at most eight inner positions are own. -/
theorem card_own_inner_le : ((Ioo 0 S.m).filter S.IsOwn).card ≤ 8 := by
  sorry

/-- Section 7.1: if the anchor pairs have a common anchor, at most five inner positions are own
(the common anchor occupies at most one inner position). -/
theorem card_own_inner_le_of_common (h : ¬ Disjoint ({S.a, S.a'} : Finset V) {S.b, S.b'}) :
    ((Ioo 0 S.m).filter S.IsOwn).card ≤ 5 := by
  sorry

/-! ### Flexes along `P` -/

/-- **(27)** for every velocity vector `q`. -/
theorem E_eq (x : ι → ℝ) (q : V → ℂ) (l : ℕ) :
    S.E x q l = (S.X x q l + S.X x q (l + 1)) / 2 -
      Real.sqrt 3 / 2 * S.σ l * (S.Y x q l - S.Y x q (l + 1)) := by
  sorry

/-- **(5)** along `P` (Lemma 5.2 (i)): `X_l = u_l · U_y` for every anchor `y` of `s_l`. -/
theorem flex_spoke (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {l : ℕ}
    (hl : l ≤ S.m) {y : V} (hy : y ∈ N G S.A (S.s l)) : S.X x q l = ⟪S.u x l, q y⟫_ℝ := by
  sorry

/-- **(6)** along `P` (Lemma 5.2 (i)). -/
theorem flex_path (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) {l : ℕ}
    (hl : l < S.m) :
    S.X x q l + S.X x q (l + 1) = S.σ l * Real.sqrt 3 * (S.Y x q l - S.Y x q (l + 1)) := by
  sorry

/-- The rows `ρ₀`, `ρₘ` vanish on the anchor velocities of every flex. -/
theorem pairing_row0_flex (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x)) :
    pairing S.Ao (S.rotLoad x S.row0) q = 0 ∧ pairing S.Ao (S.rotLoad x S.rowm) q = 0 := by
  sorry

/-! ### Motions (Section 6.4) -/

/-- The velocity of a free anchor is arbitrary. -/
theorem velSpace_eq_univ_of_isFree (x : ι → ℝ) {y : V} (hy : S.IsFree y) :
    S.velSpace x y = Set.univ := by
  sorry

/-- Motions exist (by (C5) and (C1)), with an arbitrary value of `Y₀`. -/
theorem exists_motion {x : ι → ℝ} (hx : S.ExtendsAt x) (hx' : S.LoadExtAt x) {y : V}
    (hy : y ∈ S.Ao) {v : ℂ} (hv : v ∈ S.velSpace x y) (η : ℝ) :
    ∃ q, S.IsMotion x y v q ∧ S.Y x q 0 = η := by
  sorry

/-- Two free anchors can be moved independently (used in Lemma 6.10). -/
theorem exists_motion_two {x : ι → ℝ} (hx : S.ExtendsAt x) (hx' : S.LoadExtAt x) {y y' : V}
    (hy : y ∈ S.Ao) (hy' : y' ∈ S.Ao) (hyy' : y ≠ y') (hfy : S.IsFree y) (hfy' : S.IsFree y')
    (v v' : ℂ) (η : ℝ) :
    ∃ q ∈ flexSpace G (S.p0 x), q y = v ∧ q y' = v' ∧
      (∀ z ∈ S.Ao, z ≠ y → z ≠ y' → q z = 0) ∧ S.Y x q 0 = η := by
  sorry

end DenseSetting

end FaithfulUnitDistance
