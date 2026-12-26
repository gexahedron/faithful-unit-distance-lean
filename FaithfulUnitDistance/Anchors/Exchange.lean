module

public import FaithfulUnitDistance.Anchors.Basic

@[expose] public section

/-!
# Exchange, locks and propagation (Lemmas 3.2–3.4 of the paper)
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- **Lemma 3.2 (exchange).** Let `t ∈ T`. Suppose that all anchors in `N_t` are rigid, or that
`t` is an isolate, two anchors in `N_t` are rigid and the third is adjacent to exactly one inner
site. Then there are `k ≥ 1` (written `k + 1`), distinct rigid anchors `x i ∈ N_t` and path
components with terminals `y i`, `z i` (mates) such that `y i` is adjacent to `x i`, `z i` is
adjacent to `x (i + 1)`, the components are distinct and do not contain `t`. -/
theorem exchange (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {t : V} (ht : InT G A t)
    (hrig : (∀ a ∈ N G A t, IsRigid G A a) ∨
      (IsIsolate G A t ∧ ∃ r ∈ N G A t, (∀ a ∈ N G A t, a ≠ r → IsRigid G A a) ∧
        ((G.neighborFinset r).filter (IsInner G A)).card = 1)) :
    ∃ k : ℕ, ∃ x y z : Fin (k + 1) → V,
      Function.Injective x ∧ (∀ i, x i ∈ N G A t ∧ IsRigid G A (x i)) ∧
      (∀ i, AreMates G A (y i) (z i) ∧ G.Adj (x i) (y i) ∧ G.Adj (x (i + 1)) (z i)) ∧
      Function.Injective (fun i => comp G A (y i)) ∧ (∀ i, comp G A (y i) ≠ comp G A t) := by
  sorry

/-- **Lemma 3.2**, last sentence: the two neighbours other than `t` of each `x i` are
terminals. -/
theorem exchange_terminal (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {t : V}
    (ht : InT G A t)
    (hrig : (∀ a ∈ N G A t, IsRigid G A a) ∨
      (IsIsolate G A t ∧ ∃ r ∈ N G A t, (∀ a ∈ N G A t, a ≠ r → IsRigid G A a) ∧
        ((G.neighborFinset r).filter (IsInner G A)).card = 1))
    {k : ℕ} {x y z : Fin (k + 1) → V}
    (hx : Function.Injective x) (hxN : ∀ i, x i ∈ N G A t ∧ IsRigid G A (x i))
    (hyz : ∀ i, AreMates G A (y i) (z i) ∧ G.Adj (x i) (y i) ∧ G.Adj (x (i + 1)) (z i))
    (hP : Function.Injective (fun i => comp G A (y i))) (ht' : ∀ i, comp G A (y i) ≠ comp G A t)
    (i : Fin (k + 1)) {w : V} (hw : G.Adj (x i) w) (hwt : w ≠ t) : IsTerminal G A w := by
  sorry

/-- **Lemma 3.3 (a)**. -/
theorem locks_a (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {t x y : V}
    (ht : IsTerminal G A t) (hxy : x ≠ y) (hN : N G A t = {x, y}) (hx : IsRigid G A x)
    (hy : IsRigid G A y) :
    (IsEntry G A x t ∨ IsEntry G A y t) ∨
      ((∀ w, G.Adj x w → IsTerminal G A w) ∧ (∀ w, G.Adj y w → IsTerminal G A w) ∧
        (∀ w, G.Adj x w → w ≠ t → ∃ w', G.Adj y w' ∧ w' ≠ t ∧ AreMates G A w w') ∧
        (∀ w', G.Adj y w' → w' ≠ t → ∃ w, G.Adj x w ∧ w ≠ t ∧ AreMates G A w w') ∧
        ¬ IsRelay G A x ∧ ¬ IsRelay G A y) := by
  sorry

/-- **Lemma 3.3 (b)**. -/
theorem locks_b (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {t x y : V}
    (ht : IsTerminal G A t) (hxy : x ≠ y) (hN : N G A t = {x, y}) (hx : IsRigid G A x)
    (hy : IsRigid G A y)
    (h : (∃ w, G.Adj x w ∧ IsIsolate G A w) ∨ (IsRelay G A x ∧ IsOutgoing G A x t)) :
    IsEntry G A y t := by
  sorry

/-- **Lemma 3.3 (c)**. -/
theorem locks_c (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {t r : V}
    (ht : IsIsolate G A t) (hr : r ∈ N G A t) (hrig : ∀ a ∈ N G A t, a ≠ r → IsRigid G A a)
    (hinner : ((G.neighborFinset r).filter (IsInner G A)).card ≤ 1) :
    ∃ v ∈ N G A t, IsSource G A v := by
  sorry

/-- The set `R` of Lemma 3.4: the smallest set containing `R₀` such that, if `v ∈ R`, `t` is
outgoing at `v`, `N_t = {v, w}`, `w` is rigid and `(t, v), (t, w)` are active, then `w ∈ R`. -/
inductive PropReach (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V)
    (I : V → V → Prop) (R₀ : Set V) : V → Prop
  | base {v : V} : v ∈ R₀ → PropReach G A I R₀ v
  | step {v t w : V} : PropReach G A I R₀ v → IsOutgoing G A v t → w ∈ N G A t → w ≠ v →
      IsRigid G A w → I t v → I t w → PropReach G A I R₀ w

/-- A stop of Lemma 3.4: a pair `(t, v)` with `v ∈ R`, `t` outgoing at `v`, such that, with
`N_t = {v, w}`, the anchor `w` is not rigid or one of `(t, v)`, `(t, w)` is not active. -/
def IsStop (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) (I : V → V → Prop)
    (R₀ : Set V) (t v : V) : Prop :=
  PropReach G A I R₀ v ∧ IsOutgoing G A v t ∧
    ∃ w ∈ N G A t, w ≠ v ∧ (¬ IsRigid G A w ∨ ¬ I t v ∨ ¬ I t w)

/-- **Lemma 3.4 (propagation)**, first part: all elements of `R` are sources or relays. -/
theorem propagation_mem (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (I : V → V → Prop)
    {R₀ : Set V} (hR₀ : ∀ v ∈ R₀, IsSource G A v ∨ IsRelay G A v) {v : V}
    (hv : PropReach G A I R₀ v) : IsSource G A v ∨ IsRelay G A v := by
  sorry

/-- **Lemma 3.4 (propagation)**: the number of stops is at least `|R|`. -/
theorem propagation_card (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (I : V → V → Prop)
    {R₀ : Set V} (hR₀ : ∀ v ∈ R₀, IsSource G A v ∨ IsRelay G A v) :
    {v | PropReach G A I R₀ v}.ncard ≤ {p : V × V | IsStop G A I R₀ p.1 p.2}.ncard := by
  sorry

/-- **Lemma 3.4 (propagation)**: if `R₀` consists of sources, the number of stops is exactly
`|R| + |R₀|`. -/
theorem propagation_card_sources (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (I : V → V → Prop) {R₀ : Set V} (hR₀ : ∀ v ∈ R₀, IsSource G A v) :
    {p : V × V | IsStop G A I R₀ p.1 p.2}.ncard = {v | PropReach G A I R₀ v}.ncard + R₀.ncard := by
  sorry

end FaithfulUnitDistance
