module

public import FaithfulUnitDistance.DenseWalk.OneAnchor

@[expose] public section

/-!
# Moving two anchors (Section 6.5: Lemma 6.10)
-/

namespace FaithfulUnitDistance

namespace DenseSetting

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {ι : Type*} [Fintype ι] (S : DenseSetting G ι)

/-- Two sets of three integers interleave if `O'` is contained in none of the three sets
`{k | k < l₁ ∨ k > l₃}`, `{k | l₁ < k < l₂}`, `{k | l₂ < k < l₃}`, where `O = {l₁ < l₂ < l₃}`. -/
def Interleave (O O' : Finset ℕ) : Prop :=
  ∃ l₁ l₂ l₃, l₁ < l₂ ∧ l₂ < l₃ ∧ O = {l₁, l₂, l₃} ∧
    ¬ (∀ k ∈ O', k < l₁ ∨ l₃ < k) ∧ ¬ (∀ k ∈ O', l₁ < k ∧ k < l₂) ∧
    ¬ (∀ k ∈ O', l₂ < k ∧ k < l₃)

/-- Two sets of integers are adjacent if some element of one and some element of the other
differ by `1`. -/
def AreAdjacent (O O' : Finset ℕ) : Prop := ∃ r ∈ O, ∃ r' ∈ O', r = r' + 1 ∨ r' = r + 1

/-- **Lemma 6.10**, first assertion: if the forward triples `O`, `O'` of two anchors `y ≠ y'`
outside `A_P` interleave or are adjacent, then for generic parameters `Φ_ij` is non-zero for some
flex moving only `y` and `y'`. -/
theorem twoAnchors_nonzero {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y y' : V}
    (hne : y ≠ y') (hy : y ∉ S.AP) (hy' : y' ∉ S.AP)
    (hO : S.FormsTriple (S.occIn (S.partSet i j) y) (S.pairSign i j))
    (hO' : S.FormsTriple (S.occIn (S.partSet i j) y') (S.pairSign i j))
    (hc : S.IsCoincident i j →
      i ∉ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y' ∧
        j ∉ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y')
    (hu : S.IsUnitPair i j →
      ¬ (i ∈ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y' ∧
        j ∈ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y'))
    (hIA : Interleave (S.occIn (S.partSet i j) y) (S.occIn (S.partSet i j) y') ∨
      AreAdjacent (S.occIn (S.partSet i j) y) (S.occIn (S.partSet i j) y')) :
    Generic (fun x => ∃ q ∈ flexSpace G (S.p0 x), S.Phi i j α β x q ≠ 0 ∧
      ∀ z ∈ S.Ao, z ≠ y → z ≠ y' → q z = 0) := by
  sorry

/-- **Lemma 6.10**, second assertion: if they neither interleave nor are adjacent, then
`Φ_ij(q) = 0` for every flex `q` with `U_z = 0` for all anchors `z ≠ y, y'`. -/
theorem twoAnchors_zero {i j : ℕ} {α β : ℝ} (h : S.DegenPair i j α β) {y y' : V}
    (hne : y ≠ y') (hy : y ∉ S.AP) (hy' : y' ∉ S.AP)
    (hO : S.FormsTriple (S.occIn (S.partSet i j) y) (S.pairSign i j))
    (hO' : S.FormsTriple (S.occIn (S.partSet i j) y') (S.pairSign i j))
    (hc : S.IsCoincident i j →
      i ∉ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y' ∧
        j ∉ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y')
    (hu : S.IsUnitPair i j →
      ¬ (i ∈ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y' ∧
        j ∈ S.occIn (S.partSet i j) y ∪ S.occIn (S.partSet i j) y'))
    (hn : ¬ Interleave (S.occIn (S.partSet i j) y) (S.occIn (S.partSet i j) y') ∧
      ¬ AreAdjacent (S.occIn (S.partSet i j) y) (S.occIn (S.partSet i j) y'))
    (x : ι → ℝ) {q : V → ℂ} (hq : q ∈ flexSpace G (S.p0 x))
    (hrest : ∀ z ∈ S.Ao, z ≠ y → z ≠ y' → q z = 0) : S.Phi i j α β x q = 0 := by
  sorry

end DenseSetting

end FaithfulUnitDistance
