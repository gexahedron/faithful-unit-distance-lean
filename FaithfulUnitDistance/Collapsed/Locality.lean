module

public import FaithfulUnitDistance.Collapsed.Outsider

@[expose] public section

/-!
# Locality (Lemmas 3.14–3.17 and Theorem 3.18 of the paper)
-/

namespace FaithfulUnitDistance

open SimpleGraph Complex
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- The terminal row `u[a] - u[a']`. -/
noncomputable def termRow (u : ℂ) (a a' : V) : V → ℂ := single a u - single a' u

/-- **Lemma 3.14.** Every choice of walks satisfying (3.2) becomes compatible after some walks
are reflected. -/
theorem exists_compatible_reflect (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (W : HexWalk G A) (hW : W.Nonparallel) : ∃ r, (W.reflect r).Compatible := by
  sorry

/-- **Theorem 3.18 (a)**, first assertion. The load `L φ_P θ` depends analytically on the phase
`φ_P` of the path component `P` with terminals `s₀, sₘ` and on parameters `θ ∈ ℝ^κ`. -/
theorem locality_a (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Compatible) {T' : Finset V} (hT' : T' ⊆ Tset G A) (hcl : ClosedUnderMates G A T')
    (hnp : ∀ Q, IsPacket G A Q → ¬ ContainsPacket G T' Q) {s₀ sₘ a a' b b' : V}
    (hm : AreMates G A s₀ sₘ) (ha : PiEdge G A s₀ a a') (hb : PiEdge G A sₘ b b')
    (hs₀ : s₀ ∈ T') (hsₘ : sₘ ∈ T') {κ : Type} [Fintype κ] (L : ℝ → (κ → ℝ) → V → ℂ)
    (hL : AnalyticOnNhd ℝ (fun x : Option κ → ℝ => L (x none) (fun j => x (some j))) Set.univ)
    (hsupp : ∀ φP θ v, v ∉ A → L φP θ v = 0)
    (hspan : ∃ (φP : ℝ) (θ : κ → ℝ), L φP θ ∉ Submodule.span ℝ
      {termRow (Complex.exp (↑φP * Complex.I) * W.u s₀) a a',
        termRow (Complex.exp (↑φP * Complex.I) * W.u sₘ) b b'}) :
    Generic (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      ¬ VanishesOn A (L (x (.inl (comp G A s₀))) (fun j => x (.inr j)))
        (Kspace G A (W.dir (fun C => x (.inl C))) T')) := by
  sorry

/-- **Theorem 3.18 (a)**, second assertion. -/
theorem locality_a_span {T' : Finset V} {s₀ sₘ a a' b b' : V} (W : HexWalk G A)
    (ha : PiEdge G A s₀ a a') (hb : PiEdge G A sₘ b b') (hs₀ : s₀ ∈ T') (hsₘ : sₘ ∈ T')
    (φ : Phase G A) {L : V → ℂ}
    (hL : L ∈ Submodule.span ℝ {termRow (W.dir φ s₀) a a', termRow (W.dir φ sₘ) b b'}) :
    VanishesOn A L (Kspace G A (W.dir φ) T') := by
  sorry

/-- **Theorem 3.18 (b).** -/
theorem locality_b (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Compatible) {T' : Finset V} (hT' : T' ⊆ Tset G A) (hcl : ClosedUnderMates G A T')
    (hnp : ∀ Q, IsPacket G A Q → ¬ ContainsPacket G T' Q) {s₀ sₘ : V}
    (hm : AreMates G A s₀ sₘ) (hs₀ : s₀ ∉ T') (hsₘ : sₘ ∉ T') {κ : Type} [Fintype κ]
    (L : ℝ → (κ → ℝ) → V → ℂ)
    (hL : AnalyticOnNhd ℝ (fun x : Option κ → ℝ => L (x none) (fun j => x (some j))) Set.univ)
    (hsupp : ∀ φP θ v, v ∉ A → L φP θ v = 0) (hne : ∃ (φP : ℝ) (θ : κ → ℝ), L φP θ ≠ 0) :
    Generic (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      ¬ VanishesOn A (L (x (.inl (comp G A s₀))) (fun j => x (.inr j)))
        (Kspace G A (W.dir (fun C => x (.inl C))) T')) := by
  sorry

end FaithfulUnitDistance
