module

public import FaithfulUnitDistance.DenseWalk.Main
public import FaithfulUnitDistance.DenseWalk.Instance
public import FaithfulUnitDistance.Anchors.Forest

@[expose] public section

/-!
# Theorem 7.1 on all path components at once

The hypothesis `IsAnchorSet G A` makes `G - A` a linear forest; without it a cycle component of
`G - A` would have no terminal, so that the hypotheses would say nothing about it.

## Lean route

For every terminal `t` the hypotheses give a `DenseSetting` on the path component of `t`, and
Theorem 7.1 (`DenseSetting.main`) applies to it. The vertices outside `A` in the component of `t`
are sites of that path component (`DenseSetting.DWM.isSite_of_reachable`: a neighbour in `G - A`
of `s_l` is `s_{l ± 1}`). Finitely many generic conditions, one for each terminal, are combined
with `Generic.finset_forall`. A vertex `v ∉ A` that is not an isolate lies in a component with a
vertex of positive degree, hence, `G - A` being a linear forest, in a component with a terminal
(`card_degree_one_component`; vertices of `A` have degree `0` in `G - A`).
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

namespace DenseSetting.DWM

variable {ι : Type*} [Fintype ι]

/-- The vertices reachable in `G - A` from `s₀` are sites of `P`. -/
theorem isSite_of_reachable (S : DenseSetting G ι) {u : V}
    (h : (forestGraph G S.A).Reachable (S.s 0) u) : S.IsSite u := by
  obtain ⟨p⟩ := h
  suffices H : ∀ a b (p : (forestGraph G S.A).Walk a b), S.IsSite a → S.IsSite b from
    H _ _ p ⟨0, Nat.zero_le _, rfl⟩
  intro a b p
  induction p with
  | nil => exact id
  | cons hadj p ih =>
    rintro ⟨l, hl, rfl⟩
    apply ih
    obtain ⟨hG, -, hc⟩ := hadj
    rcases (S.adj_s_iff hl).1 hG with hN | ⟨h0, h'⟩ | ⟨hm, h'⟩
    · exact absurd (mem_N.1 hN).2 hc
    · exact ⟨l - 1, by omega, h'.symm⟩
    · exact ⟨l + 1, by omega, h'.symm⟩

end DenseSetting.DWM

/-- A vertex outside `A` that is not an isolate lies in the component of a terminal, if `G - A`
is a linear forest. -/
theorem exists_terminal_of_not_isIsolate {A : Finset V} (hA : IsAnchorSet G A) {v : V}
    (hv : v ∉ A) (hvI : ¬ IsIsolate G A v) :
    ∃ t, IsTerminal G A t ∧ comp G A t = comp G A v := by
  classical
  have hdeg : 0 < (forestGraph G A).degree v := by
    rcases Nat.eq_zero_or_pos ((forestGraph G A).degree v) with h | h
    · exact absurd ⟨hv, h⟩ hvI
    · exact h
  have h2 := card_degree_one_component hA.2.1 hA.2.2
    ((forestGraph G A).connectedComponentMk v) ⟨v, rfl, hdeg⟩
  obtain ⟨t, ht⟩ : (univ.filter (fun u => (forestGraph G A).connectedComponentMk u =
      (forestGraph G A).connectedComponentMk v ∧ (forestGraph G A).degree u = 1)).Nonempty := by
    rw [← Finset.card_pos, h2]
    norm_num
  rw [Finset.mem_filter] at ht
  refine ⟨t, ⟨fun htA => ?_, ht.2.2⟩, ht.2.1⟩
  have := degree_forestGraph_of_mem (G := G) htA
  omega

/-- **Theorem 7.1 for all path components at once**, in the form used by Theorem 8.1: if `A` is an
anchor set and every path component carries, in one of its two orientations, the dense walk or its
reflection, then for generic parameters every non-adjacent pair consisting of a site `v` of a path
component and either a site of the same component or an anchor in `A°` is separated. -/
theorem twoLevel_paths_separated {A : Finset V} (hA : IsAnchorSet G A)
    (W : HexWalk G A) (D : TwoLevelData G A) (hD : D.SupportsDense W)
    (hdense : ∀ v, IsTerminal G A v → ∃ (m : ℕ) (s : ℕ → V) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      IsPathComponent (G := G) A m s ∧ comp G A (s 0) = comp G A v ∧ W.CarriesDense m s ε) :
    Generic (fun x => ∀ v w : V, v ≠ w → ¬ G.Adj v w → v ∉ A → ¬ IsIsolate G A v →
      ((w ∉ A ∧ comp G A w = comp G A v) ∨ w ∈ D.Ao) → Separated G (D.p0 x) v w) := by
  classical
  -- one generic condition for each terminal
  have hterm : ∀ t ∈ univ.filter (IsTerminal G A), Generic (fun x => ∀ v w : V, v ≠ w →
      ¬ G.Adj v w → comp G A v = comp G A t →
        ((w ∉ A ∧ comp G A w = comp G A v) ∨ w ∈ D.Ao) → Separated G (D.p0 x) v w) := by
    intro t ht
    rw [Finset.mem_filter] at ht
    obtain ⟨m, s, ε, hε, hP, hcomp, hWd⟩ := hdense t ht.2
    obtain ⟨S, hSA, hSAo, hSp0, -, -, hSs, -⟩ := hD m s ε hε hP hWd
    have hsite : ∀ u, comp G A u = comp G A t → S.IsSite u := by
      intro u hu
      apply DenseSetting.DWM.isSite_of_reachable S
      have hc : (forestGraph G A).connectedComponentMk (s 0) =
          (forestGraph G A).connectedComponentMk u := hcomp.trans hu.symm
      rw [hSA, hSs]
      exact ConnectedComponent.exact hc
    refine S.main.mono ?_
    intro x hx v w hvw hadj hvt hw
    rw [← hSp0]
    refine hx v w hvw hadj ?_
    rcases hw with ⟨-, hwc⟩ | hw
    · exact Or.inl ⟨hsite v hvt, hsite w (hwc.trans hvt)⟩
    · exact Or.inr ⟨hsite v hvt, by rw [hSAo]; exact hw⟩
  refine (Generic.finset_forall _ hterm).mono ?_
  intro x hx v w hvw hadj hvA hvI hw
  obtain ⟨t, htT, htc⟩ := exists_terminal_of_not_isIsolate hA hvA hvI
  exact hx t (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, htT⟩) v w hvw hadj htc.symm hw


end FaithfulUnitDistance
