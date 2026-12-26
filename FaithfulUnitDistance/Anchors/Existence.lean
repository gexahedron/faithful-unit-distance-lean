module

public import FaithfulUnitDistance.Anchors.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

/-!
# Existence of anchor sets (Lemma 3.1 of the paper)

The paper cites Catlin and Lai (Vertex arboricity and maximum degree, Discrete Math. 141 (1995)):
the vertex set of a connected graph of maximum degree three other than `K₄` has a partition into a
maximum independent set and a set inducing a forest. A maximum independent set is maximal, so the
forest has maximum degree two.

**Deviation from the paper.** Only the case needed here (connected, cubic, no triangles) is proved,
and only the existence of *some* independent set `A` with `G - A` a linear forest (not a maximum
one). The proof is self-contained:

1. *(Two removable vertices.)* Fix a vertex `ρ` and the distance levels `ℓ = dist ρ ·`. There are a
   vertex `r` and two neighbours `x ≠ y` of `r` such that `G - {x, y}` is connected
   (`exists_removable_pair`). If some vertex has two neighbours on the last level, take them;
   otherwise a short case analysis on a vertex of the last level gives `x, y` such that every
   vertex other than `ρ, x, y` has a neighbour one level down that is not `x` or `y`.
2. *(Greedy.)* With `X = {x, y}` placed first, the remaining vertices are added one at a time, each
   having at most two neighbours among the vertices already placed, except `r`, which has two
   neighbours in `X` (`greedy_independent_forest`). A vertex is put into the independent set if it
   has no neighbour there; otherwise it has at most one neighbour among the forest vertices and is
   added to the forest as a leaf (`forestGraph_erase_isAcyclic`). This gives an independent `I`
   with `G - I` acyclic.
3. *(Maximality.)* An independent set `J ⊇ I` of maximum cardinality is maximal, so every vertex
   outside `J` has a neighbour in `J`, and `G - J ⊆ G - I` is a linear forest.
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- **The greedy step.** Let `X` be independent. Suppose that every `W ⊋ X` contains a vertex
`v ∉ X` with at most two neighbours in `W` or with at least two neighbours in `X`. Then for every
`W ⊇ X` there is an independent `I` with `X ⊆ I ⊆ W` such that `G[W \ I]` is acyclic. -/
theorem greedy_independent_forest (hcubic : ∀ v, G.degree v = 3) (X : Finset V)
    (hX : ∀ a ∈ X, ∀ b ∈ X, ¬ G.Adj a b)
    (hstep : ∀ W : Finset V, X ⊆ W → W ≠ X → ∃ v ∈ W, v ∉ X ∧
      (#((G.neighborFinset v).filter (· ∈ W)) ≤ 2 ∨
        2 ≤ #((G.neighborFinset v).filter (· ∈ X)))) :
    ∀ W : Finset V, X ⊆ W → ∃ I : Finset V, X ⊆ I ∧ I ⊆ W ∧ (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) ∧
      (forestGraph G (univ \ W ∪ I)).IsAcyclic := by
  intro W
  induction W using Finset.strongInduction with
  | H W ih =>
    intro hXW
    by_cases hWX : W = X
    · subst hWX
      refine ⟨W, subset_rfl, subset_rfl, hX, ?_⟩
      have hbot : forestGraph G (univ \ W ∪ W) = ⊥ := by
        ext a b
        simp
      rw [hbot]
      exact isAcyclic_bot
    · obtain ⟨v, hvW, hvX, hv⟩ := hstep W hXW hWX
      have hXW' : X ⊆ W.erase v := fun x hx =>
        Finset.mem_erase.2 ⟨fun h => hvX (h ▸ hx), hXW hx⟩
      obtain ⟨I', hXI', hI'W, hI'ind, hI'acyc⟩ := ih (W.erase v) (Finset.erase_ssubset hvW) hXW'
      have hvI' : v ∉ I' := fun h => by simpa using hI'W h
      by_cases hnb : ∃ a ∈ I', G.Adj v a
      · obtain ⟨a, haI', hva⟩ := hnb
        refine ⟨I', hXI', hI'W.trans (Finset.erase_subset _ _), hI'ind, ?_⟩
        have heq : univ \ W ∪ I' = (univ \ W.erase v ∪ I').erase v := by
          ext x
          by_cases hx : x = v
          · subst hx; simp [hvW, hvI']
          · simp [hx]
        rw [heq]
        refine forestGraph_erase_isAcyclic hI'acyc (by simp) ?_
        intro w w' hvw hvw' hw hw'
        have hw1 : w ∈ W.erase v := by
          by_contra h
          exact hw (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩))
        have hw'1 : w' ∈ W.erase v := by
          by_contra h
          exact hw' (Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, h⟩))
        have hw2 : w ∉ I' := fun h => hw (Finset.mem_union_right _ h)
        have hw'2 : w' ∉ I' := fun h => hw' (Finset.mem_union_right _ h)
        by_contra hww'
        have hwW : w ∈ W := (Finset.mem_erase.1 hw1).2
        have hw'W : w' ∈ W := (Finset.mem_erase.1 hw'1).2
        have haW : a ∈ W := (Finset.mem_erase.1 (hI'W haI')).2
        have haw : a ≠ w := fun h => hw2 (h ▸ haI')
        have haw' : a ≠ w' := fun h => hw'2 (h ▸ haI')
        rcases hv with hv | hv
        · have := three_le_card_of_mem (s := (G.neighborFinset v).filter (· ∈ W))
            (by simp [hva, haW]) (by simp [hvw, hwW]) (by simp [hvw', hw'W]) haw haw' hww'
          omega
        · obtain ⟨x₁, x₂, hx₁, hx₂, hx₁₂⟩ := Finset.one_lt_card_iff.1
            (by omega : 1 < #((G.neighborFinset v).filter (· ∈ X)))
          simp only [Finset.mem_filter, mem_neighborFinset] at hx₁ hx₂
          have hx₁w : x₁ ≠ w := fun h => hw2 (h ▸ hXI' hx₁.2)
          have hx₁w' : x₁ ≠ w' := fun h => hw'2 (h ▸ hXI' hx₁.2)
          have hx₂w : x₂ ≠ w := fun h => hw2 (h ▸ hXI' hx₂.2)
          have hx₂w' : x₂ ≠ w' := fun h => hw'2 (h ▸ hXI' hx₂.2)
          have := four_le_card_of_mem (s := G.neighborFinset v) ((mem_neighborFinset _ _ _).2 hx₁.1)
            ((mem_neighborFinset _ _ _).2 hx₂.1) ((mem_neighborFinset _ _ _).2 hvw)
            ((mem_neighborFinset _ _ _).2 hvw') hx₁₂ hx₁w hx₁w' hx₂w hx₂w' hww'
          rw [card_neighborFinset_eq_degree, hcubic] at this
          omega
      · push Not at hnb
        refine ⟨insert v I', hXI'.trans (Finset.subset_insert _ _),
          Finset.insert_subset hvW (hI'W.trans (Finset.erase_subset _ _)), ?_, ?_⟩
        · intro a ha b hb
          simp only [Finset.mem_insert] at ha hb
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact G.loopless.irrefl _
          · exact hnb b hb
          · exact fun h => hnb a ha h.symm
          · exact hI'ind a ha b hb
        · have heq : univ \ W ∪ insert v I' = univ \ W.erase v ∪ I' := by
            ext x
            by_cases hx : x = v
            · subst hx; simp
            · simp [hx]
          rw [heq]; exact hI'acyc

/-- **Two removable vertices.** In a connected cubic graph there are a vertex `r` and two
neighbours `x ≠ y` of `r` such that `G - {x, y}` is connected. -/
theorem exists_removable_pair (hconn : G.Connected) (hcubic : ∀ v, G.degree v = 3) :
    ∃ r x y : V, x ≠ y ∧ G.Adj r x ∧ G.Adj r y ∧
      ∀ u, u ≠ x → u ≠ y → ∀ v, v ≠ x → v ≠ y → (forestGraph G {x, y}).Reachable u v := by
  obtain ⟨ρ⟩ := hconn.nonempty
  have hlip : ∀ u u', G.Adj u u' → G.dist ρ u' ≤ G.dist ρ u + 1 := by
    intro u u' h
    have := hconn.dist_triangle (u := ρ) (v := u) (w := u')
    rw [dist_eq_one_iff_adj.2 h] at this
    exact this
  have h0 : ∀ u, G.dist ρ u = 0 → u = ρ := fun u h => (hconn.dist_eq_zero_iff.1 h).symm
  have hρ : G.dist ρ ρ = 0 := dist_self
  have hdown : ∀ u, u ≠ ρ → ∃ u', G.Adj u u' ∧ G.dist ρ u' + 1 = G.dist ρ u := by
    intro u hu
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist ρ u
    obtain ⟨w, h, q, hq⟩ := Walk.exists_eq_cons_of_ne hu p.reverse
    refine ⟨w, h, ?_⟩
    have hlen : q.length + 1 = G.dist ρ u := by
      rw [← hp, ← Walk.length_reverse p, hq, Walk.length_cons]
    have h1 : G.dist ρ w ≤ q.length := by
      have := dist_le q.reverse
      rwa [Walk.length_reverse] at this
    have h2 := hlip _ _ h.symm
    omega
  obtain ⟨vm, -, hvm⟩ := Finset.exists_max_image univ (fun u => G.dist ρ u) ⟨ρ, mem_univ _⟩
  set D := G.dist ρ vm with hD
  have hle : ∀ u, G.dist ρ u ≤ D := fun u => hvm u (mem_univ u)
  -- it suffices to find `x, y` such that every other vertex `u ≠ ρ` goes one level down
  -- avoiding `x` and `y`
  suffices H : ∃ r x y : V, x ≠ y ∧ G.Adj r x ∧ G.Adj r y ∧ ρ ≠ x ∧ ρ ≠ y ∧
      ∀ u, u ≠ x → u ≠ y → u ≠ ρ → ∃ u', G.Adj u u' ∧ G.dist ρ u' + 1 = G.dist ρ u ∧ u' ≠ x ∧ u' ≠ y by
    obtain ⟨r, x, y, hxy, hrx, hry, hρx, hρy, hd⟩ := H
    refine ⟨r, x, y, hxy, hrx, hry, ?_⟩
    have hreach : ∀ n, ∀ u, G.dist ρ u = n → u ≠ x → u ≠ y →
        (forestGraph G {x, y}).Reachable u ρ := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro u hu hux huy
        by_cases huρ : u = ρ
        · subst huρ; rfl
        obtain ⟨u', hadj, hl, hu'x, hu'y⟩ := hd u hux huy huρ
        have hA : (forestGraph G {x, y}).Adj u u' :=
          ⟨hadj, by simp [hux, huy], by simp [hu'x, hu'y]⟩
        exact hA.reachable.trans (ih (G.dist ρ u') (by omega) u' rfl hu'x hu'y)
    intro u hux huy v hvx hvy
    exact (hreach _ u rfl hux huy).trans (hreach _ v rfl hvx hvy).symm
  have hnbrs : ∀ v, ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ G.neighborFinset v = {a, b, c} := fun v =>
    Finset.card_eq_three.1 (by rw [card_neighborFinset_eq_degree, hcubic])
  by_cases hi : ∃ r x y, x ≠ y ∧ G.Adj r x ∧ G.Adj r y ∧ G.dist ρ x = D ∧ G.dist ρ y = D
  · -- case (i): two neighbours of one vertex on the last level
    obtain ⟨r, x, y, hxy, hrx, hry, hx, hy⟩ := hi
    have hD0 : D ≠ 0 := fun h => hxy ((h0 x (hx.trans h)).trans (h0 y (hy.trans h)).symm)
    refine ⟨r, x, y, hxy, hrx, hry, ?_, ?_, ?_⟩
    · rintro rfl; exact hD0 (hx ▸ hρ)
    · rintro rfl; exact hD0 (hy ▸ hρ)
    · intro u hux huy huρ
      obtain ⟨u', hadj, hl⟩ := hdown u huρ
      have := hle u
      refine ⟨u', hadj, hl, ?_, ?_⟩
      · rintro rfl; omega
      · rintro rfl; omega
  push Not at hi
  -- `hi r x y`: two distinct neighbours of `r` are not both on the last level
  have hlevel : ∀ w, G.Adj vm w → G.dist ρ w + 1 = D ∨ G.dist ρ w = D := by
    intro w h
    have := hlip w vm h.symm
    have := hle w
    omega
  by_cases hb : ∃ w, G.Adj vm w ∧ G.dist ρ w = D
  · -- case (ii-b): `vm` has a neighbour `w` on the last level
    obtain ⟨w, hvw, hwD⟩ := hb
    obtain ⟨a, b, c, hab, hac, hbc, hN⟩ := hnbrs w
    have hmem : ∀ z, G.Adj w z ↔ z = a ∨ z = b ∨ z = c := by
      intro z; rw [← mem_neighborFinset, hN]; simp
    -- the two neighbours `p, q` of `w` other than `vm`, both one level down
    obtain ⟨p, q, hpq, hwp, hwq, hpv, hqv⟩ : ∃ p q, p ≠ q ∧ G.Adj w p ∧ G.Adj w q ∧ p ≠ vm ∧
        q ≠ vm := by
      have hv := (hmem vm).1 hvw.symm
      rcases hv with rfl | rfl | rfl
      · exact ⟨b, c, hbc, (hmem b).2 (by simp), (hmem c).2 (by simp), hab.symm, hac.symm⟩
      · exact ⟨a, c, hac, (hmem a).2 (by simp), (hmem c).2 (by simp), hab, hbc.symm⟩
      · exact ⟨a, b, hab, (hmem a).2 (by simp), (hmem b).2 (by simp), hac, hbc⟩
    have hdownw : ∀ z, G.Adj w z → z ≠ vm → G.dist ρ z + 1 = D := by
      intro z hz hzv
      have h1 := hi w vm z (Ne.symm hzv) hvw.symm hz rfl
      have := hlip z w hz.symm
      have := hle z
      omega
    have hp := hdownw p hwp hpv
    have hq := hdownw q hwq hqv
    refine ⟨w, vm, q, Ne.symm hqv, hvw.symm, hwq, ?_, ?_, ?_⟩
    · rintro h
      have : G.dist ρ w = 0 := by rw [hwD, hD, ← h, hρ]
      exact G.ne_of_adj hvw ((h0 w this).trans h).symm
    · rintro h
      have hq0 : G.dist ρ q = 0 := by rw [← h, hρ]
      exact hpq ((h0 p (by omega)).trans (h0 q hq0).symm)
    · intro u hux huy huρ
      obtain ⟨u', hadj, hl⟩ := hdown u huρ
      by_cases hu'x : u' = vm
      · rw [hu'x] at hl; have := hle u; omega
      by_cases hu'y : u' = q
      · subst hu'y
        have huD : G.dist ρ u = D := by omega
        by_cases huw : u = w
        · subst huw
          exact ⟨p, hwp, by omega, hpv, hpq⟩
        · exact absurd huD (hi u' w u (Ne.symm huw) hwq.symm hadj.symm hwD)
      · exact ⟨u', hadj, hl, hu'x, hu'y⟩
  · -- case (ii-a): all three neighbours of `vm` are one level down
    push Not at hb
    obtain ⟨p, q, s, hpq, hps, hqs, hN⟩ := hnbrs vm
    have hmem : ∀ z, G.Adj vm z ↔ z = p ∨ z = q ∨ z = s := by
      intro z; rw [← mem_neighborFinset, hN]; simp
    have hdownv : ∀ z, G.Adj vm z → G.dist ρ z + 1 = D := by
      intro z hz
      have := hb z hz
      have := hlevel z hz
      omega
    have hvp := (hmem p).2 (by simp)
    have hvq := (hmem q).2 (by simp)
    have hvs := (hmem s).2 (by simp)
    have hp := hdownv p hvp
    have hq := hdownv q hvq
    have hs := hdownv s hvs
    refine ⟨vm, q, s, hqs, hvq, hvs, ?_, ?_, ?_⟩
    · rintro h
      have hq0 : G.dist ρ q = 0 := by rw [← h, hρ]
      exact hqs ((h0 q hq0).trans (h0 s (by omega)).symm)
    · rintro h
      have hs0 : G.dist ρ s = 0 := by rw [← h, hρ]
      exact hqs ((h0 q (by omega)).trans (h0 s hs0).symm)
    · intro u hux huy huρ
      obtain ⟨u', hadj, hl⟩ := hdown u huρ
      by_cases hu' : u' = q ∨ u' = s
      · have huD : G.dist ρ u = D := by rcases hu' with rfl | rfl <;> omega
        by_cases huv : u = vm
        · rw [huv]
          exact ⟨p, hvp, by omega, hpq, hps⟩
        · exfalso
          rcases hu' with rfl | rfl
          · exact hi u' vm u (Ne.symm huv) hvq.symm hadj.symm rfl huD
          · exact hi u' vm u (Ne.symm huv) hvs.symm hadj.symm rfl huD
      · push Not at hu'
        exact ⟨u', hadj, hl, hu'.1, hu'.2⟩

/-- An independent set `I` with `G - I` acyclic. -/
theorem exists_independent_isAcyclic (hG : IsCubicGirthFive G) :
    ∃ I : Finset V, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) ∧ (forestGraph G I).IsAcyclic := by
  obtain ⟨r, x, y, hxy, hrx, hry, hreach⟩ := exists_removable_pair hG.connected hG.cubic
  have hrx' : r ≠ x := G.ne_of_adj hrx
  have hry' : r ≠ y := G.ne_of_adj hry
  have hX : ∀ a ∈ ({x, y} : Finset V), ∀ b ∈ ({x, y} : Finset V), ¬ G.Adj a b := by
    intro a ha b hb hab
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact G.loopless.irrefl _ hab
    · exact hG.not_triangle hrx hab hry.symm
    · exact hG.not_triangle hry hab hrx.symm
    · exact G.loopless.irrefl _ hab
  have hstep : ∀ W : Finset V, {x, y} ⊆ W → W ≠ {x, y} → ∃ v ∈ W, v ∉ ({x, y} : Finset V) ∧
      (#((G.neighborFinset v).filter (· ∈ W)) ≤ 2 ∨
        2 ≤ #((G.neighborFinset v).filter (· ∈ ({x, y} : Finset V)))) := by
    intro W hXW hWX
    by_cases hrW : r ∈ W
    · refine ⟨r, hrW, by simp [hrx', hry'], Or.inr ?_⟩
      have : ({x, y} : Finset V) ⊆ (G.neighborFinset r).filter (· ∈ ({x, y} : Finset V)) := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp [hrx, hry]
      have h2 := Finset.card_le_card this
      rwa [Finset.card_pair hxy] at h2
    · obtain ⟨v₀, hv₀W, hv₀X⟩ : ∃ v₀ ∈ W, v₀ ∉ ({x, y} : Finset V) := by
        by_contra hcon
        push Not at hcon
        exact hWX (Finset.Subset.antisymm hcon hXW)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv₀X
      obtain ⟨p⟩ := hreach v₀ hv₀X.1 hv₀X.2 r hrx' hry'
      obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (W : Set V) hv₀W hrW
      have hadj := d.adj
      simp only [forestGraph_adj, Finset.mem_insert, Finset.mem_singleton, not_or] at hadj
      refine ⟨d.fst, hd1, by simp [hadj.2.1.1, hadj.2.1.2], Or.inl ?_⟩
      have hlt : (G.neighborFinset d.fst).filter (· ∈ W) ⊂ G.neighborFinset d.fst :=
        Finset.filter_ssubset.2 ⟨d.snd, (mem_neighborFinset _ _ _).2 hadj.1, hd2⟩
      have := Finset.card_lt_card hlt
      rw [card_neighborFinset_eq_degree, hG.cubic] at this
      omega
  obtain ⟨I, -, -, hI, hacyc⟩ :=
    greedy_independent_forest hG.cubic {x, y} hX hstep univ (Finset.subset_univ _)
  refine ⟨I, hI, ?_⟩
  simpa using hacyc

/-- **Lemma 3.1.** -/
theorem exists_isAnchorSet (hG : IsCubicGirthFive G) : ∃ A, IsAnchorSet G A := by
  classical
  obtain ⟨I, hI, hacyc⟩ := exists_independent_isAcyclic hG
  -- an independent superset of `I` of maximum cardinality
  obtain ⟨J, hJ, hmax⟩ := Finset.exists_max_image ((univ : Finset (Finset V)).filter
    (fun J => I ⊆ J ∧ ∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b)) Finset.card
    ⟨I, Finset.mem_filter.2 ⟨Finset.mem_univ _, subset_rfl, hI⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ hmax
  obtain ⟨hIJ, hJind⟩ := hJ
  have hdom : ∀ v ∉ J, ∃ a ∈ J, G.Adj v a := by
    intro v hv
    by_contra hcon
    push Not at hcon
    have := hmax (insert v J) ⟨hIJ.trans (Finset.subset_insert _ _), by
      intro a ha b hb
      simp only [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact G.loopless.irrefl _
      · exact hcon b hb
      · exact fun h => hcon a ha h.symm
      · exact hJind a ha b hb⟩
    rw [Finset.card_insert_of_notMem hv] at this
    omega
  refine ⟨J, hJind, hacyc.anti (forestGraph_anti G hIJ), fun v => ?_⟩
  by_cases hv : v ∈ J
  · rw [degree_forestGraph_of_mem hv]; omega
  · rw [degree_forestGraph_of_not_mem hv]
    obtain ⟨a, haJ, hva⟩ := hdom v hv
    have hlt : (G.neighborFinset v).filter (· ∉ J) ⊂ G.neighborFinset v :=
      Finset.filter_ssubset.2 ⟨a, (mem_neighborFinset _ _ _).2 hva, by simpa using haJ⟩
    have := Finset.card_lt_card hlt
    rw [card_neighborFinset_eq_degree, hG.cubic] at this
    omega

theorem exists_isMinimumSet' (hG : IsCubicGirthFive G) : ∃ A, IsMinimumSet G A :=
  exists_isMinimumSet (exists_isAnchorSet hG)

end FaithfulUnitDistance
