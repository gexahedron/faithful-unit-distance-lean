module

public import FaithfulUnitDistance.Anchors.Basic

@[expose] public section

/-!
# Exchange, locks and propagation (Lemmas 3.2–3.4 of the paper)

## Lemma 3.2 (exchange)

We follow the paper. The set `A'` of the paper is called `B`; `exchange_core` isolates the
properties of `B` that the argument uses, and `exchange` checks them for
`B = (A \ N_t) ∪ {t}`, respectively `B = (A \ N_t) ∪ {t, v}`. Since `|B| < |A|`, the graph
`G - B` contains a cycle `Z`. Let `K` be its vertex set. Every vertex of `K` has two neighbours
in `K` in `G - B` and hence exactly one neighbour in `B`; from this we read off, as in the paper,
that the anchors on `Z` are rigid anchors of `N_t` whose two neighbours other than `t` are
terminals on `Z`, that every terminal on `Z` has exactly one anchor in `N_t`, and that `Z`
contains whole path components of `G - A`, none of them containing `t`.

**Deviation.** The paper "follows `Z`". To avoid walk surgery we encode this by a
permutation: a *state* is a pair `(x, y)` with `x` an anchor on `Z` and `y ≠ t` a neighbour of
`x`. The involution `σ` sends `(x, y)` to `(x', z)`, where `z` is the mate of `y` and `x'` the
anchor of `N_t` at `z`; the involution `ρ` sends `(x, y)` to `(x, y')`, where `y'` is the third
neighbour of `x`. Both are fixed-point-free, and the orbit of one state under `f = ρ ∘ σ`, up to
its minimal period, gives the cyclic sequence `x_i, P_i`. That the anchors `x_i` of one period
are distinct is the general `orbit_injOn_of_involutions` (a directed closed walk in a structure
of degree two does not turn back); that the components are distinct follows since a component
has exactly two terminals. The lemma is stated with `k + 1` in place of the paper's `k ≥ 1`.

## Lemmas 3.3 and 3.4

As in the paper: (a) from Lemma 3.2 with `k + 1 ≤ 2`, (b) from (a), (c) from Lemma 3.2 (the
anchor `x 0` is a source). For Lemma 3.4 (`propagation_count`) we count with finsets: the pairs
`(t, v)` with `v ∈ R` and `t` outgoing at `v` number `2|R|` (`card_outgoing`); the pairs that are
not stops are sent injectively to relays of `R` (a relay has one entry, `IsEntry.unique`), and
onto `R \ R₀` when `R₀` consists of sources.
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-! ### An orbit lemma

Used to read off the cyclic sequence of Lemma 3.2 from a permutation of "states". -/

section Orbit

variable {α β : Type*}

/-- Let `f = ρ ∘ σ` for two involutions `ρ, σ` without fixed points, and let `π` identify a
state only with itself and its `ρ`-image. Then `i ↦ π (f^[i] d)` is injective below the minimal
period of `d`. (A directed closed walk in a `2`-regular structure does not turn back.) -/
theorem orbit_injOn_of_involutions (ρ σ : α → α) (hρ : ∀ a, ρ (ρ a) = a)
    (hσ : ∀ a, σ (σ a) = a) (hρf : ∀ a, ρ a ≠ a) (hσf : ∀ a, σ a ≠ a) (π : α → β)
    (hπ : ∀ a b, π a = π b → a = b ∨ b = ρ a) (d : α) :
    Set.InjOn (fun i => π ((ρ ∘ σ)^[i] d)) (Set.Iio (Function.minimalPeriod (ρ ∘ σ) d)) := by
  have hgf : Function.LeftInverse (σ ∘ ρ) (ρ ∘ σ) := fun a => by simp [hρ, hσ]
  have hsemi : Function.Semiconj ρ (ρ ∘ σ) (σ ∘ ρ) := fun a => by simp [hρ]
  have key : ∀ i j, i < j → j < Function.minimalPeriod (ρ ∘ σ) d →
      π ((ρ ∘ σ)^[i] d) = π ((ρ ∘ σ)^[j] d) → False := by
    intro i j hij hj heq
    have hne : (ρ ∘ σ)^[i] d ≠ (ρ ∘ σ)^[j] d := fun h => by
      have := Function.iterate_injOn_Iio_minimalPeriod (f := ρ ∘ σ) (x := d)
        (Set.mem_Iio.2 (hij.trans hj)) (Set.mem_Iio.2 hj) h
      omega
    rcases hπ _ _ heq with h | h
    · exact hne h
    have hm : (ρ ∘ σ)^[j - i] ((ρ ∘ σ)^[i] d) = ρ ((ρ ∘ σ)^[i] d) := by
      rw [← h, ← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
    obtain ⟨p, hp⟩ : ∃ p, j - i = 2 * p ∨ j - i = 2 * p + 1 := ⟨(j - i) / 2, by omega⟩
    rcases hp with hp | hp
    · rw [hp, two_mul, Function.iterate_add_apply] at hm
      have h2 := congrArg (σ ∘ ρ)^[p] hm
      rw [hgf.iterate p ((ρ ∘ σ)^[p] ((ρ ∘ σ)^[i] d)), ← hsemi.iterate_right p] at h2
      exact hρf _ h2.symm
    · rw [hp, show 2 * p + 1 = p + (p + 1) by ring, Function.iterate_add_apply] at hm
      have h2 := congrArg (σ ∘ ρ)^[p] hm
      rw [hgf.iterate p ((ρ ∘ σ)^[p + 1] ((ρ ∘ σ)^[i] d)), ← hsemi.iterate_right p,
        Function.iterate_succ_apply'] at h2
      have h3 := congrArg ρ h2
      simp only [Function.comp_apply, hρ] at h3
      exact hσf _ h3
  intro i hi j hj hij
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hj hij).elim
  · exact h
  · exact (key j i h hi hij.symm).elim

end Orbit

/-- In a cubic graph, two distinct neighbours `t, y` of `x` leave exactly one third neighbour. -/
theorem existsUnique_third (hcubic : ∀ v, G.degree v = 3) {x t y : V} (ht : G.Adj x t)
    (hy : G.Adj x y) (hty : t ≠ y) : ∃! w, G.Adj x w ∧ w ≠ t ∧ w ≠ y := by
  have hcard : #(((G.neighborFinset x).erase t).erase y) = 1 := by
    rw [Finset.card_erase_of_mem (by simp [hy, Ne.symm hty]),
      Finset.card_erase_of_mem (by simp [ht]), card_neighborFinset_eq_degree, hcubic]
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hcard
  have hmem : ∀ v, (G.Adj x v ∧ v ≠ t ∧ v ≠ y) ↔ v = w := by
    intro v
    rw [← Finset.mem_singleton, ← hw]
    simp only [Finset.mem_erase, mem_neighborFinset]
    tauto
  exact ⟨w, (hmem w).2 rfl, fun v hv => (hmem v).1 hv⟩

/-- The neighbours of a vertex `x` of a cubic graph adjacent to `t` and `y ≠ t`, other than `t`,
are `y` and the third neighbour. -/
theorem eq_or_eq_third (hcubic : ∀ v, G.degree v = 3) {x t y w w' : V} (ht : G.Adj x t)
    (hy : G.Adj x y) (hty : t ≠ y) (hw : G.Adj x w) (hwt : w ≠ t) (hwy : w ≠ y)
    (hw' : G.Adj x w') (hw't : w' ≠ t) : w' = y ∨ w' = w := by
  by_cases h : w' = y
  · exact Or.inl h
  · exact Or.inr ((existsUnique_third hcubic ht hy hty).unique ⟨hw', hw't, h⟩ ⟨hw, hwt, hwy⟩)

/-- **The core of Lemma 3.2.** Let `B` be an independent set with `|B| < |A|` meeting every vertex
outside it, containing `t` and `A \ N_t` but no anchor of `N_t`, such that every non-rigid anchor
of `N_t` has two neighbours in `B` and every inner site adjacent to `N_t` is in `B`. Then the
conclusion of Lemma 3.2 holds. (In the paper `B = A'`.) -/
theorem exchange_core (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {t : V}
    (B : Finset V) (hBind : ∀ a ∈ B, ∀ b ∈ B, ¬ G.Adj a b) (hBcard : B.card < A.card)
    (hBdom : ∀ u, u ∉ B → ∃ b ∈ B, G.Adj u b) (hAB : ∀ a ∈ A, a ∉ N G A t → a ∈ B)
    (htB : t ∈ B) (hBN : ∀ a ∈ N G A t, a ∉ B)
    (hrig : ∀ x ∈ N G A t, ¬ IsRigid G A x →
      ∃ b₁ ∈ B, ∃ b₂ ∈ B, b₁ ≠ b₂ ∧ G.Adj x b₁ ∧ G.Adj x b₂)
    (hinner : ∀ s a, IsInner G A s → a ∈ N G A t → G.Adj s a → s ∈ B) :
    ∃ k : ℕ, ∃ x y z : Fin (k + 1) → V,
      Function.Injective x ∧ (∀ i, x i ∈ N G A t ∧ IsRigid G A (x i)) ∧
      (∀ i, AreMates G A (y i) (z i) ∧ G.Adj (x i) (y i) ∧ G.Adj (x (i + 1)) (z i)) ∧
      Function.Injective (fun i => comp G A (y i)) ∧ (∀ i, comp G A (y i) ≠ comp G A t) := by
  classical
  have hAA : IsAnchorSet G A := hA.1
  have : Nonempty V := ⟨t⟩
  -- `G - B` has maximum degree two
  have hBdeg : ∀ u, u ∉ B → (forestGraph G B).degree u ≤ 2 := by
    intro u hu
    rw [degree_forestGraph_of_not_mem hu]
    obtain ⟨b, hb, hub⟩ := hBdom u hu
    have hlt : (G.neighborFinset u).filter (· ∉ B) ⊂ G.neighborFinset u :=
      Finset.filter_ssubset.2 ⟨b, (mem_neighborFinset _ _ _).2 hub, by simpa using hb⟩
    have := Finset.card_lt_card hlt
    rw [card_neighborFinset_eq_degree, hG.cubic] at this
    omega
  -- since `|B| < |A|`, it is not a linear forest, so it has a cycle `Z`
  have hnac : ¬ (forestGraph G B).IsAcyclic := by
    intro hac
    have hB : IsAnchorSet G B := ⟨hBind, hac, fun v => by
      by_cases hv : v ∈ B
      · rw [degree_forestGraph_of_mem hv]; omega
      · exact hBdeg v hv⟩
    have := hA.2 B hB
    omega
  obtain ⟨u₀, Z, hZ⟩ := not_isAcyclic_iff_exists_isCycle.1 hnac
  set K : Finset V := Z.support.toFinset with hKdef
  have hK2 : ∀ w ∈ K, ∃ w₁ w₂, w₁ ≠ w₂ ∧ (forestGraph G B).Adj w w₁ ∧
      (forestGraph G B).Adj w w₂ ∧ w₁ ∈ K ∧ w₂ ∈ K := by
    intro w hw
    rw [hKdef, List.mem_toFinset] at hw
    have hZ' := hZ.rotate hw
    refine ⟨(Z.rotate w hw).snd, (Z.rotate w hw).penultimate, hZ'.snd_ne_penultimate,
      Walk.adj_snd hZ'.not_nil, (Walk.adj_penultimate hZ'.not_nil).symm, ?_, ?_⟩
    · rw [hKdef, List.mem_toFinset, ← Walk.mem_support_rotate_iff Z w hw]
      exact Walk.getVert_mem_support _ _
    · rw [hKdef, List.mem_toFinset, ← Walk.mem_support_rotate_iff Z w hw]
      exact Walk.getVert_mem_support _ _
  have hKB : ∀ w ∈ K, w ∉ B := by
    intro w hw
    obtain ⟨w₁, -, -, h, -⟩ := hK2 w hw
    exact h.2.1
  have htK : t ∉ K := fun h => hKB t h htB
  have hKadj : ∀ w ∈ K, ∀ w', G.Adj w w' → w' ∉ B → w' ∈ K := by
    intro w hw w' hww' hw'B
    obtain ⟨w₁, w₂, h12, h1, h2, hk1, hk2⟩ := hK2 w hw
    by_contra hw'K
    have := three_le_card_of_mem (s := (forestGraph G B).neighborFinset w)
      ((mem_neighborFinset _ _ _).2 h1) ((mem_neighborFinset _ _ _).2 h2)
      ((mem_neighborFinset _ _ _).2 ⟨hww', hKB w hw, hw'B⟩) h12
      (fun h => hw'K (h ▸ hk1)) (fun h => hw'K (h ▸ hk2))
    rw [card_neighborFinset_eq_degree] at this
    have := hBdeg w (hKB w hw)
    omega
  -- a vertex of the cycle has exactly one neighbour in `B`
  have hKB1 : ∀ w ∈ K, ∀ b b', G.Adj w b → G.Adj w b' → b ∈ B → b' ∈ B → b = b' := by
    intro w hw b b' hb hb' hbB hb'B
    by_contra hne
    obtain ⟨w₁, w₂, h12, h1, h2, -, -⟩ := hK2 w hw
    have := four_le_card_of_mem (s := G.neighborFinset w) ((mem_neighborFinset _ _ _).2 h1.1)
      ((mem_neighborFinset _ _ _).2 h2.1) ((mem_neighborFinset _ _ _).2 hb)
      ((mem_neighborFinset _ _ _).2 hb') h12 (fun h => h1.2.2 (h ▸ hbB))
      (fun h => h1.2.2 (h ▸ hb'B)) (fun h => h2.2.2 (h ▸ hbB)) (fun h => h2.2.2 (h ▸ hb'B)) hne
    rw [card_neighborFinset_eq_degree, hG.cubic] at this
    omega
  -- a site of the cycle has an anchor neighbour in `B`
  have hKsite : ∀ s ∈ K, s ∉ A → ∃ b ∈ A, b ∈ B ∧ G.Adj s b := by
    intro s hs hsA
    by_contra hcon
    push Not at hcon
    obtain ⟨a, ha⟩ := hAA.N_nonempty hG hsA
    have hsub : N G A s ⊆ N G A t := by
      intro b hb
      have hbA := (mem_N.1 hb).2
      by_contra hbt
      exact hcon b hbA (hAB b hbA hbt) (mem_N.1 hb).1
    have hst : s ≠ t := fun h => hKB s hs (h ▸ htB)
    have h1 : (N G A s).card ≤ 1 := by
      have := card_N_inter_le_one hG hst (A := A)
      rwa [Finset.inter_eq_left.2 hsub] at this
    have hinn : IsInner G A s := ⟨hsA, by
      have := card_N_add_degree hG hsA (A := A)
      have := Finset.card_pos.2 ⟨a, ha⟩
      omega⟩
    exact hKB s hs (hinner s a hinn (hsub ha) (mem_N.1 ha).1)
  -- the cycle is closed under the edges of `G - A`
  have hKforest : ∀ s ∈ K, ∀ s', (forestGraph G A).Adj s s' → s' ∈ K := by
    intro s hs s' hss'
    obtain ⟨b, hbA, hbB, hsb⟩ := hKsite s hs hss'.2.1
    refine hKadj s hs s' hss'.1 (fun hs'B => ?_)
    have := hKB1 s hs s' b hss'.1 hsb hs'B hbB
    exact hss'.2.2 (this ▸ hbA)
  have hKreach : ∀ s s', (forestGraph G A).Reachable s s' → s ∈ K → s' ∈ K := by
    intro s s' ⟨p⟩
    induction p with
    | nil => exact id
    | cons h p ih => exact fun hs => ih (hKforest _ hs _ h)
  have hKcomp : ∀ s ∈ K, ∀ s', comp G A s = comp G A s' → s' ∈ K := by
    intro s hs s' h
    unfold comp at h
    exact hKreach s s' (ConnectedComponent.exact h) hs
  -- anchors on the cycle
  have hKanchor : ∀ x ∈ K, x ∈ A → x ∈ N G A t ∧ IsRigid G A x ∧
      ∀ w, G.Adj x w → w ≠ t → w ∈ K ∧ IsTerminal G A w := by
    intro x hx hxA
    have hxt : x ∈ N G A t := by
      by_contra h
      exact hKB x hx (hAB x hxA h)
    have hxr : IsRigid G A x := by
      by_contra h
      obtain ⟨b₁, hb₁, b₂, hb₂, h12, h1, h2⟩ := hrig x hxt h
      exact h12 (hKB1 x hx b₁ b₂ h1 h2 hb₁ hb₂)
    refine ⟨hxt, hxr, fun w hxw hwt => ?_⟩
    have hwB : w ∉ B := fun hwB =>
      hwt (hKB1 x hx w t hxw (mem_N.1 hxt).1.symm hwB htB)
    have hwK := hKadj x hx w hxw hwB
    refine ⟨hwK, ?_⟩
    rcases (hxr.2 w hxw).isTerminal_or_isIsolate with h | h
    · exact h
    · exfalso
      have hwt' : w ≠ t := hwt
      have h3 := card_N_of_isIsolate hG h
      have hsplit : #((N G A w).filter (· ∈ N G A t)) +
          #((N G A w).filter (fun b => ¬ b ∈ N G A t)) = #(N G A w) :=
        Finset.card_filter_add_card_filter_not _
      have hle : #((N G A w).filter (· ∈ N G A t)) ≤ 1 := by
        have := card_N_inter_le_one hG hwt' (A := A)
        refine le_trans (Finset.card_le_card ?_) this
        intro b hb
        simp only [Finset.mem_filter] at hb
        exact Finset.mem_inter.2 hb
      obtain ⟨b₁, b₂, hb₁, hb₂, h12⟩ := Finset.one_lt_card_iff.1 (by omega :
        1 < #((N G A w).filter (fun b => ¬ b ∈ N G A t)))
      simp only [Finset.mem_filter] at hb₁ hb₂
      exact h12 (hKB1 w hwK b₁ b₂ (mem_N.1 hb₁.1).1 (mem_N.1 hb₂.1).1
        (hAB b₁ (mem_N.1 hb₁.1).2 hb₁.2) (hAB b₂ (mem_N.1 hb₂.1).2 hb₂.2))
  -- terminals on the cycle have an anchor of `N_t` on the cycle
  have hKterm : ∀ y ∈ K, IsTerminal G A y → ∃ x ∈ K, x ∈ N G A y ∧ x ∈ N G A t := by
    intro y hy hyt
    obtain ⟨a₁, a₂, h12, hN⟩ := Finset.card_eq_two.1 (card_N_of_isTerminal hG hyt)
    have ha₁ : a₁ ∈ N G A y := by rw [hN]; simp
    have ha₂ : a₂ ∈ N G A y := by rw [hN]; simp
    by_cases h₁ : a₁ ∈ N G A t
    · exact ⟨a₁, hKadj y hy a₁ (mem_N.1 ha₁).1 (hBN a₁ h₁), ha₁, h₁⟩
    by_cases h₂ : a₂ ∈ N G A t
    · exact ⟨a₂, hKadj y hy a₂ (mem_N.1 ha₂).1 (hBN a₂ h₂), ha₂, h₂⟩
    exact absurd (hKB1 y hy a₁ a₂ (mem_N.1 ha₁).1 (mem_N.1 ha₂).1
      (hAB a₁ (mem_N.1 ha₁).2 h₁) (hAB a₂ (mem_N.1 ha₂).2 h₂)) h12
  -- the cycle contains an anchor
  obtain ⟨x₀, hx₀K, hx₀A⟩ : ∃ x ∈ K, x ∈ A := by
    by_contra hcon
    push Not at hcon
    have hsub : ∀ e ∈ Z.edges, e ∈ (forestGraph G A).edgeSet := by
      intro e he
      have heB := Z.edges_subset_edgeSet he
      induction e using Sym2.ind with
      | mk a b =>
        have ha : a ∈ K := by
          rw [hKdef, List.mem_toFinset]; exact Z.fst_mem_support_of_mem_edges he
        have hb : b ∈ K := by
          rw [hKdef, List.mem_toFinset]; exact Z.snd_mem_support_of_mem_edges he
        exact (SimpleGraph.mem_edgeSet _).2
          ⟨((SimpleGraph.mem_edgeSet _).1 heB).1, hcon a ha, hcon b hb⟩
    exact hAA.2.1 _ (hZ.transfer hsub)
  -- the states: `(x, y)` with `x` an anchor on the cycle and `y ≠ t` a neighbour of `x`
  let D : V × V → Prop := fun p => p.1 ∈ K ∧ p.1 ∈ A ∧ G.Adj p.1 p.2 ∧ p.2 ≠ t
  have hDy : ∀ p, D p → p.2 ∈ K ∧ IsTerminal G A p.2 := fun p hp =>
    (hKanchor p.1 hp.1 hp.2.1).2.2 p.2 hp.2.2.1 hp.2.2.2
  have hDx : ∀ p, D p → p.1 ∈ N G A t ∧ IsRigid G A p.1 := fun p hp =>
    ⟨(hKanchor p.1 hp.1 hp.2.1).1, (hKanchor p.1 hp.1 hp.2.1).2.1⟩
  -- the anchor of `N_t` at a terminal of the cycle, and the third neighbour of an anchor
  let anc : V → V := fun z => Classical.epsilon (fun x => x ∈ N G A z ∧ x ∈ N G A t)
  let oth : V → V → V := fun x y => Classical.epsilon (fun w => G.Adj x w ∧ w ≠ t ∧ w ≠ y)
  have hanc : ∀ z ∈ K, IsTerminal G A z → anc z ∈ K ∧ anc z ∈ N G A z ∧ anc z ∈ N G A t ∧
      ∀ x, x ∈ N G A z → x ∈ N G A t → x = anc z := by
    intro z hz hzt
    obtain ⟨x, hxK, hxz, hxt⟩ := hKterm z hz hzt
    have hspec := Classical.epsilon_spec (p := fun x => x ∈ N G A z ∧ x ∈ N G A t) ⟨x, hxz, hxt⟩
    have hzt' : t ≠ z := fun h => htK (h ▸ hz)
    have huniq : ∀ x', x' ∈ N G A z → x' ∈ N G A t → x' = anc z := fun x' h1 h2 =>
      eq_of_mem_N_inter hG hzt' h2 h1 hspec.2 hspec.1
    exact ⟨(huniq x hxz hxt) ▸ hxK, hspec.1, hspec.2, huniq⟩
  have hoth : ∀ x y, G.Adj x t → G.Adj x y → y ≠ t → G.Adj x (oth x y) ∧ oth x y ≠ t ∧
      oth x y ≠ y ∧ ∀ w, G.Adj x w → w ≠ t → w ≠ y → w = oth x y := by
    intro x y hxt hxy hyt
    have hu := existsUnique_third hG.cubic hxt hxy (Ne.symm hyt)
    have hspec := Classical.epsilon_spec (p := fun w => G.Adj x w ∧ w ≠ t ∧ w ≠ y) hu.exists
    exact ⟨hspec.1, hspec.2.1, hspec.2.2, fun w h1 h2 h3 => hu.unique ⟨h1, h2, h3⟩ hspec⟩
  have hxt : ∀ p, D p → G.Adj p.1 t := fun p hp => (mem_N.1 (hDx p hp).1).1.symm
  -- the two involutions
  let σ' : V × V → V × V := fun p => (anc (mate G A p.2), mate G A p.2)
  let ρ' : V × V → V × V := fun p => (p.1, oth p.1 p.2)
  have hmK : ∀ p, D p → mate G A p.2 ∈ K ∧ IsTerminal G A (mate G A p.2) := by
    intro p hp
    obtain ⟨hyK, hyT⟩ := hDy p hp
    exact ⟨hKcomp p.2 hyK _ (areMates_mate hG hAA hyT).comp_eq, isTerminal_mate hG hAA hyT⟩
  have hσD : ∀ p, D p → D (σ' p) := by
    intro p hp
    obtain ⟨hzK, hzT⟩ := hmK p hp
    obtain ⟨h1, h2, h3, -⟩ := hanc _ hzK hzT
    exact ⟨h1, (mem_N.1 h3).2, (mem_N.1 h2).1.symm, fun h => htK (h ▸ hzK)⟩
  have hρD : ∀ p, D p → D (ρ' p) := by
    intro p hp
    obtain ⟨h1, h2, -, -⟩ := hoth p.1 p.2 (hxt p hp) hp.2.2.1 hp.2.2.2
    exact ⟨hp.1, hp.2.1, h1, h2⟩
  let α := {p : V × V // D p}
  let σ : α → α := fun a => ⟨σ' a.1, hσD a.1 a.2⟩
  let ρ : α → α := fun a => ⟨ρ' a.1, hρD a.1 a.2⟩
  have hσσ : ∀ a, σ (σ a) = a := by
    intro ⟨⟨x, y⟩, hp⟩
    apply Subtype.ext
    obtain ⟨hyK, hyT⟩ := hDy _ hp
    have hmm : mate G A (mate G A y) = y := mate_mate hG hAA hyT
    show (anc (mate G A (mate G A y)), mate G A (mate G A y)) = (x, y)
    rw [hmm]
    have hxy : x ∈ N G A y := mem_N.2 ⟨hp.2.2.1.symm, hp.2.1⟩
    exact Prod.ext ((hanc y hyK hyT).2.2.2 x hxy (hDx _ hp).1).symm rfl
  have hρρ : ∀ a, ρ (ρ a) = a := by
    intro ⟨⟨x, y⟩, hp⟩
    apply Subtype.ext
    obtain ⟨h1, h2, h3, -⟩ := hoth x y (hxt _ hp) hp.2.2.1 hp.2.2.2
    obtain ⟨-, -, -, h4⟩ := hoth x (oth x y) (hxt _ hp) h1 h2
    show (x, oth x (oth x y)) = (x, y)
    rw [← h4 y hp.2.2.1 hp.2.2.2 (Ne.symm h3)]
  have hσf : ∀ a, σ a ≠ a := by
    intro ⟨⟨x, y⟩, hp⟩ h
    have h2 := congrArg (fun a : α => a.1.2) h
    exact (areMates_mate hG hAA (hDy _ hp).2).ne h2.symm
  have hρf : ∀ a, ρ a ≠ a := by
    intro ⟨⟨x, y⟩, hp⟩ h
    have h2 := congrArg (fun a : α => a.1.2) h
    exact (hoth x y (hxt _ hp) hp.2.2.1 hp.2.2.2).2.2.1 h2
  have hπ : ∀ a b : α, a.1.1 = b.1.1 → a = b ∨ b = ρ a := by
    intro ⟨⟨x, y⟩, hp⟩ ⟨⟨x', y'⟩, hp'⟩ h
    simp only at h
    subst h
    obtain ⟨h1, h2, h3, h4⟩ := hoth x y (hxt _ hp) hp.2.2.1 hp.2.2.2
    rcases eq_or_eq_third hG.cubic (hxt _ hp) hp.2.2.1 (Ne.symm hp.2.2.2) h1 h2 h3 hp'.2.2.1
      hp'.2.2.2 with h | h
    · left; exact Subtype.ext (Prod.ext rfl h.symm)
    · right; exact Subtype.ext (Prod.ext rfl h)
  -- the orbit of a state
  obtain ⟨w₀, hw₀⟩ : ∃ w, G.Adj x₀ w ∧ w ≠ t := by
    obtain ⟨w₁, -, -, h1, -, -, -⟩ := hK2 x₀ hx₀K
    exact ⟨w₁, h1.1, fun h => h1.2.2 (h ▸ htB)⟩
  let d₀ : α := ⟨(x₀, w₀), hx₀K, hx₀A, hw₀.1, hw₀.2⟩
  let f : α → α := ρ ∘ σ
  have hfinj : Function.Injective f := by
    intro a b h
    have := congrArg (fun c => σ (ρ c)) h
    simpa [f, hρρ, hσσ] using this
  have : Finite α := Subtype.finite
  have hper : 0 < Function.minimalPeriod f d₀ :=
    Function.minimalPeriod_pos_of_mem_periodicPts (hfinj.mem_periodicPts d₀)
  set n := Function.minimalPeriod f d₀ with hn
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hlt : ∀ i : Fin (k + 1), i.val ∈ Set.Iio n := fun i =>
    Set.mem_Iio.2 (by have := i.isLt; omega)
  let st : Fin (k + 1) → α := fun i => f^[i.val] d₀
  have hst : ∀ i : Fin (k + 1), st (i + 1) = f (st i) := by
    intro i
    have h1 : ((i + 1 : Fin (k + 1)) : ℕ) = (i.val + 1) % n := by
      rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod, hk]
    show f^[((i + 1 : Fin (k + 1)) : ℕ)] d₀ = f (f^[i.val] d₀)
    rw [h1, hn, Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
  refine ⟨k, fun i => (st i).1.1, fun i => (st i).1.2, fun i => mate G A (st i).1.2,
    ?_, ?_, ?_, ?_, ?_⟩
  · -- the anchors are distinct
    intro i j hij
    have hinj := orbit_injOn_of_involutions ρ σ hρρ hσσ hρf hσf (fun a : α => a.1.1) hπ d₀
    exact Fin.ext (hinj (hlt i) (hlt j) hij)
  · intro i
    exact hDx _ (st i).2
  · intro i
    refine ⟨areMates_mate hG hAA (hDy _ (st i).2).2, (st i).2.2.2.1, ?_⟩
    have hx1 : (st (i + 1)).1.1 = anc (mate G A (st i).1.2) := by
      have := congrArg (fun a : α => a.1.1) (hst i)
      exact this
    show G.Adj (st (i + 1)).1.1 (mate G A (st i).1.2)
    rw [hx1]
    obtain ⟨hzK, hzT⟩ := hmK _ (st i).2
    exact (mem_N.1 (hanc _ hzK hzT).2.1).1.symm
  · -- the path components are distinct
    intro i j hij
    have hij' : comp G A (st i).1.2 = comp G A (st j).1.2 := hij
    have hxinj : Function.Injective (fun i => (st i).1.1) := by
      intro i j hij
      have hinj := orbit_injOn_of_involutions ρ σ hρρ hσσ hρf hσf (fun a : α => a.1.1) hπ d₀
      exact Fin.ext (hinj (hlt i) (hlt j) hij)
    obtain ⟨hyiK, hyiT⟩ := hDy _ (st i).2
    obtain ⟨hyjK, hyjT⟩ := hDy _ (st j).2
    have hxN : ∀ l : Fin (k + 1), (st l).1.1 ∈ N G A (st l).1.2 := fun l =>
      mem_N.2 ⟨(st l).2.2.2.1.symm, (st l).2.2.1⟩
    rcases eq_or_areMates_of_comp_eq hyiT hyjT hij' with h | h
    · have e1 := (hanc _ hyiK hyiT).2.2.2 _ (hxN i) (hDx _ (st i).2).1
      have hxj : (st j).1.1 ∈ N G A (st i).1.2 := by rw [h]; exact hxN j
      have e2 := (hanc _ hyiK hyiT).2.2.2 _ hxj (hDx _ (st j).2).1
      exact hxinj (e1.trans e2.symm)
    · have hyj : (st j).1.2 = mate G A (st i).1.2 := h.eq_mate hG hAA
      obtain ⟨hzK, hzT⟩ := hmK _ (st i).2
      have hx1 : (st (i + 1)).1.1 = anc (mate G A (st i).1.2) := by
        have := congrArg (fun a : α => a.1.1) (hst i)
        exact this
      have hxjN : (st j).1.1 ∈ N G A (mate G A (st i).1.2) := by rw [← hyj]; exact hxN j
      have hxj : (st j).1.1 = anc (mate G A (st i).1.2) :=
        (hanc _ hzK hzT).2.2.2 _ hxjN (hDx _ (st j).2).1
      have hji : j = i + 1 := hxinj (hxj.trans hx1.symm)
      have hy1 : (st (i + 1)).1.2 = oth (anc (mate G A (st i).1.2)) (mate G A (st i).1.2) := by
        have := congrArg (fun a : α => a.1.2) (hst i)
        exact this
      have hne := (hoth (anc (mate G A (st i).1.2)) (mate G A (st i).1.2)
        (hxt _ (hσD _ (st i).2)) (hσD _ (st i).2).2.2.1 (hσD _ (st i).2).2.2.2).2.2.1
      rw [← hy1, ← hji] at hne
      exact absurd hyj hne
  · intro i h
    exact htK (hKcomp _ (hDy _ (st i).2).1 t h)

/-- The anchors of a terminal `t` adjacent to two distinct anchors `p, q`: `N_t = {p, q}`. -/
theorem N_eq_pair (hG : IsCubicGirthFive G) {t p q : V} (ht : IsTerminal G A t) (hp : p ∈ N G A t)
    (hq : q ∈ N G A t) (hpq : p ≠ q) : N G A t = {p, q} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  · rw [card_N_of_isTerminal hG ht, Finset.card_pair hpq]

/-- A site with two anchors is in `T`. -/
theorem inT_of_two_anchors (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) {t p q : V}
    (hp : p ∈ N G A t) (hq : q ∈ N G A t) (hpq : p ≠ q) : InT G A t := by
  have htA := hA.not_mem_of_mem_N hp
  have h2 : 2 ≤ (N G A t).card := by
    rw [← Finset.card_pair hpq]
    apply Finset.card_le_card
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> assumption
  have := card_N_add_degree hG htA (A := A)
  exact ⟨htA, by omega⟩

/-- A neighbour of a rigid anchor is not inner. -/
theorem IsRigid.not_isInner {a s : V} (ha : IsRigid G A a) (h : G.Adj a s) : ¬ IsInner G A s :=
  fun hs => hs.not_inT (ha.2 s h)

theorem IsRelay.isTerminal {a w : V} (ha : IsRelay G A a) (h : G.Adj a w) : IsTerminal G A w :=
  ha.2.1 w h

theorem IsRelay.not_isSource {a : V} (ha : IsRelay G A a) : ¬ IsSource G A a := by
  intro hs
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 hs.2
  have hw' : w ∈ (G.neighborFinset a).filter (IsIsolate G A) := by rw [hw]; simp
  simp only [Finset.mem_filter, mem_neighborFinset] at hw'
  exact (ha.2.1 w hw'.1).not_isIsolate hw'.2

theorem IsSource.exists_isolate {a : V} (ha : IsSource G A a) : ∃ w, G.Adj a w ∧ IsIsolate G A w := by
  obtain ⟨w, hw⟩ := Finset.card_eq_one.1 ha.2
  have hw' : w ∈ (G.neighborFinset a).filter (IsIsolate G A) := by rw [hw]; simp
  simp only [Finset.mem_filter, mem_neighborFinset] at hw'
  exact ⟨w, hw'⟩

/-- In a cubic graph a vertex with three distinct neighbours `u₁, u₂, u₃` has no other one. -/
theorem eq_of_three_nbrs (hcubic : ∀ v, G.degree v = 3) {x u₁ u₂ u₃ w : V} (h₁ : G.Adj x u₁)
    (h₂ : G.Adj x u₂) (h₃ : G.Adj x u₃) (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hw : G.Adj x w) : w = u₁ ∨ w = u₂ ∨ w = u₃ := by
  by_cases hw1 : w = u₁
  · exact Or.inl hw1
  rcases eq_or_eq_third hcubic h₁ h₂ h12 h₃ (Ne.symm h13) (Ne.symm h23) hw hw1 with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

section ExchangeData

variable {t : V} {k : ℕ} {x y z : Fin (k + 1) → V}

/-- The neighbours of `x i` in the data of Lemma 3.2: `t`, `y i` and `z (i - 1)`. -/
theorem exchange_nbr (hG : IsCubicGirthFive G) (hxN : ∀ i, x i ∈ N G A t ∧ IsRigid G A (x i))
    (hyz : ∀ i, AreMates G A (y i) (z i) ∧ G.Adj (x i) (y i) ∧ G.Adj (x (i + 1)) (z i))
    (hP : Function.Injective (fun i => comp G A (y i))) (ht' : ∀ i, comp G A (y i) ≠ comp G A t)
    (i : Fin (k + 1)) {w : V} (hw : G.Adj (x i) w) : w = t ∨ w = y i ∨ w = z (i - 1) := by
  have hxt : G.Adj (x i) t := (mem_N.1 (hxN i).1).1.symm
  have hyt : y i ≠ t := fun h => ht' i (by rw [h])
  have hz : G.Adj (x i) (z (i - 1)) := by
    have := (hyz (i - 1)).2.2
    rwa [sub_add_cancel] at this
  have hzt : z (i - 1) ≠ t := fun h => ht' (i - 1) (by rw [(hyz (i - 1)).1.comp_eq, h])
  have hyz' : y i ≠ z (i - 1) := by
    intro h
    have hc : comp G A (y i) = comp G A (y (i - 1)) := by rw [h, (hyz (i - 1)).1.comp_eq]
    have hii := hP hc
    rw [← hii] at h
    exact (hyz i).1.ne h
  by_cases hwt : w = t
  · exact Or.inl hwt
  exact Or.inr (eq_or_eq_third hG.cubic hxt (hyz i).2.1 (Ne.symm hyt) hz hzt (Ne.symm hyz') hw hwt)

/-- For `k ≥ 1` the anchors `x i` of Lemma 3.2 are not relays. -/
theorem exchange_not_isRelay (hG : IsCubicGirthFive G)
    (hxN : ∀ i, x i ∈ N G A t ∧ IsRigid G A (x i))
    (hyz : ∀ i, AreMates G A (y i) (z i) ∧ G.Adj (x i) (y i) ∧ G.Adj (x (i + 1)) (z i))
    (hP : Function.Injective (fun i => comp G A (y i))) (ht' : ∀ i, comp G A (y i) ≠ comp G A t)
    (hk : 1 ≤ k) (i : Fin (k + 1)) : ¬ IsRelay G A (x i) := by
  rintro ⟨-, -, t₁, t₂, h₁, h₂, hm⟩
  have hi : i - 1 ≠ i := by
    intro h
    rw [sub_eq_self, Fin.one_eq_zero_iff] at h
    omega
  have hzc : comp G A (z (i - 1)) = comp G A (y (i - 1)) := (hyz (i - 1)).1.comp_eq.symm
  have hne : comp G A (y i) ≠ comp G A (y (i - 1)) := fun h => hi (hP h).symm
  have hc : ∀ u ∈ ({t, y i, z (i - 1)} : Finset V), ∀ u' ∈ ({t, y i, z (i - 1)} : Finset V),
      comp G A u = comp G A u' → u = u' := by
    intro u hu u' hu' h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hu'
    rcases hu with rfl | rfl | rfl <;> rcases hu' with rfl | rfl | rfl
    all_goals first
      | rfl
      | exact absurd h (ht' i)
      | exact absurd h.symm (ht' i)
      | exact absurd (h.trans hzc) (ht' (i - 1)).symm
      | exact absurd (hzc.symm.trans h) (ht' (i - 1))
      | exact absurd (h.trans hzc) hne
      | exact absurd (hzc.symm.trans h) (Ne.symm hne)
  have hmem : ∀ w, G.Adj (x i) w → w ∈ ({t, y i, z (i - 1)} : Finset V) := by
    intro w hw
    rcases exchange_nbr hG hxN hyz hP ht' i hw with h | h | h <;> simp [h]
  exact hm.ne (hc t₁ (hmem t₁ h₁) t₂ (hmem t₂ h₂) hm.comp_eq)

end ExchangeData

/-- **Lemma 3.2 (exchange).** -/
theorem exchange (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {t : V} (ht : InT G A t)
    (hrig : (∀ a ∈ N G A t, IsRigid G A a) ∨
      (IsIsolate G A t ∧ ∃ r ∈ N G A t, (∀ a ∈ N G A t, a ≠ r → IsRigid G A a) ∧
        ((G.neighborFinset r).filter (IsInner G A)).card = 1)) :
    ∃ k : ℕ, ∃ x y z : Fin (k + 1) → V,
      Function.Injective x ∧ (∀ i, x i ∈ N G A t ∧ IsRigid G A (x i)) ∧
      (∀ i, AreMates G A (y i) (z i) ∧ G.Adj (x i) (y i) ∧ G.Adj (x (i + 1)) (z i)) ∧
      Function.Injective (fun i => comp G A (y i)) ∧ (∀ i, comp G A (y i) ≠ comp G A t) := by
  have hAA : IsAnchorSet G A := hA.1
  have htA : t ∉ A := ht.1
  have hNA : N G A t ⊆ A := N_subset t
  have hN2 : 2 ≤ (N G A t).card := by
    have := card_N_add_degree hG htA (A := A)
    have := ht.2
    omega
  -- a site `u ≠ t` all of whose anchors are in `N_t` is inner
  have hsite : ∀ u, u ∉ A → u ≠ t → (∀ b ∈ A, G.Adj u b → b ∈ N G A t) →
      ∃ a ∈ N G A t, IsInner G A u ∧ G.Adj u a := by
    intro u huA hut hall
    obtain ⟨a, ha⟩ := hAA.N_nonempty hG huA
    have hsub : N G A u ⊆ N G A t := fun b hb => hall b (mem_N.1 hb).2 (mem_N.1 hb).1
    have h1 : (N G A u).card ≤ 1 := by
      have := card_N_inter_le_one hG hut (A := A)
      rwa [Finset.inter_eq_left.2 hsub] at this
    have := card_N_add_degree hG huA (A := A)
    have := Finset.card_pos.2 ⟨a, ha⟩
    exact ⟨a, hsub ha, ⟨huA, by omega⟩, (mem_N.1 ha).1⟩
  have hBNcard : (A \ N G A t).card = A.card - (N G A t).card := Finset.card_sdiff_of_subset hNA
  have hNle : (N G A t).card ≤ A.card := Finset.card_le_card hNA
  rcases hrig with hall | ⟨hiso, r, hr, hrig, hinn⟩
  · -- the first case: `B = (A \ N_t) ∪ {t}`
    refine exchange_core hG hA (insert t (A \ N G A t)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_sdiff] at ha hb
      rcases ha with rfl | ⟨haA, haN⟩ <;> rcases hb with rfl | ⟨hbA, hbN⟩
      · exact G.loopless.irrefl _ hab
      · exact hbN (mem_N.2 ⟨hab, hbA⟩)
      · exact haN (mem_N.2 ⟨hab.symm, haA⟩)
      · exact hAA.1 a haA b hbA hab
    · calc (insert t (A \ N G A t)).card ≤ (A \ N G A t).card + 1 := Finset.card_insert_le _ _
        _ < A.card := by omega
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_sdiff, not_or, not_and, not_not] at hu
      obtain ⟨hut, huA⟩ := hu
      by_cases huA' : u ∈ A
      · exact ⟨t, Finset.mem_insert_self _ _, (mem_N.1 (huA huA')).1.symm⟩
      by_cases hex : ∃ b ∈ A, G.Adj u b ∧ b ∉ N G A t
      · obtain ⟨b, hbA, hub, hbN⟩ := hex
        exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨hbA, hbN⟩), hub⟩
      push Not at hex
      obtain ⟨a, ha, hinner, hua⟩ := hsite u huA' hut hex
      exact absurd hinner ((hall a ha).not_isInner hua.symm)
    · intro a ha haN
      exact Finset.mem_insert_of_mem (Finset.mem_sdiff.2 ⟨ha, haN⟩)
    · exact Finset.mem_insert_self _ _
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_sdiff, not_or, not_and, not_not]
      exact ⟨fun h => htA (h ▸ hNA ha), fun _ => ha⟩
    · intro x hx hnr
      exact absurd (hall x hx) hnr
    · intro s a hs ha hsa
      exact absurd hs ((hall a ha).not_isInner hsa.symm)
  · -- the second case: `B = (A \ N_t) ∪ {t, v}`
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 hinn
    have hvmem : v ∈ (G.neighborFinset r).filter (IsInner G A) := by rw [hv]; simp
    simp only [Finset.mem_filter, mem_neighborFinset] at hvmem
    obtain ⟨hrv, hvinn⟩ := hvmem
    have hvuniq : ∀ s, G.Adj r s → IsInner G A s → s = v := by
      intro s hs hsi
      have : s ∈ (G.neighborFinset r).filter (IsInner G A) := by simp [hs, hsi]
      rw [hv] at this
      simpa using this
    have hvA : v ∉ A := hvinn.1
    have hNv : ∀ b ∈ A, G.Adj v b → b = r := by
      intro b hb hvb
      have h1 := card_N_of_isInner hG hvinn
      exact Finset.card_le_one.1 h1.le b (mem_N.2 ⟨hvb, hb⟩) r (mem_N.2 ⟨hrv.symm, hNA hr⟩)
    have htv : t ≠ v := fun h => by
      have := hiso.2; rw [h, hvinn.2] at this; exact absurd this (by norm_num)
    have hrt : G.Adj r t := (mem_N.1 hr).1.symm
    refine exchange_core hG hA (insert t (insert v (A \ N G A t))) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro a ha b hb hab
      simp only [Finset.mem_insert, Finset.mem_sdiff] at ha hb
      have key : ∀ b, b ∈ A → b ∉ N G A t → ¬ G.Adj v b := fun b hbA hbN hvb =>
        hbN ((hNv b hbA hvb) ▸ hr)
      rcases ha with rfl | rfl | ⟨haA, haN⟩ <;> rcases hb with rfl | rfl | ⟨hbA, hbN⟩
      · exact G.loopless.irrefl _ hab
      · exact hG.not_triangle hrt hab hrv.symm
      · exact hbN (mem_N.2 ⟨hab, hbA⟩)
      · exact hG.not_triangle hrt hab.symm hrv.symm
      · exact G.loopless.irrefl _ hab
      · exact key b hbA hbN hab
      · exact haN (mem_N.2 ⟨hab.symm, haA⟩)
      · exact key a haA haN hab.symm
      · exact hAA.1 a haA b hbA hab
    · have h3 := card_N_of_isIsolate hG hiso
      calc (insert t (insert v (A \ N G A t))).card ≤ (A \ N G A t).card + 1 + 1 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) 1)
        _ < A.card := by omega
    · intro u hu
      simp only [Finset.mem_insert, Finset.mem_sdiff, not_or, not_and, not_not] at hu
      obtain ⟨hut, huv, huA⟩ := hu
      by_cases huA' : u ∈ A
      · exact ⟨t, Finset.mem_insert_self _ _, (mem_N.1 (huA huA')).1.symm⟩
      by_cases hex : ∃ b ∈ A, G.Adj u b ∧ b ∉ N G A t
      · obtain ⟨b, hbA, hub, hbN⟩ := hex
        exact ⟨b, by simp [hbA, hbN], hub⟩
      push Not at hex
      obtain ⟨a, ha, hinner, hua⟩ := hsite u huA' hut hex
      by_cases har : a = r
      · subst har
        exact absurd (hvuniq u hua.symm hinner) huv
      · exact absurd hinner ((hrig a ha har).not_isInner hua.symm)
    · intro a ha haN
      simp [ha, haN]
    · exact Finset.mem_insert_self _ _
    · intro a ha
      simp only [Finset.mem_insert, Finset.mem_sdiff, not_or, not_and, not_not]
      exact ⟨fun h => htA (h ▸ hNA ha), fun h => hvA (h ▸ hNA ha), fun _ => ha⟩
    · intro x hx hnr
      have hxr : x = r := by
        by_contra h
        exact hnr (hrig x hx h)
      subst hxr
      exact ⟨t, Finset.mem_insert_self _ _, v, by simp, htv, hrt, hrv⟩
    · intro s a hs ha hsa
      by_cases har : a = r
      · subst har
        rw [hvuniq s hsa.symm hs]
        simp
      · exact absurd hs ((hrig a ha har).not_isInner hsa.symm)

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
  rcases exchange_nbr hG hxN hyz hP ht' i hw with h | h | h
  · exact absurd h hwt
  · exact h ▸ (hyz i).1.1
  · exact h ▸ (hyz (i - 1)).1.2.1

/-- **Lemma 3.3 (a)**. -/
theorem locks_a (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {t x y : V}
    (ht : IsTerminal G A t) (hxy : x ≠ y) (hN : N G A t = {x, y}) (hx : IsRigid G A x)
    (hy : IsRigid G A y) :
    (IsEntry G A x t ∨ IsEntry G A y t) ∨
      ((∀ w, G.Adj x w → IsTerminal G A w) ∧ (∀ w, G.Adj y w → IsTerminal G A w) ∧
        (∀ w, G.Adj x w → w ≠ t → ∃ w', G.Adj y w' ∧ w' ≠ t ∧ AreMates G A w w') ∧
        (∀ w', G.Adj y w' → w' ≠ t → ∃ w, G.Adj x w ∧ w ≠ t ∧ AreMates G A w w') ∧
        ¬ IsRelay G A x ∧ ¬ IsRelay G A y) := by
  have hall : ∀ a ∈ N G A t, IsRigid G A a := by
    intro a ha
    rw [hN] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hx
    · exact hy
  obtain ⟨k, x', y', z', hx', hxN', hyz', hP', ht''⟩ := exchange hG hA ht.inT (Or.inl hall)
  have hmemxy : ∀ i, x' i = x ∨ x' i = y := by
    intro i
    have := (hxN' i).1
    rw [hN] at this
    simpa using this
  have hk : k + 1 ≤ 2 := by
    have := Finset.card_le_card_of_injOn (s := (univ : Finset (Fin (k + 1))))
      (t := ({x, y} : Finset V)) x' (fun i _ => by
        rcases hmemxy i with h | h <;> simp [h]) (hx'.injOn)
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_pair hxy] at this
    exact this
  have hterm : ∀ i w, G.Adj (x' i) w → IsTerminal G A w := by
    intro i w hw
    by_cases hwt : w = t
    · exact hwt ▸ ht
    · exact exchange_terminal hG hA ht.inT (Or.inl hall) hx' hxN' hyz' hP' ht'' i hw hwt
  have hyt : ∀ i, y' i ≠ t := fun i h => ht'' i (by rw [h])
  have hzt : ∀ i, z' i ≠ t := fun i h => ht'' i (by rw [(hyz' i).1.comp_eq, h])
  rcases Nat.lt_or_ge k 1 with hk0 | hk1
  · -- `k = 0`: `x' 0` is a relay with entry `t`
    obtain rfl : k = 0 := by omega
    left
    have hentry : IsEntry G A (x' 0) t := by
      refine ⟨⟨(hxN' 0).2, hterm 0, y' 0, z' 0, (hyz' 0).2.1, ?_, (hyz' 0).1⟩,
        (mem_N.1 (hxN' 0).1).1.symm, ?_⟩
      · have h := (hyz' 0).2.2
        rwa [show (0 : Fin (0 + 1)) + 1 = 0 from rfl] at h
      · rintro ⟨t', ht'a, hm⟩
        rcases exchange_nbr hG hxN' hyz' hP' ht'' 0 ht'a with h | h | h
        · exact hm.ne h.symm
        · exact ht'' 0 (by rw [← h, hm.comp_eq])
        · exact ht'' (0 - 1) (by rw [(hyz' (0 - 1)).1.comp_eq, ← h, hm.comp_eq])
    rcases hmemxy 0 with h | h
    · exact Or.inl (h ▸ hentry)
    · exact Or.inr (h ▸ hentry)
  · obtain rfl : k = 1 := by omega
    right
    -- the right alternative for the ordered pair `(x' i, x' (i + 1))`
    have hpair : ∀ i : Fin 2,
        (∀ w, G.Adj (x' i) w → w ≠ t → ∃ w', G.Adj (x' (i + 1)) w' ∧ w' ≠ t ∧ AreMates G A w w') ∧
        (∀ w', G.Adj (x' (i + 1)) w' → w' ≠ t → ∃ w, G.Adj (x' i) w ∧ w ≠ t ∧
          AreMates G A w w') := by
      intro i
      have hii : i + 1 + 1 = i := by fin_cases i <;> rfl
      have hi1 : i - 1 = i + 1 := by fin_cases i <;> rfl
      have hi2 : i + 1 - 1 = i := by fin_cases i <;> rfl
      refine ⟨fun w hw hwt => ?_, fun w' hw' hw't => ?_⟩
      · rcases exchange_nbr hG hxN' hyz' hP' ht'' i hw with h | h | h
        · exact absurd h hwt
        · exact ⟨z' i, (hyz' i).2.2, hzt i, h ▸ (hyz' i).1⟩
        · rw [hi1] at h
          exact ⟨y' (i + 1), (hyz' (i + 1)).2.1, hyt _, h ▸ (hyz' (i + 1)).1.symm⟩
      · rcases exchange_nbr hG hxN' hyz' hP' ht'' (i + 1) hw' with h | h | h
        · exact absurd h hw't
        · refine ⟨z' (i + 1), ?_, hzt _, h ▸ (hyz' (i + 1)).1.symm⟩
          have := (hyz' (i + 1)).2.2
          rwa [hii] at this
        · rw [hi2] at h
          exact ⟨y' i, (hyz' i).2.1, hyt i, h ▸ (hyz' i).1⟩
    have hnr : ∀ i, ¬ IsRelay G A (x' i) :=
      exchange_not_isRelay hG hxN' hyz' hP' ht'' le_rfl
    -- `x = x' i` and `y = x' (i + 1)` for some `i`
    obtain ⟨i, hix, hiy⟩ : ∃ i : Fin 2, x' i = x ∧ x' (i + 1) = y := by
      have h01 : x' 0 ≠ x' 1 := fun h => absurd (hx' h) (by decide)
      rcases hmemxy 0 with h0 | h0 <;> rcases hmemxy 1 with h1 | h1
      · exact absurd (h0.trans h1.symm) h01
      · exact ⟨0, h0, h1⟩
      · exact ⟨1, h1, h0⟩
      · exact absurd (h0.trans h1.symm) h01
    obtain ⟨h1, h2⟩ := hpair i
    subst hix hiy
    exact ⟨hterm i, hterm (i + 1), h1, h2, hnr i, hnr (i + 1)⟩

/-- **Lemma 3.3 (b)**. -/
theorem locks_b (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {t x y : V}
    (ht : IsTerminal G A t) (hxy : x ≠ y) (hN : N G A t = {x, y}) (hx : IsRigid G A x)
    (hy : IsRigid G A y)
    (h : (∃ w, G.Adj x w ∧ IsIsolate G A w) ∨ (IsRelay G A x ∧ IsOutgoing G A x t)) :
    IsEntry G A y t := by
  rcases locks_a hG hA ht hxy hN hx hy with (hex | hey) | ⟨hxt, -, -, -, hnx, -⟩
  · exfalso
    rcases h with ⟨w, hw, hwi⟩ | ⟨-, hout⟩
    · exact (hex.1.isTerminal hw).not_isIsolate hwi
    · rcases hout.2.2 with hs | ⟨-, hm⟩
      · exact hex.1.not_isSource hs
      · exact hex.2.2 hm
  · exact hey
  · exfalso
    rcases h with ⟨w, hw, hwi⟩ | ⟨hr, -⟩
    · exact (hxt w hw).not_isIsolate hwi
    · exact hnx hr

/-- **Lemma 3.3 (c)**. -/
theorem locks_c (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {t r : V}
    (ht : IsIsolate G A t) (hr : r ∈ N G A t) (hrig : ∀ a ∈ N G A t, a ≠ r → IsRigid G A a)
    (hinner : ((G.neighborFinset r).filter (IsInner G A)).card ≤ 1) :
    ∃ v ∈ N G A t, IsSource G A v := by
  have hAA : IsAnchorSet G A := hA.1
  have hcase : (∀ a ∈ N G A t, IsRigid G A a) ∨
      (IsIsolate G A t ∧ ∃ r ∈ N G A t, (∀ a ∈ N G A t, a ≠ r → IsRigid G A a) ∧
        ((G.neighborFinset r).filter (IsInner G A)).card = 1) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hinner with h0 | h1
    · left
      intro a ha
      by_cases har : a = r
      · subst har
        refine ⟨N_subset t ha, fun w hw => ?_⟩
        rcases isInner_or_inT hAA (hAA.not_mem_of_adj (N_subset t ha) hw) with hi | hi
        · have : w ∈ (G.neighborFinset a).filter (IsInner G A) := by simp [hw, hi]
          rw [Finset.card_eq_zero.1 h0] at this
          simp at this
        · exact hi
      · exact hrig a ha har
    · exact Or.inr ⟨ht, r, hr, hrig, h1⟩
  obtain ⟨k, x, y, z, hx, hxN, hyz, hP, ht'⟩ := exchange hG hA ht.inT hcase
  refine ⟨x 0, (hxN 0).1, (hxN 0).2, ?_⟩
  rw [Finset.card_eq_one]
  refine ⟨t, ?_⟩
  ext w
  simp only [Finset.mem_filter, mem_neighborFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨hw, hwi⟩
    by_contra hwt
    exact (exchange_terminal hG hA ht.inT hcase hx hxN hyz hP ht' 0 hw hwt).not_isIsolate hwi
  · rintro rfl
    exact ⟨(mem_N.1 (hxN 0).1).1.symm, ht⟩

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

/-! ### Sources, relays and entries -/

theorem IsSource.isRigid {a : V} (h : IsSource G A a) : IsRigid G A a := h.1

theorem isRigid_of_source_or_relay {a : V} (h : IsSource G A a ∨ IsRelay G A a) :
    IsRigid G A a := h.elim (·.1) (·.1)

/-- A relay has only one entry. -/
theorem IsEntry.unique (hG : IsCubicGirthFive G) {a t t' : V} (h : IsEntry G A a t)
    (h' : IsEntry G A a t') : t = t' := by
  obtain ⟨⟨-, -, t₁, t₂, h₁, h₂, hm⟩, ht, hn⟩ := h
  obtain ⟨-, ht', hn'⟩ := h'
  have hne : ∀ s, G.Adj a s → (¬ ∃ s', G.Adj a s' ∧ AreMates G A s s') → s ≠ t₁ ∧ s ≠ t₂ := by
    intro s _ hs
    refine ⟨fun h => hs ⟨t₂, h₂, h ▸ hm⟩, fun h => hs ⟨t₁, h₁, h ▸ hm.symm⟩⟩
  obtain ⟨h1, h2⟩ := hne t ht hn
  obtain ⟨h1', h2'⟩ := hne t' ht' hn'
  exact (existsUnique_third hG.cubic h₁ h₂ hm.ne).unique ⟨ht, h1, h2⟩ ⟨ht', h1', h2'⟩

open Classical in
/-- A source or a relay has exactly two outgoing terminals. -/
theorem card_outgoing (hG : IsCubicGirthFive G) (hA : IsAnchorSet G A) {v : V}
    (hv : IsSource G A v ∨ IsRelay G A v) :
    (univ.filter (fun t => IsOutgoing G A v t)).card = 2 := by
  rcases hv with hs | hr
  · have heq : univ.filter (fun t => IsOutgoing G A v t) =
        (G.neighborFinset v).filter (IsTerminal G A) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_neighborFinset]
      exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Or.inl hs⟩⟩
    rw [heq]
    have hsplit : #((G.neighborFinset v).filter (IsTerminal G A)) +
        #((G.neighborFinset v).filter (fun w => ¬ IsTerminal G A w)) = #(G.neighborFinset v) :=
      Finset.card_filter_add_card_filter_not _
    have hneg : (G.neighborFinset v).filter (fun w => ¬ IsTerminal G A w) =
        (G.neighborFinset v).filter (IsIsolate G A) := by
      apply Finset.filter_congr
      intro w hw
      rw [mem_neighborFinset] at hw
      rcases (hs.1.2 w hw).isTerminal_or_isIsolate with h | h
      · exact ⟨fun h' => absurd h h', fun h' => absurd h' h.not_isIsolate⟩
      · exact ⟨fun _ => h, fun _ h' => h'.not_isIsolate h⟩
    rw [hneg, hs.2, card_neighborFinset_eq_degree, hG.cubic] at hsplit
    omega
  · obtain ⟨-, hterm, t₁, t₂, h₁, h₂, hm⟩ := id hr
    have heq : univ.filter (fun t => IsOutgoing G A v t) = {t₁, t₂} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hw, -, hor⟩
        rcases hor with hs | ⟨-, w', hw', hmw⟩
        · exact absurd hs hr.not_isSource
        by_contra hne
        push Not at hne
        rcases eq_of_three_nbrs hG.cubic h₁ h₂ hw hm.ne (Ne.symm hne.1) (Ne.symm hne.2) hw'
          with h | h | h
        · subst h
          exact hne.2 (hmw.symm.unique hG hA hm)
        · subst h
          exact hne.1 (hmw.symm.unique hG hA hm.symm)
        · exact hmw.ne h.symm
      · rintro (rfl | rfl)
        · exact ⟨h₁, hterm _ h₁, Or.inr ⟨hr, t₂, h₂, hm⟩⟩
        · exact ⟨h₂, hterm _ h₂, Or.inr ⟨hr, t₁, h₁, hm.symm⟩⟩
    rw [heq, Finset.card_pair hm.ne]

/-- The step of Lemma 3.4: an anchor reached from a source or relay is a relay, entered
through its entry (Lemma 3.3 (b)). -/
theorem entry_of_outgoing (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) {v t w : V}
    (hv : IsSource G A v ∨ IsRelay G A v) (ht : IsOutgoing G A v t) (hw : w ∈ N G A t)
    (hwv : w ≠ v) (hwr : IsRigid G A w) : IsEntry G A w t := by
  have hvr := isRigid_of_source_or_relay hv
  have hvN : v ∈ N G A t := mem_N.2 ⟨ht.1.symm, hvr.1⟩
  have hN := N_eq_pair hG ht.2.1 hvN hw (Ne.symm hwv)
  refine locks_b hG hA ht.2.1 (Ne.symm hwv) hN hvr hwr ?_
  rcases hv with hs | hr
  · exact Or.inl hs.exists_isolate
  · exact Or.inr ⟨hr, ht⟩

/-- **Lemma 3.4 (propagation)**, first part: all elements of `R` are sources or relays. -/
theorem propagation_mem (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (I : V → V → Prop)
    {R₀ : Set V} (hR₀ : ∀ v ∈ R₀, IsSource G A v ∨ IsRelay G A v) {v : V}
    (hv : PropReach G A I R₀ v) : IsSource G A v ∨ IsRelay G A v := by
  induction hv with
  | base h => exact hR₀ _ h
  | step _ ht hw hwv hwr _ _ ih => exact Or.inr (entry_of_outgoing hG hA ih ht hw hwv hwr).1

/-- The counting data of Lemma 3.4: the outgoing pairs, the stops, and the map sending a pair
that is not a stop to the anchor it leads to. -/
theorem propagation_count (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (I : V → V → Prop)
    {R₀ : Set V} (hR₀ : ∀ v ∈ R₀, IsSource G A v ∨ IsRelay G A v) :
    ∃ (Rf : Finset V) (Of Sf : Finset (V × V)) (f : V × V → V),
      {v | PropReach G A I R₀ v}.ncard = #Rf ∧
      {p : V × V | IsStop G A I R₀ p.1 p.2}.ncard = #Sf ∧
      (∀ v, v ∈ Rf ↔ PropReach G A I R₀ v) ∧
      #Of = 2 * #Rf ∧ Sf ⊆ Of ∧
      Set.MapsTo f ↑(Of \ Sf) ↑Rf ∧ Set.InjOn f ↑(Of \ Sf) ∧
      (∀ p ∈ Of \ Sf, IsRelay G A (f p)) ∧
      (∀ w, PropReach G A I R₀ w → w ∉ R₀ → ∃ p ∈ Of \ Sf, f p = w) := by
  classical
  have hmem := fun v (hv : PropReach G A I R₀ v) => propagation_mem hG hA I hR₀ hv
  set Rf : Finset V := univ.filter (PropReach G A I R₀) with hRf
  set Of : Finset (V × V) := (univ ×ˢ Rf).filter (fun p => IsOutgoing G A p.2 p.1) with hOf
  set Sf : Finset (V × V) := univ.filter (fun p => IsStop G A I R₀ p.1 p.2) with hSf
  have hRmem : ∀ v, v ∈ Rf ↔ PropReach G A I R₀ v := fun v => by simp [hRf]
  have hOmem : ∀ p, p ∈ Of ↔ PropReach G A I R₀ p.2 ∧ IsOutgoing G A p.2 p.1 := fun p => by
    simp [hOf, hRf]
  have hSmem : ∀ p, p ∈ Sf ↔ IsStop G A I R₀ p.1 p.2 := fun p => by simp [hSf]
  let f : V × V → V := fun p =>
    if h : ∃ w, w ∈ N G A p.1 ∧ w ≠ p.2 then Classical.choose h else p.2
  -- the anchor reached through a pair that is not a stop
  have hf : ∀ p ∈ Of \ Sf, f p ∈ N G A p.1 ∧ f p ≠ p.2 ∧ PropReach G A I R₀ (f p) ∧
      IsEntry G A (f p) p.1 := by
    intro p hp
    rw [Finset.mem_sdiff, hOmem, hSmem] at hp
    obtain ⟨⟨hR, hout⟩, hnS⟩ := hp
    have hvN : p.2 ∈ N G A p.1 :=
      mem_N.2 ⟨hout.1.symm, (isRigid_of_source_or_relay (hmem _ hR)).1⟩
    obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (by rw [card_N_of_isTerminal hG hout.2.1]; omega)
      p.2
    have hex : ∃ w, w ∈ N G A p.1 ∧ w ≠ p.2 := ⟨w, hw, hwv⟩
    have hspec : f p ∈ N G A p.1 ∧ f p ≠ p.2 := by
      have hfp : f p = Classical.choose hex := dite_eq_left hex
      rw [hfp]
      exact Classical.choose_spec hex
    have hall : IsRigid G A (f p) ∧ I p.1 p.2 ∧ I p.1 (f p) := by
      by_contra hcon
      exact hnS ⟨hR, hout, f p, hspec.1, hspec.2, by tauto⟩
    exact ⟨hspec.1, hspec.2, PropReach.step hR hout hspec.1 hspec.2 hall.1 hall.2.1 hall.2.2,
      entry_of_outgoing hG hA (hmem _ hR) hout hspec.1 hspec.2 hall.1⟩
  refine ⟨Rf, Of, Sf, f, ?_, ?_, hRmem, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [hRf]
  · rw [← Set.ncard_coe_finset]
    congr 1
    ext p
    simp [hSf]
  · rw [hOf, Finset.card_filter, Finset.sum_product_right]
    have h2 : ∀ v ∈ Rf, (∑ x ∈ (univ : Finset V),
        if IsOutgoing G A (x, v).2 (x, v).1 then 1 else 0) = 2 := by
      intro v hv
      rw [← Finset.card_filter]
      exact card_outgoing hG hA.1 (hmem v ((hRmem v).1 hv))
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  · intro p hp
    rw [hSmem] at hp
    exact (hOmem p).2 ⟨hp.1, hp.2.1⟩
  · intro p hp
    exact (hRmem _).2 (hf p hp).2.2.1
  · intro p hp q hq hpq
    obtain ⟨hpN, hpv, -, hpe⟩ := hf p hp
    obtain ⟨hqN, hqv, -, hqe⟩ := hf q hq
    have h1 : p.1 = q.1 := hpe.unique hG (hpq ▸ hqe)
    have hq' : q ∈ Of := (Finset.mem_sdiff.1 hq).1
    have hp' : p ∈ Of := (Finset.mem_sdiff.1 hp).1
    rw [hOmem] at hp' hq'
    have hN := N_eq_pair hG hp'.2.2.1
      (mem_N.2 ⟨hp'.2.1.symm, (isRigid_of_source_or_relay (hmem _ hp'.1)).1⟩) hpN (Ne.symm hpv)
    have hq2 : q.2 ∈ N G A p.1 := by
      rw [h1]
      exact mem_N.2 ⟨hq'.2.1.symm, (isRigid_of_source_or_relay (hmem _ hq'.1)).1⟩
    rw [hN] at hq2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq2
    rcases hq2 with h | h
    · exact Prod.ext h1 h.symm
    · exact absurd (hpq.symm.trans h.symm) hqv
  · intro p hp
    exact (hf p hp).2.2.2.1
  · intro w hw hwR
    cases hw with
    | base h => exact absurd h hwR
    | @step v t _ hv ht hwN hwv hwr hI hI' =>
      refine ⟨(t, v), ?_, ?_⟩
      · rw [Finset.mem_sdiff, hOmem, hSmem]
        refine ⟨⟨hv, ht⟩, ?_⟩
        rintro ⟨-, -, w', hw', hw'v, hbad⟩
        have hN := N_eq_pair hG ht.2.1
          (mem_N.2 ⟨ht.1.symm, (isRigid_of_source_or_relay (hmem _ hv)).1⟩) hwN (Ne.symm hwv)
        rw [hN] at hw'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
        rcases hw' with h | h
        · exact hw'v h
        · subst h
          rcases hbad with h | h | h
          · exact h hwr
          · exact h hI
          · exact h hI'
      · have hp : (t, v) ∈ Of \ Sf := by
          rw [Finset.mem_sdiff, hOmem, hSmem]
          refine ⟨⟨hv, ht⟩, ?_⟩
          rintro ⟨-, -, w', hw', hw'v, hbad⟩
          have hN := N_eq_pair hG ht.2.1
            (mem_N.2 ⟨ht.1.symm, (isRigid_of_source_or_relay (hmem _ hv)).1⟩) hwN (Ne.symm hwv)
          rw [hN] at hw'
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw'
          rcases hw' with h | h
          · exact hw'v h
          · subst h
            rcases hbad with h | h | h
            · exact h hwr
            · exact h hI
            · exact h hI'
        obtain ⟨hfN, hfv, -, -⟩ := hf _ hp
        have hN := N_eq_pair hG ht.2.1
          (mem_N.2 ⟨ht.1.symm, (isRigid_of_source_or_relay (hmem _ hv)).1⟩) hwN (Ne.symm hwv)
        rw [hN] at hfN
        simp only [Finset.mem_insert, Finset.mem_singleton] at hfN
        rcases hfN with h | h
        · exact absurd h hfv
        · exact h

/-- **Lemma 3.4 (propagation)**: the number of stops is at least `|R|`. -/
theorem propagation_card (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (I : V → V → Prop)
    {R₀ : Set V} (hR₀ : ∀ v ∈ R₀, IsSource G A v ∨ IsRelay G A v) :
    {v | PropReach G A I R₀ v}.ncard ≤ {p : V × V | IsStop G A I R₀ p.1 p.2}.ncard := by
  obtain ⟨Rf, Of, Sf, f, hR, hS, -, hO, hSO, hmaps, hinj, -, -⟩ := propagation_count hG hA I hR₀
  rw [hR, hS]
  have h1 := Finset.card_le_card_of_injOn f hmaps hinj
  have h2 := Finset.card_sdiff_of_subset hSO
  have h3 := Finset.card_le_card hSO
  omega

/-- **Lemma 3.4 (propagation)**: if `R₀` consists of sources, the number of stops is exactly
`|R| + |R₀|`. -/
theorem propagation_card_sources (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A)
    (I : V → V → Prop) {R₀ : Set V} (hR₀ : ∀ v ∈ R₀, IsSource G A v) :
    {p : V × V | IsStop G A I R₀ p.1 p.2}.ncard = {v | PropReach G A I R₀ v}.ncard + R₀.ncard := by
  classical
  obtain ⟨Rf, Of, Sf, f, hR, hS, hRmem, hO, hSO, hmaps, hinj, hrel, hsurj⟩ :=
    propagation_count hG hA I (fun v hv => Or.inl (hR₀ v hv))
  rw [hR, hS]
  set R₀f : Finset V := univ.filter (· ∈ R₀) with hR₀f
  have hR₀card : R₀.ncard = #R₀f := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext v
    simp [hR₀f]
  have hsub : R₀f ⊆ Rf := fun v hv => (hRmem v).2 (PropReach.base (by simpa [hR₀f] using hv))
  have hbij : #(Of \ Sf) = #(Rf \ R₀f) := by
    apply Finset.card_nbij f
    · intro p hp
      refine Finset.mem_sdiff.2 ⟨hmaps hp, fun h => ?_⟩
      exact (hrel p hp).not_isSource (hR₀ _ (by simpa [hR₀f] using h))
    · exact hinj
    · intro w hw
      have hw' := Finset.mem_sdiff.1 (Finset.mem_coe.1 hw)
      obtain ⟨p, hp, hpw⟩ := hsurj w ((hRmem w).1 hw'.1) (fun h => hw'.2 (by simpa [hR₀f] using h))
      exact ⟨p, hp, hpw⟩
  have h2 := Finset.card_sdiff_of_subset hSO
  have h3 := Finset.card_le_card hSO
  have h4 := Finset.card_sdiff_of_subset hsub
  have h5 := Finset.card_le_card hsub
  rw [hR₀card]
  omega

end FaithfulUnitDistance
