module

public import FaithfulUnitDistance.Collapsed.Defs
public import FaithfulUnitDistance.Anchors.Basic
public import FaithfulUnitDistance.Collapsed.CoreAngle

@[expose] public section

/-!
# Circuits (Lemma 3.6 of the paper)

Labels: each label has a direction and a finite set of anchors. A label of the first kind has the
direction `u_t` of an element `t ∈ T` (`src = .inl t`); distinct labels have distinct sources. A
label of the second kind has a phase of its own (`src = .inr j`, direction `exp(i ψ_j)`). The
parameters are the phases of the components and the extra phases `ψ`.

Proof. The first half (the product identity (3.7)) is the paper's computation, done with the
cross product `cross z w = Im(z̄ w)`: at `x_i` the relation `Σ c • dir = 0` crossed with the
direction of `g_i` gives `c_{e_{i-1},x_i} sin(θ_{e_{i-1}} - θ_{g_i}) = ± c_{e_i,x_i} sin(θ_{e_i} - θ_{g_i})`.
The second half, that (3.7) is not an identity, is `exists_circF_ne` in `CoreCircuit`; see the
deviation noted there (an explicit affine subspace replaces the paper's component `Ξ` of the
zero set). Since the labels and the circuit range over a finite set, the exceptional set is a
finite union of proper analytic subsets (`Generic.finset_forall`).
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {A : Finset V}

/-- A finite system of labels. -/
structure LabelSystem (V : Type*) (κ : Type*) where
  L : Type
  [fin : Fintype L]
  [dec : DecidableEq L]
  src : L → V ⊕ κ
  src_inj : Function.Injective src
  nbr : L → Finset V

attribute [instance] LabelSystem.fin LabelSystem.dec

/-- The direction of a label. -/
noncomputable def LabelSystem.dir {κ : Type*} (Λ : LabelSystem V κ) (W : HexWalk G A)
    (φ : Phase G A) (ψ : κ → ℝ) (l : Λ.L) : ℂ :=
  match Λ.src l with
  | .inl t => W.dir φ t
  | .inr j => Complex.exp (↑(ψ j) * Complex.I)

/-- **Lemma 3.6 (circuits).** For generic phases (of the components and of the labels of the
second kind) there is no family of coefficients with a circuit `x_i, e_i` as in (i), (ii). -/
theorem circuit (hG : IsCubicGirthFive G) (hA : IsMinimumSet G A) (W : HexWalk G A)
    (hW : W.Nonparallel) {κ : Type} [Fintype κ] (Λ : LabelSystem V κ)
    (hT : ∀ l t, Λ.src l = .inl t → InT G A t) :
    Generic (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      ∀ (c : Λ.L → V → ℝ) (k : ℕ) (xs : Fin (k + 3) → V) (es gs : Fin (k + 3) → Λ.L),
        Function.Injective xs → Function.Injective es →
        (∀ i, (Λ.nbr (es i)).filter (fun a => c (es i) a ≠ 0) = {xs i, xs (i + 1)}) →
        (∀ i, c (es i) (xs i) + c (es i) (xs (i + 1)) = 0) →
        (∀ i, univ.filter (fun l => xs i ∈ Λ.nbr l ∧ c l (xs i) ≠ 0) =
          {es (i - 1), es i, gs i}) →
        (∀ i, gs i ≠ es (i - 1) ∧ gs i ≠ es i) →
        (∀ i, ∑ l ∈ univ.filter (fun l => xs i ∈ Λ.nbr l),
          c l (xs i) • Λ.dir W (fun C => x (.inl C)) (fun j => x (.inr j)) l = 0) →
        (∀ i j, i ≠ j → ∀ l l', l ≠ l' →
          xs i ∈ Λ.nbr l → xs i ∈ Λ.nbr l' → xs j ∈ Λ.nbr l → xs j ∈ Λ.nbr l' →
          c l (xs i) ≠ 0 → c l' (xs i) ≠ 0 → c l (xs j) ≠ 0 → c l' (xs j) ≠ 0 → False) →
        False) := by
  classical
  -- coordinates and constant angles of the labels
  obtain ⟨coord, hcoord⟩ : ∃ coord : Λ.L → ((forestGraph G A).ConnectedComponent ⊕ κ),
      ∀ l, coord l = Sum.elim (fun t => Sum.inl (comp G A t)) Sum.inr (Λ.src l) :=
    ⟨_, fun l => rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Λ.L → ℝ,
      ∀ l, θ l = Sum.elim (fun t => Complex.arg (W.u t)) (fun _ => 0) (Λ.src l) :=
    ⟨_, fun l => rfl⟩
  have hD : ∀ (x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ) (l : Λ.L),
      Λ.dir W (fun C => x (.inl C)) (fun j => x (.inr j)) l =
        Complex.exp (↑(x (coord l) + θ l) * Complex.I) := by
    intro x l
    rw [hcoord, hθ]
    rcases hl : Λ.src l with t | j
    · simp only [LabelSystem.dir, hl, Sum.elim_inl]
      exact W.dir_eq_exp _ (hT l t hl).1
    · simp only [LabelSystem.dir, hl, Sum.elim_inr, add_zero]
  -- labels with the same coordinate are mates
  have hsame : ∀ l l', l ≠ l' → coord l = coord l' →
      ∃ t t', Λ.src l = .inl t ∧ Λ.src l' = .inl t' ∧ AreMates G A t t' := by
    intro l l' hne hc
    rw [hcoord, hcoord] at hc
    rcases hl : Λ.src l with t | j <;> rcases hl' : Λ.src l' with t' | j' <;>
      rw [hl, hl'] at hc
    · simp only [Sum.elim_inl, Sum.inl.injEq] at hc
      have htt : t ≠ t' := fun h => hne (Λ.src_inj (by rw [hl, hl', h]))
      exact ⟨t, t', rfl, rfl, areMates_of_comp_eq (hT l t hl) (hT l' t' hl') htt hc⟩
    · simp at hc
    · simp at hc
    · simp only [Sum.elim_inr, Sum.inr.injEq] at hc
      exact absurd (Λ.src_inj (by rw [hl, hl', hc])) hne
  have hmate : ∀ l a b, a ≠ l → coord a = coord l → b ≠ l → coord b = coord l → a = b := by
    intro l a b ha hca hb hcb
    obtain ⟨ta, t, hta, ht, hm1⟩ := hsame a l ha hca
    obtain ⟨tb, t2, htb, ht2, hm2⟩ := hsame b l hb hcb
    rw [ht] at ht2
    have h2 : t2 = t := (Sum.inl_injective ht2).symm
    subst h2
    obtain ⟨t', _, huniq⟩ := existsUnique_mate hG hA.1 hm1.2.1
    have e1 := huniq ta hm1.symm
    have e2 := huniq tb hm2.symm
    exact Λ.src_inj (by rw [hta, htb, e1, e2])
  have hδ : ∀ l l', l ≠ l' → coord l = coord l' →
      Real.sin (θ l' - θ l) ≠ 0 ∧ Real.sin (2 * (θ l' - θ l)) ≠ 0 := by
    intro l l' hne hc
    obtain ⟨t, t', ht, ht', hm⟩ := hsame l l' hne hc
    rw [hθ, hθ, ht, ht', Sum.elim_inl, Sum.elim_inl]
    exact W.sin_arg_mates hW hm
  -- finitely many circuits, each giving a proper analytic subset
  have hgen : Generic (fun x : ((forestGraph G A).ConnectedComponent ⊕ κ) → ℝ =>
      ∀ d ∈ (univ : Finset (Σ k : Fin (Fintype.card Λ.L),
          (Fin (k.1 + 3) → Λ.L) × (Fin (k.1 + 3) → Λ.L))).filter
          (fun d => Admissible d.2.1 d.2.2),
        circF coord θ d.2.1 d.2.2 x ≠ 0) :=
    Generic.finset_forall _ (fun d hd => Generic.of_analytic (analyticOnNhd_circF coord θ _ _)
      (exists_circF_ne coord θ hmate hδ (Finset.mem_filter.1 hd).2))
  refine hgen.mono (fun x hx => ?_)
  intro c k xs es gs hxs hes h1 h2 h3 h4 h5 h6
  have hk : k < Fintype.card Λ.L := by
    have := Fintype.card_le_of_injective es hes
    rw [Fintype.card_fin] at this
    omega
  have hmem : ∀ i l, l ∈ ({es (i - 1), es i, gs i} : Finset Λ.L) ↔
      xs i ∈ Λ.nbr l ∧ c l (xs i) ≠ 0 := by
    intro i l
    rw [← h3 i, Finset.mem_filter]
    simp
  -- admissibility
  have hadm : Admissible es gs := by
    refine ⟨hes, h4, fun i j hij => ?_, fun i j hij l l' hll' hl hl' hlj hl'j => ?_⟩
    · have hg : xs j ∈ Λ.nbr (gs j) ∧ c (gs j) (xs j) ≠ 0 := (hmem j (gs j)).1 (by simp)
      rw [← hij] at hg
      have hx' : xs j ∈ (Λ.nbr (es i)).filter (fun a => c (es i) a ≠ 0) :=
        Finset.mem_filter.2 hg
      rw [h1 i] at hx'
      rcases Finset.mem_insert.1 hx' with h | h
      · have := hxs h
        subst this
        exact (h4 _).2 hij.symm
      · rw [Finset.mem_singleton] at h
        have := hxs h
        subst this
        exact (h4 (i + 1)).1 (by rw [add_sub_cancel_right]; exact hij.symm)
    · exact h6 i j hij l l' hll' ((hmem i l).1 hl).1 ((hmem i l').1 hl').1 ((hmem j l).1 hlj).1
        ((hmem j l').1 hl'j).1 ((hmem i l).1 hl).2 ((hmem i l').1 hl').2 ((hmem j l).1 hlj).2
        ((hmem j l').1 hl'j).2
  have hne : circF coord θ es gs x ≠ 0 :=
    hx ⟨⟨k, hk⟩, es, gs⟩ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hadm⟩)
  apply hne
  -- the product identity (3.7)
  obtain ⟨E, hE⟩ : ∃ E : Λ.L → ℂ, ∀ l, E l = Complex.exp (↑(x (coord l) + θ l) * Complex.I) :=
    ⟨_, fun l => rfl⟩
  have hDE : ∀ l, Λ.dir W (fun C => x (.inl C)) (fun j => x (.inr j)) l = E l :=
    fun l => (hD x l).trans (hE l).symm
  have hcr : ∀ l m, cross (E l) (E m) = angSin coord θ l m x := by
    intro l m
    rw [hE, hE, cross_exp, angSin]
  have hsum3 : ∀ i, c (es (i - 1)) (xs i) • E (es (i - 1)) +
      (c (es i) (xs i) • E (es i) + c (gs i) (xs i) • E (gs i)) = 0 := by
    intro i
    have hne1 : es (i - 1) ≠ es i := fun h => fin_sub_one_ne i (hes h)
    have h5' : ∑ l ∈ univ.filter (fun l => xs i ∈ Λ.nbr l), c l (xs i) • E l = 0 := by
      have := h5 i
      simp only [hDE] at this
      exact this
    have hsub : ({es (i - 1), es i, gs i} : Finset Λ.L) ⊆
        univ.filter (fun l => xs i ∈ Λ.nbr l) := by
      intro l hl
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ((hmem i l).1 hl).1⟩
    have hs : ∑ l ∈ ({es (i - 1), es i, gs i} : Finset Λ.L), c l (xs i) • E l = 0 := by
      rw [Finset.sum_subset hsub (fun l hl hl' => ?_)]
      · exact h5'
      · have hc0 : c l (xs i) = 0 := by
          by_contra hc0
          exact hl' ((hmem i l).2 ⟨(Finset.mem_filter.1 hl).2, hc0⟩)
        rw [hc0, zero_smul]
    have hn1 : es (i - 1) ∉ ({es i, gs i} : Finset Λ.L) := by simp [hne1, (h4 i).1.symm]
    have hn2 : es i ∉ ({gs i} : Finset Λ.L) := by simp [(h4 i).2.symm]
    rw [Finset.sum_insert hn1, Finset.sum_insert hn2, Finset.sum_singleton] at hs
    exact hs
  have hpair : ∀ i, (c (es (i - 1)) (xs i) * angSin coord θ (es (i - 1)) (gs i) x) ^ 2 =
      (c (es i) (xs i) * angSin coord θ (es i) (gs i) x) ^ 2 := by
    intro i
    have h := congrArg (cross (E (gs i))) (hsum3 i)
    rw [cross_zero_right, cross_add_right, cross_add_right, cross_smul_right, cross_smul_right,
      cross_smul_right, cross_self, mul_zero, add_zero, cross_swap (E (es (i - 1))),
      cross_swap (E (es i)), hcr, hcr] at h
    have e : c (es (i - 1)) (xs i) * angSin coord θ (es (i - 1)) (gs i) x =
        -(c (es i) (xs i) * angSin coord θ (es i) (gs i) x) := by linear_combination -h
    rw [e, neg_sq]
  have hb : ∀ i, c (es i) (xs i) ≠ 0 := fun i => ((hmem i (es i)).1 (by simp)).2
  have ha : ∀ i, c (es (i - 1)) (xs i) ^ 2 = c (es (i - 1)) (xs (i - 1)) ^ 2 := by
    intro i
    have := h2 (i - 1)
    rw [sub_add_cancel] at this
    rw [show c (es (i - 1)) (xs i) = -c (es (i - 1)) (xs (i - 1)) by linarith, neg_sq]
  have hre : ∏ i, c (es i) (xs i) ^ 2 = ∏ i, c (es (i - 1)) (xs i) ^ 2 := by
    rw [Finset.prod_congr rfl (fun i _ => ha i)]
    exact (Fintype.prod_equiv (Equiv.subRight (1 : Fin (k + 3)))
      (fun i => c (es (i - 1)) (xs (i - 1)) ^ 2) (fun i => c (es i) (xs i) ^ 2)
      (fun i => rfl)).symm
  have hprod : (∏ i, c (es i) (xs i) ^ 2) * ∏ i, angSin coord θ (es (i - 1)) (gs i) x ^ 2 =
      (∏ i, c (es i) (xs i) ^ 2) * ∏ i, angSin coord θ (es i) (gs i) x ^ 2 := by
    conv_lhs => rw [hre]
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    rw [← mul_pow, ← mul_pow]
    exact hpair i
  have hP : ∏ i, c (es i) (xs i) ^ 2 ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i _ => pow_ne_zero _ (hb i))
  rw [circF, mul_left_cancel₀ hP hprod, sub_self]

end FaithfulUnitDistance
