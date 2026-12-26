module

public import FaithfulUnitDistance.Collapsed.Defs
public import FaithfulUnitDistance.Anchors.Basic

@[expose] public section

/-!
# Circuits (Lemma 3.6 of the paper)

Labels: each label has a direction and a finite set of anchors. A label of the first kind has the
direction `u_t` of an element `t ∈ T` (`src = .inl t`); distinct labels have distinct sources. A
label of the second kind has a phase of its own (`src = .inr j`, direction `exp(i ψ_j)`). The
parameters are the phases of the components and the extra phases `ψ`.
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
  sorry

end FaithfulUnitDistance
