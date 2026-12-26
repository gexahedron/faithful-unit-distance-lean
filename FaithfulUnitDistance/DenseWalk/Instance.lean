module

public import FaithfulUnitDistance.DenseWalk.Setting
public import FaithfulUnitDistance.Packets.Defs

@[expose] public section

/-!
# The target of Section 5 for Sections 6–7

Sections 6 and 7 work against `DenseSetting`. This file states what Section 5 (the two-level
configuration, Definition 5.1, and Theorem 5.8) has to provide so that Theorem 7.1 applies to every
path component of `G - A` carrying the dense walk or its reflection.

`TwoLevelData` is the interface to the data of the two-level configuration: a finite parameter type `ι`, the configuration `p0`, the set `A°` of
anchors at the origin, the space `K°`, and the coordinate `phase C` of the phase of every component
`C` of `G - A`. `TwoLevelData.IsTwoLevel` pins the data down as in Definition 5.1, and
`TwoLevelData.SupportsDense` is the specification used by Sections 6–7. Section 5 builds such data from
Definition 5.1 and proves `twoLevel_supportsDense` (in `FaithfulUnitDistance.TwoLevel.Supports`);
the same data also satisfy (C2), (C4) and (C6) of Theorem 5.8, which Section 8 uses directly.
Theorem 7.1 for all path components at once is `twoLevel_paths_separated`
(in `FaithfulUnitDistance.DenseWalk.Paths`).

What has to be checked for `SupportsDense`, field by field of `DenseSetting`:
* `pos`, `Ao_zero`, `unit`, `T_phase`, `N_subset`: Definition 5.1 and the facts listed at the
  beginning of Section 5 (no corner is adjacent to a site of a path component);
* `regular`, `extend`: (C1) (Proposition 5.5 (a) and Lemma 5.2);
* `locality`: (C3) with `θ` the remaining parameters (directions `z_C` allowed, no shapes, no other
  phases), for loads `rot (x φ) · w`;
* `extend_load`: the proof of (C5) (the rows of `T°` contain `U_x` only as `u_t · U_x` for `t`
  adjacent to `x`, the triangle rows only as `z_C · U_x` for `x = r_e`, and `u_{t_e} = z_C`).
-/

namespace FaithfulUnitDistance

open SimpleGraph Finset Complex
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A path component `s₀ ⋯ sₘ`, `m ≥ 1`, of `G - A`. -/
structure IsPathComponent (A : Finset V) (m : ℕ) (s : ℕ → V) : Prop where
  one_le : 1 ≤ m
  injOn : ∀ l ≤ m, ∀ l' ≤ m, s l = s l' → l = l'
  adj : ∀ l < m, (forestGraph G A).Adj (s l) (s (l + 1))
  terminal_zero : IsTerminal G A (s 0)
  terminal_last : IsTerminal G A (s m)

/-- The walk `W` on the path `s₀ ⋯ sₘ` is the dense walk (`ε = 1`) or its reflection
(`ε = -1`). -/
def HexWalk.CarriesDense {A : Finset V} (W : HexWalk G A) (m : ℕ) (s : ℕ → V) (ε : ℝ) : Prop :=
  ∀ l < m, W.u (s (l + 1)) = W.u (s l) * (if ε * denseSign m l = 1 then ω else conj ω)

/-- Placeholder for the data of the two-level configuration (Definition 5.1). -/
structure TwoLevelData (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) where
  /-- The parameter type: phases of the components outside the packets, directions of the packets,
  shapes of the corners. -/
  ι : Type
  fintype : Fintype ι
  p0 : (ι → ℝ) → V → ℂ
  Ao : Finset V
  K : (ι → ℝ) → Submodule ℝ (V → ℂ)
  /-- The coordinate of the phase of each component of `G - A` outside the packets. -/
  phase : (forestGraph G A).ConnectedComponent → ι

attribute [instance] TwoLevelData.fintype

namespace TwoLevelData

variable {A : Finset V}

/-- A site of a packet: a common neighbour of two anchors of a packet. -/
def IsPacketSite (A : Finset V) (t : V) : Prop :=
  ∃ Q, IsPacket G A Q ∧ ∃ i ∈ Q, ∃ j ∈ Q, i ≠ j ∧ G.Adj i t ∧ G.Adj j t

open Classical in
/-- The data are those of Definition 5.1 for the walks `W`: `A°` consists of the anchors in no
packet and lies at the origin; a site `s` outside the packets is at `rot (phase of its component) ·
W.u s`; the six sites of a packet `Q` are at its direction `z_Q = rot (x (dir Q))`, and a corner
`i ∈ Q` is at `z_Q + v_i`, `v_i = z_Q · rot (x (shape i))`. The phase, direction and shape
coordinates are pairwise distinct. -/
def IsTwoLevel (D : TwoLevelData G A) (W : HexWalk G A) : Prop :=
  D.Ao = A.filter (fun a => ¬ ∃ Q, IsPacket G A Q ∧ a ∈ Q) ∧
  (∀ x, ∀ a ∈ D.Ao, D.p0 x a = 0) ∧
  (∀ x, ∀ s, s ∉ A → ¬ IsPacketSite (G := G) A s →
    D.p0 x s = rot (x (D.phase (comp G A s))) * W.u s) ∧
  ∃ (dir : Finset V → D.ι) (shape : V → D.ι),
    (∀ x Q, IsPacket G A Q → ∀ i ∈ Q, ∀ j ∈ Q, i ≠ j → ∀ t, G.Adj i t → G.Adj j t →
      D.p0 x t = rot (x (dir Q))) ∧
    (∀ x Q, IsPacket G A Q → ∀ i ∈ Q,
      D.p0 x i = rot (x (dir Q)) * (1 + rot (x (shape i)))) ∧
    (∀ C C', (∃ s, s ∉ A ∧ comp G A s = C ∧ ¬ IsPacketSite (G := G) A s) →
      (∃ s, s ∉ A ∧ comp G A s = C' ∧ ¬ IsPacketSite (G := G) A s) →
        D.phase C = D.phase C' → C = C') ∧
    (∀ Q Q', IsPacket G A Q → IsPacket G A Q' → dir Q = dir Q' → Q = Q') ∧
    (∀ i i', (∃ Q, IsPacket G A Q ∧ i ∈ Q) → (∃ Q, IsPacket G A Q ∧ i' ∈ Q) →
      shape i = shape i' → i = i') ∧
    (∀ C Q i, (∃ s, s ∉ A ∧ comp G A s = C ∧ ¬ IsPacketSite (G := G) A s) → IsPacket G A Q →
      (∃ Q', IsPacket G A Q' ∧ i ∈ Q') →
        D.phase C ≠ dir Q ∧ D.phase C ≠ shape i ∧ dir Q ≠ shape i)

/-- **The specification for Sections 6–7**: every path component carrying the dense walk or its
reflection gives a `DenseSetting` with the data `D`. -/
def SupportsDense (D : TwoLevelData G A) (W : HexWalk G A) : Prop :=
  ∀ (m : ℕ) (s : ℕ → V) (ε : ℝ), (ε = 1 ∨ ε = -1) → IsPathComponent (G := G) A m s →
    W.CarriesDense m s ε →
      ∃ S : DenseSetting G D.ι, S.A = A ∧ S.Ao = D.Ao ∧ S.p0 = D.p0 ∧ S.K = D.K ∧ S.m = m ∧
        S.s = s ∧ S.ε = ε ∧ S.φ = D.phase (comp G A (s 0)) ∧ S.base = W.u (s 0)

end TwoLevelData

end FaithfulUnitDistance
