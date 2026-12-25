import Mathlib.Probability.BrownianMotion.Basic

/-!
# Proof map of Proposition 1.1 (Moore): nodes M1 to M11 (all open)

The whole proof runs in the class `SphereLike` of spaces which have Janiszewski's property. The sphere
and Moore's quotient are both in it (M1, M2), and any two members are homeomorphic (M10): refine tilings
by crosscuts in one space, copy every crosscut to the other, alternate, and pass to the limit.
Proofs in words.
-/

open Set Function Topology

namespace MoT.Top.Moore

section Words

variable {X : Type*} [TopologicalSpace X]

/-- `a` and `b` lie in one component of the complement of `A`. -/
def Off (A : Set X) (a b : X) : Prop := b ∈ connectedComponentIn Aᶜ a

/-- `A` is an arc from `p` to `q`. -/
def IsArc (A : Set X) (p q : X) : Prop :=
  ∃ γ : unitInterval → X, Continuous γ ∧ Injective γ ∧ γ 0 = p ∧ γ 1 = q ∧ range γ = A

/-- `J` is a simple closed curve. -/
def IsSCC (J : Set X) : Prop := ∃ e : Circle → X, Continuous e ∧ Injective e ∧ range e = J

/-- `W` is a face: a connected open set whose frontier is a simple closed curve. -/
def IsFace (W : Set X) : Prop := IsOpen W ∧ IsConnected W ∧ IsSCC (frontier W)

/-- `c` is a crosscut of `W` from `p` to `q`. -/
def IsCrosscut (W c : Set X) (p q : X) : Prop :=
  p ≠ q ∧ IsArc c p q ∧ p ∈ frontier W ∧ q ∈ frontier W ∧ c \ {p, q} ⊆ W

/-- The spaces in which the proof runs. -/
structure SphereLike (X : Type*) [TopologicalSpace X] : Prop where
  compact : CompactSpace X
  metrizable : TopologicalSpace.MetrizableSpace X
  connected : ConnectedSpace X
  locPath : LocallyPathConnectedSpace X
  nontrivial : Nontrivial X
  /-- no point cuts the space -/
  noCut : ∀ x : X, IsPreconnected ({x}ᶜ : Set X)
  /-- Janiszewski's property -/
  jan : ∀ A B : Set X, IsClosed A → IsClosed B → IsPreconnected (A ∩ B) →
    ∀ a b, Off A a b → Off B a b → Off (A ∪ B) a b
  /-- simple closed curves separate -/
  sep : ∀ J : Set X, IsSCC J → ¬ IsPreconnected Jᶜ

/-- A finite tiling by faces. -/
structure Tiling (X : Type*) [TopologicalSpace X] where
  faces : Set (Set X)
  finite : faces.Finite
  face : ∀ W ∈ faces, IsFace W
  disj : faces.PairwiseDisjoint id
  cover : ⋃ W ∈ faces, closure W = univ
  two : faces.Nontrivial

/-- The graph of a tiling. -/
def Tiling.graph (𝒯 : Tiling X) : Set X := ⋃ W ∈ 𝒯.faces, frontier W

/-- One face is cut in two by a crosscut. -/
def Step (𝒯 𝒯' : Tiling X) : Prop := ∃ W ∈ 𝒯.faces, ∃ c p q U₁ U₂, IsCrosscut W c p q ∧
  U₁ ≠ U₂ ∧ W \ c = U₁ ∪ U₂ ∧ 𝒯'.faces = 𝒯.faces \ {W} ∪ {U₁, U₂}

/-- The arc `c` meets `Γ` in finitely many pieces. -/
def Tame (Γ c : Set X) : Prop := ∃ γ : unitInterval → X, Continuous γ ∧ Injective γ ∧ range γ = c ∧
  ∃ S : Finset unitInterval, ∀ s t, s < t → (∀ u ∈ S, u ∉ Ioo s t) →
    γ '' Ioo s t ⊆ Γ ∨ Disjoint (γ '' Ioo s t) Γ

end Words

/-- Corresponding tilings of two spaces, with a homeomorphism `g` of the graphs. -/
structure Match {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (𝒯 : Tiling X)
    (𝒮 : Tiling Y) where
  σ : Set X → Set Y
  bij : BijOn σ 𝒯.faces 𝒮.faces
  g : X → Y
  cont : ContinuousOn g 𝒯.graph
  inj : InjOn g 𝒯.graph
  bdry : ∀ W ∈ 𝒯.faces, g '' frontier W = frontier (σ W)

end MoT.Top.Moore
