import IGBlueprint.Capacity
import IGBlueprint.Lib.N29_1DirectedStationarity
import IGBlueprint.Lib.N29_1Crossing

/-!
# Node 29.11: shared definitions for the count of ordered pairs
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_11

open N29_1

def Pairs (U : Window) (k : ℝ) (z : Fin 2 → ℂ) (θ : Fin 2 → ℝ)
    (γ : Fin 2 → Ray) :=
  (Passage.ray U (z 0) (γ 0) k (θ 0)).crossPairs
    (Passage.ray U (z 1) (γ 1) k (θ 1))

def Tower (F : ℤ → ℝ → ℂ) : Prop :=
  (∀ i, ProperLine (F i)) ∧
  ∀ i t, F i t = F 0 t + ((fullTurn * (i : ℝ) : ℝ) : ℂ) * Complex.I

def Up (f g : ℝ → ℂ) : Prop := range g ⊆ closure (upSet f)

def Persists (f q : ℝ → ℂ) : Prop :=
  ∀ t : ℝ, (∀ᶠ r in 𝓝[<] t, q r ∈ range f) →
    ∀ᶠ r in 𝓝[>] t, q r ∈ range f

def Swap (f q : ℝ → ℂ) (t : ℝ) : Prop :=
  Switches q (upSet f) (downSet f) t ∨ Switches q (downSet f) (upSet f) t

def Directed (f q : ℝ → ℂ) : Prop :=
  (∀ t, ¬ Switches q (upSet f) (downSet f) t) ∨
  (∀ t, ¬ Switches q (downSet f) (upSet f) t)

def Arrangement (E : Set (ℝ × ℝ)) (F G : ℤ → ℝ → ℂ) (q : ℝ → ℂ) : Prop :=
  Tower F ∧ Tower G ∧ Continuous q ∧
  (∃ j : ℤ, Up (G 0) (F j) ∧ Up (F j) (G 1)) ∧
  (∀ p ∈ E, ∃ i, F i p.1 = q p.2 ∧ Swap (F i) q p.2)

def Rules (F G : ℤ → ℝ → ℂ) (q : ℝ → ℂ) : Prop :=
  (∀ i, Persists (G i) q ∧ ∀ t, ¬ Swap (G i) q t) ∧
  ∀ i, Persists (F i) q ∧ Directed (F i) q

def InStrip (G : ℤ → ℝ → ℂ) (q : ℝ → ℂ) (j : ℤ) : Prop :=
  range q ⊆ closure (upSet (G j)) ∩ closure (downSet (G (j+1)))

def PlaneBound (k : ℝ) : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {b : Background} {P : Measure Ω}
    {z : Fin 2 → ℂ} {θ : Fin 2 → ℝ} {h : Ω → Fld b.U} {γ : Ω → Fin 2 → Ray},
    SameField b k P z θ h γ → b.U = ⊤ →
    ∀ᵐ x ∂P, (Pairs b.U k z θ (γ x)).encard ≤ 1

end IGBlueprint.Lib.N29_11
