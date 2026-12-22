import IGBlueprint.S56CircleData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- The one-sided chart is written in the direction from the
real coordinate to the bank. Arbitrary collars suffice locally. -/
def Passage.bankChart (a b : Passage) (I : Set ℝ) (f : ℂ → ℂ) :=
  let side := if b.offset < a.offset then a.above else a.below
  ∀ x ∈ I, ∃ δ > 0,
    let U := Metric.ball (x : ℂ) δ
    let V := U ∩ H
    DifferentiableOn ℂ f V ∧ ContinuousOn f (U ∩ closure H) ∧
    InjOn f (U ∩ closure H) ∧ (∀ y ∈ Ioo (x-δ) (x+δ), f y ∈ range a.pos) ∧
    f '' V ⊆ side ∧ ∃ ε > 0, Metric.ball (f x) ε ∩ side ⊆ f '' V

def oneSidedDimension (k Δ : ℝ) :=
  1 - (Δ/lam k)*(Δ/lam k+2-k/2)/k

def Passage.chartLaw (k : ℝ) (a b : Passage) :=
  let Δ := |a.offset - b.offset|
  Δ ∈ Ioo 0 (2*lp k) →
    ∀ I J : Set ℝ, IsOpen I → IsOpen J → ∀ f, a.bankChart b I f →
      let E := {x ∈ I | f x ∈ b.pos '' J}
      let d := ENNReal.ofReal (oneSidedDimension k Δ)
      dimH E ≤ d ∧ (E.Nonempty → dimH E = d)

def forcedHeight (K ρ : ℝ) (j : ℕ) := lam K*(j*(ρ+2)+2-K/2)
def otherHeight (K ρ : ℝ) (j : ℕ) := lam K*((j-1 : ℝ)*(ρ+2)+4-K/2)

end IGBlueprint
