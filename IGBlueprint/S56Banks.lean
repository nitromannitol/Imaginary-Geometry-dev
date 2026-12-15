import IGBlueprint.S56Circle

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

/-- 56.3. Shrinking on both open parameters retains precisely
the tests with the contact strictly before the two exits. -/
theorem n56_3 {Ω : Type} [MeasurableSpace Ω] (p : Seed) (P : Measure Ω)
    (θ : Fin 2 → ℝ) (h : Ω → PlaneField) (γ : Ω → Fin 2 → Ray)
    (hp : p.good) (hk : p.q < 4) (hg : conicPair p P θ h γ) :
    ∀ᵐ x ∂P, ∀ i j : ℤ,
      let a := sheets p (θ 0) (γ x 0) i
      let b := sheets p (θ 1) (γ x 1) j
      a.chartLaw p.q b ∧ b.chartLaw p.q a := by
  sorry

def forcedHeight (K ρ : ℝ) (j : ℕ) := lam K*(j*(ρ+2)+2-K/2)
def otherHeight (K ρ : ℝ) (j : ℕ) := lam K*((j-1 : ℝ)*(ρ+2)+4-K/2)

/-- 56.14. For the physical plus logarithm the disk coordinate
is minus the exterior superscript. No use of a dimension formula
outside the indicated open height range. -/
theorem n56_14 (K ρ β : ℝ) (j : ℕ) (hK : 4 < K) (hr : crit K < ρ) (hj : 1 ≤ j) :
    let μ := -(inwardSeed K ((ρ+2)*lam K) (-β)).μ
    let k := dual K
    let Δ := forcedHeight K ρ j
    μ = -β/Real.sqrt K ∧ K*μ = -Real.sqrt K*β ∧
    (K = 8 → β = 1 → K*μ = -Real.sqrt 8 ∧ K*β = 8) ∧
    Δ = j*((ρ+2)*lam K) - period k/2 ∧
    (Δ ∈ Ioo 0 (2*lam K) → oneSidedDimension k Δ = circleDimension K ρ j) ∧
    (K < 8 → otherHeight K ρ 1 ∈ Ioo 0 (2*lam K) ∧
      oneSidedDimension k (otherHeight K ρ 1) = 2-8/K) ∧
    otherHeight 8 2 2 = 4*lam 8 := by
  sorry

end IGBlueprint
