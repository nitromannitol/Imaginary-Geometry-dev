import IGBlueprint.S75WindingData
import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.KoebeReciprocal
import IGBlueprint.Lib.N38_6FinAsm

/-!
# Node 75.0: first visits and the reciprocal driver

The first clause is stated in the form with an auxiliary probability space for the Brownian motion; `N75_0FinDir` has the direct form.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N75_0Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N74_1Ray

/-- **Node 75.0**, with the Brownian motion `B` of the first clause on some probability space `N : Experiment`. No law on `ℝ≥0 → ℝ` has almost surely
continuous coordinate paths, so `B` cannot be the coordinate process of a measure on that space. -/
def Corrected : Prop := ∀ (q ρ μ : ℝ), 0 < q → -2 < ρ →
    let P := wpLaw q ρ μ
    (∀ s : ℝ, ∃ (N : Experiment) (B : ℝ≥0 → N.space → ℝ),
      IsBrownianReal B N.law ∧
      HasLawOn N.law (fun ω t => -2*(Real.sqrt q*B t ω+q*μ*t)/(ρ+2))
        (P.map (fun x t => x.reciprocalCenter ρ (s+t)-x.reciprocalCenter ρ s))) ∧
    ∃ C > (0 : ℝ), ∀ᵐ e ∂P,
      (∀ t, |e.reciprocalCenter ρ t-e.reciprocalU t| ≤ fullTurn*|ρ|/(ρ+2)) ∧
      ∀ θ, negativeAngle e θ → ∃ b₀,
        (∀ t, θ t-e.reciprocalU t+e.reciprocalCorrection t = b₀) ∧
        ∀ R > 0, let T := e.firstRadius R
          Real.log (R/4) ≤ T ∧ T ≤ Real.log R ∧
            |θ T-e.reciprocalU T-b₀| ≤ C

/-- The Brownian noise lives on the space of rays itself, and the equation for the center holds pathwise. -/
def DriftStep : Prop := ∀ (q ρ μ : ℝ), 0 < q → -2 < ρ → ∀ s : ℝ, ∃ B : ℝ≥0 → PlaneRay → ℝ, (∀ t, Measurable (B t)) ∧
  IsBrownianReal B (wpLaw q ρ μ) ∧
  ∀ e t, e.reciprocalCenter ρ (s+t)-e.reciprocalCenter ρ s = -2*(Real.sqrt q*B t e+q*μ*t)/(ρ+2)

/-- The lifted angle minus the driver plus the boundary correction is one constant for all times. -/
def LiftStep : Prop := ∀ e : PlaneRay, e.generated → ∀ θ, negativeAngle e θ →
  ∃ b₀, ∀ t, θ t-e.reciprocalU t+e.reciprocalCorrection t = b₀

/-- The first visit to the circle of radius `R`: bounds for the capacity time, and the past is inside the circle. -/
def TimeStep : Prop := ∀ e : PlaneRay, e.generated → Tendsto e.η atTop (Bornology.cobounded ℂ) → ∀ R > 0,
  let T := e.firstRadius R
  Real.log (R/4) ≤ T ∧ T ≤ Real.log R ∧ ‖e.η T‖ = R ∧ ∀ t < T, ‖e.η t‖ < R

/-- At a first visit the straight radius to the tip is an access: the reciprocal chart maps some path `g` onto the open radius, and
`g` ends at the driver. -/
def AccessStep : Prop := ∀ e : PlaneRay, e.generated → ∀ T, e.η T ≠ 0 → (∀ t < T, ‖e.η t‖ < ‖e.η T‖) →
  Metric.ball (0 : ℂ) ‖e.η T‖⁻¹ ⊆ recip (e.inv T) '' D ∧
  ∃ g : ℝ → ℂ, (∀ r ∈ Ico (0 : ℝ) 1, g r ∈ D ∧ recip (e.inv T) (g r) = r/e.η T) ∧
    Tendsto g (𝓝[<] 1) (𝓝 (cis (-e.U T)))

/-- An absolute bound of the turning along a radius of a disk which lies in the image of a univalent function. -/
def SpiralStep : Prop := ∃ C > (0 : ℝ), ∀ h ℓ : ℂ → ℂ, DifferentiableOn ℂ h D → InjOn h D → h 0 = 0 → deriv h 0 ≠ 0 → ‖deriv h 0‖ ≤ 4 →
  Metric.ball 0 1 ⊆ h '' D → DifferentiableOn ℂ ℓ D → ℓ 0 = 0 → (∀ z ∈ D, Complex.exp (ℓ z) * h z = deriv h 0 * z) →
  ∀ w ∈ D, ‖h w‖ < 1 → |(ℓ w).im| ≤ C

end IGBlueprint.Lib.N75_0Fin
