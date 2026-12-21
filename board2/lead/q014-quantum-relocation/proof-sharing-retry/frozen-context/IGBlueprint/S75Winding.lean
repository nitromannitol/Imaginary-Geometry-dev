import IGBlueprint.S74Reversal

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def PlaneRay.physicalArg (e : PlaneRay) (θ : ℝ → ℝ) :=
  Continuous θ ∧ ∀ t, e.η t ≠ 0 ∧ cis (θ t) = e.η t / (‖e.η t‖ : ℂ)

def PlaneRay.reciprocalCorrection (e : PlaneRay) (t : ℝ) :=
  let f := localCoord (e.inv t)
  let log := logAt D (fun z => if z = 0 then 1 else z * f z / Real.exp t) 0 0
  (limUnder (𝓝[D] (cis (-(e.U t)))) log).im

def negativeAngle (e : PlaneRay) (θ : ℝ → ℝ) :=
  e.physicalArg (-θ)

/-- The reciprocal driver is the negative of PlaneRay.U.
Its force-minus-driver gap is the complementary angular gap. -/
def PlaneRay.reciprocalU (e : PlaneRay) (t : ℝ) := -e.U t
def PlaneRay.reciprocalGap (e : PlaneRay) (t : ℝ) := fullTurn-e.X t
def PlaneRay.reciprocalCenter (e : PlaneRay) (ρ t : ℝ) :=
  e.reciprocalU t + ρ*e.reciprocalGap t/(ρ+2)

theorem n75_0 (q ρ μ : ℝ) (hq : 0 < q) (hρ : -2 < ρ) :
    let P := wpLaw q ρ μ
    (∀ s : ℝ, ∃ N : Measure (ℝ≥0 → ℝ),
      IsBrownianReal (fun t B => B t) N ∧
      HasLawOn N (fun B t => -2*(Real.sqrt q*B t+q*μ*t)/(ρ+2))
        (P.map (fun x t => x.reciprocalCenter ρ (s+t)-x.reciprocalCenter ρ s))) ∧
    ∃ C > (0 : ℝ), ∀ᵐ e ∂P,
      (∀ t, |e.reciprocalCenter ρ t-e.reciprocalU t| ≤ fullTurn*|ρ|/(ρ+2)) ∧
      ∀ θ, negativeAngle e θ → ∃ b₀,
        (∀ t, θ t-e.reciprocalU t+e.reciprocalCorrection t = b₀) ∧
        ∀ R > 0, let T := e.firstRadius R
          Real.log (R/4) ≤ T ∧ T ≤ Real.log R ∧
            |θ T-e.reciprocalU T-b₀| ≤ C := by
  sorry

theorem n75_1 (q ρ : ℝ) (hq : 0 < q ∧ q < 4) (hρ : -2 < ρ ∧ ρ < avoid q)
    (h : (wpTrace q ρ 0).map invertedReverse = wpTrace q ρ 0) :
    ∀ μ : ℝ, (wpTrace q ρ μ).map invertedReverse = wpTrace q ρ μ := by
  sorry

end IGBlueprint
