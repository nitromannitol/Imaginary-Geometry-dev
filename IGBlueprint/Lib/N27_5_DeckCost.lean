import IGBlueprint.CommonGate

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_5

theorem deck_cost (l : Sheet) (p : Seed) (w z : ℂ) (m : ℤ) (θ d : ℝ)
    (hz : l.log w = deck m z) :
    l.insertion p w - p.σ * (d + fullTurn * m) -
      (-θ * p.σ - m * p.r) =
    -p.A * z.im - p.b * z.re - p.σ * d + θ * p.σ := by
  have ht : fullTurn ≠ 0 := by
    have : 0 < fullTurn := by
      unfold fullTurn
      positivity
    exact this.ne'
  have hr : (deck m z).re = z.re := by simp [deck, Complex.mul_re, Complex.mul_im]
  have hi : (deck m z).im = z.im + fullTurn * m := by
    simp [deck, Complex.mul_re, Complex.mul_im]
  unfold Sheet.insertion
  rw [hz, hr, hi]
  unfold Seed.A
  field_simp
  ring

end IGBlueprint.Lib.N27_5
