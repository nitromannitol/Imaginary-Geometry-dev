import IGBlueprint.Lib.N25_6AbsoluteChartLift
import IGBlueprint.DiskWindow

/-! Piece F of lemma W (node 28.2): splitting the argument of the derivative of a chart into the
exterior phase at time `j` and an argument of `M'/M²`, `M` the chart map read in the disk
coordinate at time `j`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped Real

namespace IGBlueprint.Lib.N28_2W

open IGBlueprint IGBlueprint.Lib N21_3 N25_6 N5_3LiftDivide

/-- F. Splitting the argument of the derivative through the disk coordinate at time `j`. -/
theorem phase_split {b : PlaneRay} {j : ℝ}
    (hrec : reciprocalDisk (b.trace j) j (b.inv j)) {f : ℂ → ℂ} {α : ℂ → ℝ}
    (hfd : DifferentiableOn ℂ f (halfDisk 2))
    (hfm : ∀ w ∈ halfDisk 2, f w ∈ b.exterior j)
    (hα : ∀ w ∈ halfDisk 2, ArgOf (α w) (deriv f w)) (m : ℤ) :
    ∀ w ∈ halfDisk 2, ArgOf (α w - exteriorPhase b j (f w) - m * (2 * π))
      (deriv (fun z => b.jCoord j (f z)) w / (b.jCoord j (f w)) ^ 2) := by
  intro w hw
  have hopen : IsOpen (halfDisk 2) :=
    (isOpen_lt continuous_const Complex.continuous_im).inter Metric.isOpen_ball
  have hE := exteriorPhase_arg hrec (hfm w hw)
  have hD : deriv (b.jCoord j) (f w) ≠ 0 := fun h => hE.1 (by rw [h, div_zero])
  have hcomp : HasDerivAt (fun z => b.jCoord j (f z))
      (deriv (b.jCoord j) (f w) * deriv f w) w :=
    (hasDerivAt_jCoord hrec (hfm w hw)).differentiableAt.hasDerivAt.comp w
      (hfd.differentiableAt (hopen.mem_nhds hw)).hasDerivAt
  have hQ := argOf_quotient (hα w hw) hE
  have hval : deriv f w / ((b.jCoord j (f w)) ^ 2 / deriv (b.jCoord j) (f w))
      = deriv (fun z => b.jCoord j (f z)) w / (b.jCoord j (f w)) ^ 2 := by
    rw [hcomp.deriv, div_div_eq_mul_div, mul_comm]
  rw [hval] at hQ
  refine ⟨hQ.1, ?_⟩
  have hper : cis (α w - exteriorPhase b j (f w) - m * (2 * π))
      = cis (α w - exteriorPhase b j (f w)) := by
    unfold cis
    rw [show ((α w - exteriorPhase b j (f w) - m * (2 * π) : ℝ) : ℂ) * I
        = ((α w - exteriorPhase b j (f w) : ℝ) : ℂ) * I - (m : ℂ) * (2 * (π : ℂ) * I) by
      push_cast; ring, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
  rw [hper]
  exact hQ.2

end IGBlueprint.Lib.N28_2W
