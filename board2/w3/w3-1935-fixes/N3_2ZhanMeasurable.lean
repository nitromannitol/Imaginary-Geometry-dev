import IGBlueprint.Lib.N3_2ZhanDrift
import InteractingSLE.Spec.Coupling.Fubini
import Mathlib.Analysis.Calculus.FDeriv.Measurable

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N3_2

/-- The actual Euler-integral drift is jointly Borel in the two gap
coordinates, including the boundary values used in the entrance integral. -/
theorem measurable_intermediateJ (k ρ : ℝ) : Measurable (fun p : ℝ × ℝ=>intermediateJ k ρ p.1 p.2) := by
  have hE (a q : ℝ) : Measurable (eulerIntegral a q) := by
    unfold eulerIntegral eulerWeight
    apply InteractingSLE.Coupling.measurable_integral_param
    fun_prop
  have hH (a q : ℝ) : Measurable (eulerHyp a q) := (hE a q).div_const _
  have hL (a q : ℝ) : Measurable (eulerLogDerivative a q) :=
    (measurable_deriv _).div (hH a q)
  have hG : Measurable (intermediateG k ρ) := by
    by_cases hρ : ρ=0
    · have he : intermediateG k ρ=(fun _ : ℝ=>0) := funext fun x=>by simp [intermediateG,hρ]
      rw [he]; exact measurable_const
    · have he : intermediateG k ρ=(fun x=>ρ+k*x*eulerLogDerivative (2*ρ/k) (4/k-1) x) := funext fun x=>by simp [intermediateG,hρ]
      rw [he]
      exact measurable_const.add ((measurable_const.mul measurable_id).mul (hL _ _))
  unfold intermediateJ
  exact ((measurable_const.div measurable_fst).sub (measurable_const.div measurable_snd)).neg.mul
    (hG.comp (measurable_fst.div measurable_snd))

end IGBlueprint.Lib.N3_2
