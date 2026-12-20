import IGBlueprint.Lib.N30_2CellAverage
import IGBlueprint.Lib.N30_2LocalGradient

/-! The square Poincaré estimate extends to the completed energy space
as a continuous inequality of actual local restrictions. Only after
extension is the square-average constraint imposed. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2CompletedPoincare

open N30_2CellAverage N30_2LocalGradient N30_2LocalEnergySpace N30_2MeanAnchor N30_2PlanarSquare

/-- The mean-free restriction in a subsquare of an anchored square
satisfies the actual completed gradient Poincaré bound. -/
theorem completed_square_poincare {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {a c l a' c' l' : ℝ} (hl : 0 < l) (hl' : 0 < l') (φ : TestOn U)
    (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l) (hφone : ∫ z, φ z = 1)
    (hsub : meshSquare a' c' l' ⊆ meshSquare a c l) (v : gradClosure U (zeroSpace U)) :
    ‖meanFreeSquare U a' c' l' v‖^2 ≤ 4*Real.pi*l'^2*‖localGrad U (meshSquare a' c' l') v‖^2 := by
  refine (denseRange_gradLin U).induction_on v ?_ (fun f => ?_)
  · exact isClosed_le (((meanFreeSquare U a' c' l').continuous.norm).pow 2)
      (continuous_const.mul (((localGrad U (meshSquare a' c' l')).continuous.norm).pow 2))
  · rw [norm_meanFreeSquare_gradLin_sq hU hl φ hφK hφone hsub,localGrad_gradLin,norm_testGradOn_sq]
    refine (integral_sq_sub_mean (f := f.1) (f.2.1.of_le (by simp)) a' c' hl').trans_eq ?_
    unfold dirichletEnergyOn
    field_simp [Real.pi_ne_zero]
    ring

/-- A zero average in the original completed energy space imposes the
same local L² bound as the zero-average smooth inequality. -/
theorem completed_zero_average_poincare {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {a c l a' c' l' : ℝ} (hl : 0 < l) (hl' : 0 < l') (φ : TestOn U)
    (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l) (hφone : ∫ z, φ z = 1)
    (hsub : meshSquare a' c' l' ⊆ meshSquare a c l) {v : gradClosure U (zeroSpace U)}
    (hz : cellIntegral U a' c' l' v = 0) :
    ‖localSquareL2 U a' c' l' v‖^2 ≤ 4*Real.pi*l'^2*‖localGrad U (meshSquare a' c' l') v‖^2 := by
  have h := completed_square_poincare hU hl hl' φ hφK hφone hsub v
  unfold meanFreeSquare at h
  simpa only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.smul_apply,smul_eq_mul,hz,mul_zero,zero_smul,sub_zero] using h

end IGBlueprint.Lib.N30_2CompletedPoincare
