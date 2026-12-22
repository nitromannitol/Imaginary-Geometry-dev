import IGBlueprint.Lib.N26_3_RingTest
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! 26.3: the ring measure and the jets of the convolution with it. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

def ringMeasure (F : PlaneTest) : Measure ℂ :=
  volume.withDensity (fun x => ENNReal.ofReal (F x))

theorem ring_prob {F : PlaneTest} {a r d : ℝ} (hf : RingTest F 0 a r d)
    (hm : mass F = 1) (hn : ∀ w, 0 ≤ F w) :
    IsProbabilityMeasure (ringMeasure F) ∧ ∀ᵐ y ∂ringMeasure F, ‖y‖ ≤ r := by
  have hI : Integrable F := F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
  refine ⟨⟨?_⟩, ?_⟩
  · rw [ringMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ hn),
      show (∫ x, F x) = 1 from hm, ENNReal.ofReal_one]
  · rw [ringMeasure, ae_withDensity_iff F.continuous.measurable.ennreal_ofReal]
    refine ae_of_all _ fun y hy => ?_
    by_contra h
    apply hy
    have hns : y ∉ tsupport F := fun h' => h (by
      have := (hf.2.2.1 h').2
      rw [sub_zero] at this
      exact this.le)
    rw [image_eq_zero_of_notMem_tsupport hns, ENNReal.ofReal_zero]

theorem weighted_jet {U : Window} (φ : Test U) (F : PlaneTest) (hn : ∀ w, 0 ≤ F w)
    (i : ℕ) (x : ℂ) :
    iteratedFDeriv ℝ i (fun w => ∫ y, φ (w-y) ∂ringMeasure F) x =
      ∫ y, φ y • iteratedFDeriv ℝ i (⇑F) (x-y) := by
  have efun : (fun w => ∫ y, φ (w - y) ∂ringMeasure F) = fun w => ∫ y, φ y • F (w - y) := by
    funext w
    rw [ringMeasure, integral_withDensity_eq_integral_toReal_smul
      F.continuous.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      ← integral_sub_left_eq_self (fun y => (ENNReal.ofReal (F y)).toReal • φ (w - y)) volume w]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (hn _), sub_sub_cancel, smul_eq_mul, smul_eq_mul, mul_comm]
  have jets : ∀ n : ℕ, iteratedFDeriv ℝ n (fun w => ∫ y, φ y • F (w - y))
      = fun x => ∫ y, φ y • iteratedFDeriv ℝ n (⇑F) (x - y) := by
    intro n
    induction n with
    | zero =>
      funext x
      simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
      refine ((continuousMultilinearCurryFin0 ℝ ℂ ℝ).symm.toContinuousLinearEquiv.integral_comp_comm
        (fun y => φ y • F (x - y))).symm.trans ?_
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      exact ((continuousMultilinearCurryFin0 ℝ ℂ ℝ).symm.map_smul (φ y) (F (x - y))).symm
    | succ n ih =>
      funext x
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, ih]
      have hG1 : ContDiff ℝ 1 (iteratedFDeriv ℝ n (⇑F)) := F.contDiff.iteratedFDeriv_right (by simp)
      have hGc : HasCompactSupport (iteratedFDeriv ℝ n (⇑F)) := F.hasCompactSupport.iteratedFDeriv n
      have hfd := (HasCompactSupport.hasFDerivAt_convolution_right
        (ContinuousLinearMap.lsmul ℝ ℝ) (μ := volume) hGc
        φ.continuous.locallyIntegrable hG1 x).fderiv
      have hfun : (fun x => ∫ y, φ y • iteratedFDeriv ℝ n (⇑F) (x - y))
          = convolution (⇑φ) (iteratedFDeriv ℝ n (⇑F)) (ContinuousLinearMap.lsmul ℝ ℝ) volume := rfl
      have hfd' : fderiv ℝ (fun x => ∫ y, φ y • iteratedFDeriv ℝ n (⇑F) (x - y)) x
          = ∫ y, φ y • fderiv ℝ (iteratedFDeriv ℝ n (⇑F)) (x - y) := by
        rw [hfun, hfd]
        rfl
      rw [hfd']
      let C := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => ℂ) ℝ).symm.toContinuousLinearEquiv
      show C (∫ y, φ y • fderiv ℝ (iteratedFDeriv ℝ n (⇑F)) (x - y))
        = ∫ y, φ y • iteratedFDeriv ℝ (n + 1) (⇑F) (x - y)
      refine (ContinuousLinearEquiv.integral_comp_comm (𝕜 := ℝ) C
        (fun y : ℂ => φ y • fderiv ℝ (iteratedFDeriv ℝ n (⇑F)) (x - y))).symm.trans ?_
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      dsimp only
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
      exact C.map_smul (φ y) _
  rw [efun]
  exact congrFun (jets i) x

end IGBlueprint.Lib.N26_3
