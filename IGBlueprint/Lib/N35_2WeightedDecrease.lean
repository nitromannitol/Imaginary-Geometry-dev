import IGBlueprint.Lib.N35_2Contraction
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N35_2

/-- The reciprocal power of a nonnegative decreasing primitive controls
the weighted total variation uniformly as the cutoff tends to zero. -/
theorem weighted_decrease_bound {T p ε : ℝ} (hT : 0 ≤ T) (hp : 0 < p) (hp' : p < 1) (hε : 0 < ε)
    {D S u : ℝ → ℝ} (hu : IntervalIntegrable u volume 0 T)
    (hu0 : ∀ᵐ t ∂volume.restrict (Icc 0 T), 0 ≤ u t)
    (hD : ∀ t, D t = D 0-∫ r in (0:ℝ)..t, u r)
    (hDS : ∀ t ∈ Icc 0 T, 0 ≤ D t ∧ D t ≤ S t)
    (hSc : ContinuousOn S (Icc 0 T)) :
    (∫ t in (0:ℝ)..T, (max ε (S t))^(-p)*u t) ≤ (D 0)^(1-p)/(1-p) := by
  let g := fun y : ℝ => (max ε y)^(-p)
  let F := fun y : ℝ => ∫ z in (0:ℝ)..y, g z
  have hg : Continuous g := (continuous_const.max continuous_id).rpow_const fun y => Or.inl (ne_of_gt (hε.trans_le (le_max_left ε y)))
  have hgb (y : ℝ) : g y ≤ ε^(-p) := Real.rpow_le_rpow_of_nonpos hε (le_max_left _ _) (neg_nonpos.2 hp.le)
  have hg0 (y : ℝ) : 0 ≤ g y := Real.rpow_nonneg (hε.le.trans (le_max_left _ _)) _
  have hFd (y : ℝ) : HasDerivAt F (g y) y :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      hg.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuousAt
  have hFL : LipschitzWith (ε^(-p)).toNNReal F := lipschitzWith_of_nnnorm_deriv_le
    (fun y => (hFd y).differentiableAt) fun y => by
      rw [←NNReal.coe_le_coe,coe_nnnorm,(hFd y).deriv,Real.norm_eq_abs,abs_of_nonneg (hg0 y),Real.toNNReal_of_nonneg (Real.rpow_nonneg hε.le _)]
      exact hgb y
  have hDc : AbsolutelyContinuousOnInterval D 0 T := by
    have he : D = fun t => D 0-∫ r in (0:ℝ)..t, u r := funext hD
    rw [he]
    exact (contDiff_const.contDiffOn.absolutelyContinuousOnInterval).sub (hu.absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))
  have hAC := hFL.comp_absolutelyContinuousOnInterval hDc
  have hI : (∫ t in (0:ℝ)..T, g (D t)*u t) = F (D 0)-F (D T) := by
    have he : (∫ t in (0:ℝ)..T, deriv (F ∘ D) t) = F (D T)-F (D 0) := hAC.integral_deriv_eq_sub
    have hde : ∀ᵐ t ∂volume, t ∈ uIoc 0 T → deriv (F ∘ D) t = -(g (D t)*u t) := by
      filter_upwards [hu.ae_hasDerivAt_integral] with t ht hmem
      have hdt : HasDerivAt D (-u t) t := by
        rw [show D = fun t => D 0-∫ r in (0:ℝ)..t, u r from funext hD]
        exact (ht (uIoc_subset_uIcc hmem) 0 (by simp)).const_sub _
      exact ((hFd (D t)).comp t hdt).deriv.trans (by ring)
    rw [intervalIntegral.integral_congr_ae hde,intervalIntegral.integral_neg] at he
    linarith
  have hDi : IntervalIntegrable (fun t => g (D t)*u t) volume 0 T :=
    hu.continuousOn_mul (hg.continuousOn.comp hDc.continuousOn (mapsTo_univ _ _))
  have hSi : IntervalIntegrable (fun t => g (S t)*u t) volume 0 T :=
    hu.continuousOn_mul ((hg.continuousOn.comp hSc (mapsTo_univ _ _)).mono (by rw [uIcc_of_le hT]))
  have hle : (∫ t in (0:ℝ)..T, g (S t)*u t) ≤ ∫ t in (0:ℝ)..T, g (D t)*u t := by
    apply intervalIntegral.integral_mono_ae_restrict hT hSi hDi
    filter_upwards [hu0,ae_restrict_mem measurableSet_Icc] with t ht hmem
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (hε.trans_le (le_max_left _ _))
      (max_le_max_left ε (hDS t hmem).2) (neg_nonpos.2 hp.le)) ht
  have hD0 := (hDS 0 ⟨le_rfl,hT⟩).1
  have hDT := (hDS T ⟨hT,le_rfl⟩).1
  have hFT : 0 ≤ F (D T) := intervalIntegral.integral_nonneg hDT (fun y _ => hg0 y)
  have hF0 : F (D 0) ≤ (D 0)^(1-p)/(1-p) := by
    have hi := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := D 0) (r := -p) (by linarith)
    have hle' : (∫ z in (0:ℝ)..D 0, g z) ≤ ∫ z in (0:ℝ)..D 0, z^(-p) := by
      apply intervalIntegral.integral_mono_ae_restrict hD0 (hg.intervalIntegrable _ _) hi
      filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (μ := volume) (ae_iff.2 (by simp : volume {z : ℝ | ¬ z ≠ 0} = 0))] with y hy hn
      exact Real.rpow_le_rpow_of_nonpos (lt_of_le_of_ne hy.1 hn.symm) (le_max_right _ _) (neg_nonpos.2 hp.le)
    rw [integral_rpow (Or.inl (by linarith : -1 < -p)),Real.zero_rpow (by linarith : -p+1 ≠ 0),sub_zero] at hle'
    simpa [sub_eq_add_neg,add_comm] using hle'
  exact hle.trans (hI ▸ (sub_le_self _ hFT).trans hF0)

end IGBlueprint.Lib.N35_2
