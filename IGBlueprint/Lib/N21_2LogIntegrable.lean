import IGBlueprint.Lib.N21_2EarlyGreen
import LQGMetric.Field.MarkovGermVer2S
import LQGMetric.Field.ExistHeatCov
import IGBlueprint.Lib.N2_3Restrict

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal
namespace IGBlueprint.Lib.N21_2
open IGBlueprint LQGMetric MarkovGermVer

/-- The logarithmic singularity is integrable against products of
compactly supported smooth tests. -/
theorem integrable_test_log_prod {W : Window} (φ : Test W) :
    Integrable (fun p : ℂ × ℂ=>φ p.1*φ p.2*Real.log ‖p.1-p.2‖)
      ((volume:Measure ℂ).prod volume) := by
  obtain ⟨R,hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M,hM⟩ := φ.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  have hM0 : 0≤M := (norm_nonneg _).trans (hM 0)
  let r := max 0 R
  have hr : 0≤r := le_max_left _ _
  have hdom : Integrable (fun p : ℂ × ℂ=>M*(|φ p.1| *schurKer r (p.1-p.2)))
      ((volume:Measure ℂ).prod volume) := by
    apply Integrable.const_mul
    have hh : Integrable (fun p : ℂ × ℂ=>|φ p.1| *schurKer r p.2) ((volume:Measure ℂ).prod volume) :=
      (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport).abs.mul_prod (integrable_schurKer r)
    have hm := (measurePreserving_prod_sub (volume:Measure ℂ) (volume:Measure ℂ)).integrable_comp_of_integrable hh
    refine hm.congr (ae_of_all _ fun p=>?_ )
    simp only [Function.comp_apply]
    have hsym : schurKer r (p.2-p.1)=schurKer r (p.1-p.2) := by
      unfold schurKer
      rw [LQGMetric.GFFExist.logBallFun_sub_comm]
      congr 1
      by_cases h : p.2-p.1∈closedBall (0:ℂ) (2*r)
      · have h' : p.1-p.2∈closedBall (0:ℂ) (2*r) := by simpa only [mem_closedBall_zero_iff,norm_sub_rev] using h
        rw [indicator_of_mem h,indicator_of_mem h']
      · have h' : p.1-p.2∉closedBall (0:ℂ) (2*r) := by simpa only [mem_closedBall_zero_iff,norm_sub_rev] using h
        rw [indicator_of_notMem h,indicator_of_notMem h']
    rw [hsym]
  refine hdom.mono' ?_ (ae_of_all _ fun p=>?_ )
  · exact ((((φ.continuous.measurable.comp measurable_fst).mul (φ.continuous.measurable.comp measurable_snd)).mul
      (Real.measurable_log.comp (measurable_fst.sub measurable_snd).norm))).aestronglyMeasurable
  · rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs]
    by_cases hx : p.1∈tsupport φ
    · by_cases hy : p.2∈tsupport φ
      · have hx' : ‖p.1‖≤r := (mem_closedBall_zero_iff.1 (hR hx)).trans (le_max_right _ _)
        have hy' : ‖p.2‖≤r := (mem_closedBall_zero_iff.1 (hR hy)).trans (le_max_right _ _)
        calc |φ p.1| * |φ p.2| * |Real.log ‖p.1-p.2‖|
          ≤ |φ p.1| *M*schurKer r (p.1-p.2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hM p.2) (abs_nonneg _))
                (abs_log_le_schurKer hr hx' hy') (abs_nonneg _) (mul_nonneg (abs_nonneg _) hM0)
          _ = _ := by ring
      · rw [image_eq_zero_of_notMem_tsupport hy,abs_zero,mul_zero,zero_mul]
        exact mul_nonneg hM0 (mul_nonneg (abs_nonneg _) (schurKer_nonneg hr _))
    · rw [image_eq_zero_of_notMem_tsupport hx,abs_zero,zero_mul,zero_mul,zero_mul,mul_zero]

end IGBlueprint.Lib.N21_2
