import IGBlueprint.Lib.N21_2TraceHardy
import IGBlueprint.Lib.N21_2PointCov
import Mathlib.MeasureTheory.Integral.MeanInequalities

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_2
open IGBlueprint IGBlueprint.Lib N21_3 QuantumZipper QuantumZipper.K3 InteractingSLE InteractingSLE.LocalSets LQGMetric

/-- For small balls at the plane entrance point, the dual energy of
a bounded smooth density is of order radius to the fourth power. -/
theorem near_zero_dualNorm_bound {e : PlaneRay} (he : e.generated) (t : ℝ) :
    ∃ R : ℝ,0<R ∧ ∀ r : ℝ,0 < r → r ≤ R → ∀ φ : PlaneTest,tsupport φ⊆ball 0 r →
      ∀ B : ℝ,0≤B → (∀ z,|φ z|≤B) →
      dualNormSq (e.outside t) (zeroSpace (e.outside t)) (testMeasPos φ) ≤ ENNReal.ofReal (8*Real.pi^4*B^2*r^4) := by
  obtain ⟨R,hR,hL2⟩ := trace_small_ball_L2 he t
  refine ⟨R,hR,fun r hr hrR φ hφ B hB hbound=>?_⟩
  let V := e.outside t
  let μ := volume.restrict (ball (0:ℂ) r)
  haveI : IsFiniteMeasure μ := ⟨by simpa [μ] using (measure_ball_lt_top (μ:=volume) (x:=(0:ℂ)) (r:=r))⟩
  unfold dualNormSq
  refine iSup₂_le fun f hf=>?_ 
  have hE : 0<energyC f := by rw [← dirichletEnergyOn_eq_energyC hf.1.2.2]; exact hf.2
  rw [dirichletEnergyOn_eq_energyC hf.1.2.2]
  have hL := hL2 r hr hrR f hf.1
  have hF : Integrable (fun z=>|f z|) μ := (hf.1.1.continuous.abs.integrable_of_hasCompactSupport hf.1.2.1.abs).restrict
  have hMf : MemLp (fun z=>|f z|) 2 μ := (hf.1.1.continuous.abs.memLp_of_hasCompactSupport hf.1.2.1.abs)
  have hOne : MemLp (fun _ : ℂ=>(1:ℝ)) 2 μ := memLp_const _
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) (p:=2) (q:=2) (by norm_num [Real.holderConjugate_iff])
    (ae_of_all _ fun z=>abs_nonneg (f z)) (ae_of_all _ fun z=>zero_le_one) (by simpa using hMf) (by simpa using hOne)
  simp only [mul_one,Real.rpow_two,sq_abs,one_div,Real.one_rpow,integral_const,smul_eq_mul,mul_one] at hcs
  have hcs' : (∫ z,|f z|∂μ)≤Real.sqrt (∫ z,(f z)^2∂μ)*Real.sqrt (μ.real univ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
    convert hcs using 1 <;> norm_num
  have hvol : μ.real univ=Real.pi*r^2 := by
    unfold μ Measure.real
    rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr.le]
    simp [mul_comm,NNReal.coe_real_pi]
  have hI : |∫ z,f z∂testMeasPos φ|≤B*(∫ z,|f z|∂μ) := by
    rw [integral_testMeasPos_K3 φ.continuous.measurable]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul,← integral_indicator measurableSet_ball]
    apply integral_mono_ae
    · exact ((φ.continuous.max continuous_const).mul hf.1.1.continuous).norm.integrable_of_hasCompactSupport (hf.1.2.1.mul_left.norm)
    · exact (((hf.1.1.continuous.abs.integrable_of_hasCompactSupport hf.1.2.1.abs).const_mul B).indicator measurableSet_ball)
    · refine ae_of_all _ fun z=>?_
      change ‖max (φ z) 0 * f z‖ ≤ (ball (0:ℂ) r).indicator (fun z=>B*|f z|) z
      by_cases hz : z∈ball (0:ℂ) r
      · rw [indicator_of_mem hz,norm_mul,Real.norm_of_nonneg (le_max_right _ _),Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (max_le (le_trans (le_abs_self _) (hbound z)) hB) (abs_nonneg _)
      · rw [indicator_of_notMem hz,image_eq_zero_of_notMem_tsupport (fun h=>hz (hφ h)),max_self,zero_mul,norm_zero]
  have hI2 : (∫ z,f z∂testMeasPos φ)^2≤B^2*((∫ z,(f z)^2∂μ)*(μ.real univ)) := by
    have h := hI.trans (mul_le_mul_of_nonneg_left hcs' hB)
    have h0 : 0≤∫ z,f z^2∂μ := integral_nonneg fun z=>sq_nonneg _
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt h0,Real.sq_sqrt (measureReal_nonneg)] at this
    exact this
  have hN : (∫ z,f z∂testMeasPos φ)^2≤(8*Real.pi^4*B^2*r^4)*energyC f := by
    rw [hvol] at hI2
    have h' := hI2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hL (by positivity)) (sq_nonneg B))
    refine h'.trans_eq ?_
    unfold energyC
    field_simp [Real.pi_ne_zero]
    ring
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ hE).2 hN)

end IGBlueprint.Lib.N21_2
