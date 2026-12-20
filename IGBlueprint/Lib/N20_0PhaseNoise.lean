import IGBlueprint.Lib.N20_0Angular
import IGBlueprint.Lib.N20_2Rad
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Real ENNReal

namespace IGBlueprint.Lib.N20_0

local instance : Fact (0 < fullTurn) := ⟨by unfold fullTurn; linarith [Real.pi_pos]⟩

/-- A normalized angular seed on the additive circle, with no choice of real
lift in its probability law. -/
def circleAngleLaw : Measure (AddCircle fullTurn) := normalize volume

def circlePhase : AddCircle fullTurn → ℂ := AddCircle.liftIoc fullTurn 0 cis

theorem circlePhase_coe (x : ℝ) : circlePhase (x : AddCircle fullTurn) = cis x := by
  let y := ((AddCircle.equivIoc fullTurn 0) (x : AddCircle fullTurn) : ℝ)
  have hy : (y : AddCircle fullTurn) = (x : AddCircle fullTurn) := AddCircle.coe_equivIoc
  have hzero : ((x - y : ℝ) : AddCircle fullTurn) = 0 := by rw [AddCircle.coe_sub, hy, sub_self]
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff fullTurn).1 hzero
  have hy' : y = x - 2 * π * (k : ℝ) := by
    simp only [zsmul_eq_mul, fullTurn] at hk
    linarith
  change cis y = cis x
  rw [hy', N20_2.cis_sub_int_mul]

theorem measurable_circlePhase : Measurable circlePhase := by
  have hC : Continuous cis := by unfold cis; fun_prop
  apply (AddCircle.liftIoc_continuous (p := fullTurn) (a := 0) ?_ hC.continuousOn).measurable
  rw [zero_add, ← circlePhase_coe, ← circlePhase_coe]
  rw [AddCircle.coe_period]
  rfl

theorem circleAngleLaw_probability : IsProbabilityMeasure circleAngleLaw := by
  refine ⟨?_⟩
  unfold circleAngleLaw normalize
  rw [Measure.smul_apply, smul_eq_mul, AddCircle.measure_univ,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.2 Fact.out) ENNReal.ofReal_ne_top]

theorem circleAngleLaw_shift (c : AddCircle fullTurn) :
    circleAngleLaw.map (fun p => p + c) = circleAngleLaw := by
  unfold circleAngleLaw normalize
  have hm : Measurable (fun p : AddCircle fullTurn => p + c) := measurable_id.add_const c
  rw [Measure.map_smul _ hm.aemeasurable, map_add_right_eq_self]

theorem circleAngleLaw_map_phase : circleAngleLaw.map circlePhase = uniformPhase := by
  have hm : Measurable cis := by
    have hc : Continuous cis := by unfold cis; fun_prop
    exact hc.measurable
  have hproj : (volume.restrict (Ico 0 fullTurn)).map (fun x : ℝ => (x : AddCircle fullTurn)) = volume := by
    rw [restrict_Ico_eq_restrict_Ioc]
    simpa only [zero_add] using (AddCircle.measurePreserving_mk fullTurn 0).map_eq
  have hmap : ((volume.restrict (Ico 0 fullTurn)).map cis) = (volume : Measure (AddCircle fullTurn)).map circlePhase := by
    rw [← hproj, Measure.map_map measurable_circlePhase AddCircle.measurable_mk']
    congr 1
    funext x
    exact (circlePhase_coe x).symm
  simp only [circleAngleLaw, uniformPhase, normalize, AddCircle.measure_univ,
    Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico, sub_zero]
  rw [Measure.map_smul _ measurable_circlePhase.aemeasurable, Measure.map_smul _ hm.aemeasurable, hmap]

/-- A random translation of an independent uniform angular seed, depending
measurably on the entire noise sample, retains the product law. -/
theorem map_addCircle_random_shift {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {c : Ω → AddCircle fullTurn} (hc : Measurable c) :
    (P.prod circleAngleLaw).map (fun p : Ω × AddCircle fullTurn => (p.1, p.2 + c p.1)) = P.prod circleAngleLaw := by
  letI : IsProbabilityMeasure circleAngleLaw := circleAngleLaw_probability
  let R (p : Ω × AddCircle fullTurn) := (p.1, p.2 + c p.1)
  have hm : Measurable R := measurable_fst.prodMk (measurable_snd.add (hc.comp measurable_fst))
  ext S hS
  rw [Measure.map_apply hm hS, Measure.prod_apply (hm hS), Measure.prod_apply hS]
  apply lintegral_congr fun ω => ?_
  have he : Prod.mk ω ⁻¹' (R ⁻¹' S) = (fun p => p + c ω) ⁻¹' (Prod.mk ω ⁻¹' S) := rfl
  have hmc : Measurable (fun p : AddCircle fullTurn => p + c ω) := measurable_id.add_const _
  rw [he, ← Measure.map_apply hmc (measurable_prodMk_left hS), circleAngleLaw_shift]

end IGBlueprint.Lib.N20_0
