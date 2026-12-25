import MoTWeld.Defs
import IGBlueprint.S76Quantum
import MoT.S05M6

/-!
# The centering of a strip field at the median of its area

The median of the smoothed real marginal of the area is unique and a measurable function of the measure. So the centering of a strip field, a real
translation by the median, is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Weld.Disk

/-- The real marginal, smoothed by the standard Gaussian. -/
def smooth₁ (μ : Measure ℂ) : Measure ℝ := (μ.map Complex.re).conv (gaussianReal 0 1)

theorem smooth_apply (μ : Measure ℂ) {B : Set ℝ} (hB : MeasurableSet B) :
    smooth₁ μ B = ∫⁻ z, gaussianReal 0 1 ((fun y => z.re + y) ⁻¹' B) ∂μ := by
  have hm : Measurable fun x : ℝ => gaussianReal 0 1 ((fun y => x + y) ⁻¹' B) :=
    measurable_measure_prodMk_left (measurable_add hB)
  unfold smooth₁
  rw [← lintegral_indicator_one hB, Measure.lintegral_conv (measurable_one.indicator hB)]
  have e : ∀ x : ℝ, ∫⁻ y, B.indicator (1 : ℝ → ℝ≥0∞) (x + y) ∂gaussianReal 0 1 = gaussianReal 0 1 ((fun y => x + y) ⁻¹' B) := fun x => by
    rw [← lintegral_indicator_one (hB.preimage (measurable_const_add x))]
    rfl
  simp only [e]
  exact lintegral_map hm Complex.measurable_re

theorem measurable_smooth {B : Set ℝ} (hB : MeasurableSet B) : Measurable fun μ : Measure ℂ => smooth₁ μ B := by
  have hm : Measurable fun x : ℝ => gaussianReal 0 1 ((fun y => x + y) ⁻¹' B) :=
    measurable_measure_prodMk_left (measurable_add hB)
  simp only [smooth_apply _ hB]
  exact Measure.measurable_lintegral (hm.comp Complex.measurable_re)

theorem smooth_univ (μ : Measure ℂ) : smooth₁ μ univ = μ univ := by
  rw [smooth_apply _ MeasurableSet.univ]; simp

theorem smooth_ac (μ : Measure ℂ) : smooth₁ μ ≪ volume :=
  Measure.conv_absolutelyContinuous (gaussianReal_absolutelyContinuous 0 one_ne_zero)

theorem smooth_Ioc_pos {μ : Measure ℂ} (h0 : μ univ ≠ 0) {x y : ℝ} (h : x < y) : 0 < smooth₁ μ (Ioc x y) := by
  rw [smooth_apply _ measurableSet_Ioc]
  have hm : Measurable fun z : ℂ => gaussianReal 0 1 ((fun t => z.re + t) ⁻¹' Ioc x y) :=
    (measurable_measure_prodMk_left (measurable_add measurableSet_Ioc)).comp Complex.measurable_re
  refine (lintegral_pos_iff_support hm).2 ?_
  have e : Function.support (fun z : ℂ => gaussianReal 0 1 ((fun t => z.re + t) ⁻¹' Ioc x y)) = univ := by
    refine eq_univ_of_forall fun z => ?_
    rw [Function.mem_support]
    intro h1
    have h2 := gaussianReal_absolutelyContinuous' 0 one_ne_zero h1
    rw [preimage_const_add_Ioc, Real.volume_Ioc, ENNReal.ofReal_eq_zero] at h2
    linarith
  rw [e]
  exact pos_iff_ne_zero.2 h0

theorem smooth_strict {μ : Measure ℂ} (h0 : μ univ ≠ 0) (h1 : μ univ ≠ ⊤) : StrictMono fun x => smooth₁ μ (Iic x) := by
  intro x y h
  have e : Iic y = Iic x ∪ Ioc x y := (Iic_union_Ioc_eq_Iic h.le).symm
  have hf : smooth₁ μ (Iic x) ≠ ⊤ := ne_top_of_le_ne_top (by rwa [smooth_univ]) (measure_mono (subset_univ _))
  show smooth₁ μ (Iic x) < smooth₁ μ (Iic y)
  rw [e, measure_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc]
  exact ENNReal.lt_add_right hf (smooth_Ioc_pos h0 h).ne'

/-- A probability measure without atoms on the line has a median. -/
theorem exists_half (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ x, ν {x} = 0) : ∃ m, ν (Iic m) = 1 / 2 := by
  have hc : Continuous (cdf ν) := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rw [(monotone_cdf ν).continuousAt_iff_leftLim_eq_rightLim, StieltjesFunction.rightLim_eq]
    have h1 := (cdf ν).measure_singleton x
    rw [measure_cdf, hν, eq_comm, ENNReal.ofReal_eq_zero] at h1
    exact le_antisymm ((monotone_cdf ν).leftLim_le le_rfl) (by linarith)
  obtain ⟨m, hm⟩ : (1 / 2 : ℝ) ∈ range (cdf ν) := by
    refine mem_range_of_exists_le_of_exists_ge hc ?_ ?_
    · exact (((tendsto_cdf_atBot ν).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))).exists
    · exact (((tendsto_cdf_atTop ν).eventually_const_le (by norm_num : (1 / 2 : ℝ) < 1))).exists
  refine ⟨m, ?_⟩
  rw [← ofReal_cdf, hm, ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

theorem exists_median {μ : Measure ℂ} (h0 : μ univ ≠ 0) (h1 : μ univ ≠ ⊤) : ∃ m, smoothedMedianAt μ m := by
  set c := μ univ with hc
  have hp : IsProbabilityMeasure (c⁻¹ • smooth₁ μ) := ⟨by
    rw [Measure.smul_apply, smooth_univ, smul_eq_mul, ENNReal.inv_mul_cancel h0 h1]⟩
  obtain ⟨m, hm⟩ := exists_half (c⁻¹ • smooth₁ μ) fun x => by
    rw [Measure.smul_apply, smooth_ac μ (measure_singleton x), smul_zero]
  refine ⟨m, ?_⟩
  show smooth₁ μ (Iic m) = c / 2
  rw [Measure.smul_apply, smul_eq_mul] at hm
  calc smooth₁ μ (Iic m) = c * (c⁻¹ * smooth₁ μ (Iic m)) := by rw [← mul_assoc, ENNReal.mul_inv_cancel h0 h1, one_mul]
    _ = c / 2 := by rw [hm, ENNReal.div_eq_inv_mul, mul_one, ENNReal.div_eq_inv_mul, mul_comm]

theorem median_unique {μ : Measure ℂ} (h0 : μ univ ≠ 0) (h1 : μ univ ≠ ⊤) {x y : ℝ} (hx : smoothedMedianAt μ x)
    (hy : smoothedMedianAt μ y) : x = y :=
  (smooth_strict h0 h1).injective (Eq.trans hx (Eq.symm hy))

/-- The translation of `centerDiskAtMedian`. -/
def med (μ : Measure ℂ) : ℝ := if μ univ ∈ Ioo 0 ⊤ then Classical.epsilon (smoothedMedianAt μ) else 0

theorem med_spec {μ : Measure ℂ} (h : μ univ ∈ Ioo 0 ⊤) : smoothedMedianAt μ (med μ) := by
  unfold med
  rw [ite_eq_left h]
  exact Classical.epsilon_spec (exists_median h.1.ne' h.2.ne)

theorem med_eq {μ : Measure ℂ} (h : μ univ ∈ Ioo 0 ⊤) {m : ℝ} (hm : smoothedMedianAt μ m) : med μ = m :=
  median_unique h.1.ne' h.2.ne (med_spec h) hm

/-- **The median is a measurable function of the measure.** -/
theorem measurable_med : Measurable med := by
  have hU : Measurable fun μ : Measure ℂ => μ univ := Measure.measurable_coe MeasurableSet.univ
  have hS : MeasurableSet {μ : Measure ℂ | μ univ ∈ Ioo 0 ⊤} := hU measurableSet_Ioo
  refine measurable_of_Iio fun q => ?_
  have e : med ⁻¹' Iio q = ({μ : Measure ℂ | μ univ ∈ Ioo 0 ⊤} ∩ {μ | μ univ / 2 < smooth₁ μ (Iic q)}) ∪
      ({μ : Measure ℂ | μ univ ∈ Ioo 0 ⊤}ᶜ ∩ {_μ | (0 : ℝ) < q}) := by
    ext μ
    by_cases h : μ univ ∈ Ioo 0 ⊤
    · have h1 : smooth₁ μ (Iic (med μ)) = μ univ / 2 := med_spec h
      simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, h, not_true, true_and, false_and, or_false]
      rw [← h1]
      exact ((smooth_strict h.1.ne' h.2.ne).lt_iff_lt).symm
    · have h1 : med μ = 0 := by unfold med; rw [ite_eq_right h]
      simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, h, not_false_eq_true, true_and, false_and, false_or, h1]
  rw [e]
  exact (hS.inter (measurableSet_lt (hU.div_const 2) (measurable_smooth measurableSet_Iic))).union
    (hS.compl.inter (MeasurableSet.const _))

/-! ## The centering -/

theorem conf_trans (m : ℝ) : Conf (fun z : ℂ => z + m) quantumStrip quantumStrip where
  diff := by fun_prop
  inj z _ w _ h := by simpa using h
  maps z hz := by
    rw [mem_strip] at hz ⊢
    simpa using hz

theorem corr_trans (γ m : ℝ) : corr γ (fun z : ℂ => z + m) = fun _ => 0 := by
  funext z
  have : deriv (fun z : ℂ => z + m) z = 1 := by simp
  simp [corr, this]

/-- The centering is a change of chart by the median. -/
theorem center_eq (γ : ℝ) (h : Fld quantumStrip) :
    centerDiskAtMedian γ h = chg γ quantumStrip (fun z => z + med (areaLimit γ h)) h := by
  unfold chg
  rw [corr_trans]
  rfl

/-- **The centering is measurable.** -/
theorem measurable_center {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : Measurable (centerDiskAtMedian γ) := by
  have ha : Measurable (areaLimit (U := quantumStrip) γ) := ((n76_1 γ hγ).1.2.1 quantumStrip).2.2.2.1
  have h1 := S05M6.measurable_chg_family (Ω := ℝ) γ (U := quantumStrip) (V := quantumStrip)
    (F := fun (m : ℝ) (z : ℂ) => z + m) conf_trans fun z _ => by fun_prop
  have h2 := h1.comp (measurable_id.prodMk (measurable_med.comp ha))
  have e : centerDiskAtMedian γ = _ := funext (center_eq γ)
  rw [e]
  exact h2

end MoT.Weld.Disk
