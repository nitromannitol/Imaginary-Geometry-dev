import IGBlueprint.Lib.N6_1Gir
import IGBlueprint.Lib.N6_1

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N35_2
open IGBlueprint IGBlueprint.Lib.N6_1

/-- A unit density with second moment at most 17/16 preserves at least
one quarter of the probability of an event of mass at least one half. -/
theorem tilted_event_quarter {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ0 : ∀ x, 0≤Z x)
    (hZi : Integrable Z P) (hZ1 : ∫ x, Z x ∂P=1)
    (hZ2 : Integrable (fun x=>Z x^2) P) (hZ2b : ∫ x,Z x^2 ∂P≤17/16)
    {E : Set Ω} (hE : MeasurableSet E) (hPE : (1/2:ℝ≥0∞)≤P E) :
    (1/4:ℝ≥0∞)≤ weight P Z E := by
  have hfinite : weight P Z univ = 1 := by
    rw [weight,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ←ofReal_integral_eq_lintegral_ofReal hZi (ae_of_all _ hZ0),hZ1,ENNReal.ofReal_one]
  letI : IsProbabilityMeasure (weight P Z) := ⟨hfinite⟩
  have htv := tv_weight_le P hZ0 hZi hZ2 hZ1
  have htv' : tv P (weight P Z)≤1/4 := htv.trans (Real.sqrt_le_iff.2 ⟨by norm_num,by linarith⟩)
  have he := (IGBlueprint.Lib.N25_2.le_tv (μ := P) (ν := weight P Z) hE).trans htv'
  have hP' : (1/2:ℝ)≤(P E).toReal := by
    have h := ENNReal.toReal_mono (measure_ne_top P E) hPE
    norm_num at h
    exact h
  have hlow : (1/4:ℝ)≤(weight P Z E).toReal := by linarith [(abs_le.1 he).2]
  have hh := ENNReal.ofReal_le_ofReal hlow
  rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at hh
  simpa using hh

end IGBlueprint.Lib.N35_2
