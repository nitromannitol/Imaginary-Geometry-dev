import IGBlueprint.Lib.N25_5BankProbeRead

/-! A uniform second moment for the actual jointly measurable probe
field gives almost-sure ordinary local integrability in the chart,
without an assumption that the harmonic representative itself was
initially given as a measurable random function. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N25_5BankFubini

/-- Jointly measurable readings with a uniform second moment are almost
surely integrable over every fixed finite-measure set of readings. -/
theorem ae_integrable_of_uniform_sq {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {ν : Measure X} [IsFiniteMeasure ν]
    {F : Ω × X → ℝ} (hm : Measurable F) {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ x, (∫⁻ ω, ENNReal.ofReal ((F (ω,x))^2) ∂P) ≤ C) :
    ∀ᵐ ω ∂P, Integrable (fun x => F (ω,x)) ν := by
  let H (p : Ω × X) := ENNReal.ofReal ‖F p‖
  have hH : Measurable H := ENNReal.measurable_ofReal.comp hm.norm
  have h1 (x : X) : (∫⁻ ω, H (ω,x) ∂P) ≤ 1+C := by
    calc
      _ ≤ ∫⁻ ω, (1:ℝ≥0∞) + ENNReal.ofReal ((F (ω,x))^2) ∂P := by
        apply lintegral_mono
        intro ω
        change H (ω,x) ≤ 1 + ENNReal.ofReal ((F (ω,x))^2)
        rw [show (1:ℝ≥0∞) = ENNReal.ofReal 1 by simp,← ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; nlinarith [sq_abs (F (ω,x))])
      _ = 1 + ∫⁻ ω, ENNReal.ofReal ((F (ω,x))^2) ∂P := by rw [lintegral_add_left measurable_const]; simp
      _ ≤ _ := by gcongr; exact h x
  have hi : (∫⁻ ω, ∫⁻ x, H (ω,x) ∂ν ∂P) ≠ ⊤ := by
    rw [lintegral_lintegral_swap hH.aemeasurable]
    refine ne_top_of_le_ne_top (b := (1+C)*ν univ) ?_ ?_
    · exact ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,hC⟩) (measure_ne_top _ _)
    · exact (lintegral_mono h1).trans_eq (lintegral_const _)
  have hHm : Measurable (fun ω => ∫⁻ x, H (ω,x) ∂ν) := hH.lintegral_prod_right'
  filter_upwards [ae_lt_top hHm hi] with ω hω
  exact ⟨(hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable,
    (hasFiniteIntegral_iff_norm _).2 hω⟩

end IGBlueprint.Lib.N25_5BankFubini
