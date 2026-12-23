import IGBlueprint.Gauges
import LQGMetric.Field.Measurable

/-! Conditioning a split mean on an event known at the observation (Lib for node 30.2). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric
open scoped ENNReal

namespace IGBlueprint.Lib.N30_2Fin

variable {Ω : Type} {G mΩ : MeasurableSpace Ω} {P : Measure Ω}

theorem condExp_smul_measure' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [IsFiniteMeasure P] (hG : G ≤ mΩ) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) {f : Ω → E}
    (hf : Integrable f P) : condExp G (c • P) f =ᵐ[P] condExp G P f := by
  have : IsFiniteMeasure (c • P) := ⟨by
    rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc'.lt_top (measure_lt_top _ _)⟩
  have h : condExp G P f =ᵐ[c • P] condExp G (c • P) f := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hG (hf.smul_measure hc')
      (fun s _ _ => (integrable_condExp.smul_measure hc').integrableOn) (fun s hs _ => ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable
    rw [Measure.restrict_smul, integral_smul_measure, integral_smul_measure, setIntegral_condExp hG hf hs]
  have h' := (Measure.ae_ennreal_smul_measure_iff hc).1 h
  filter_upwards [h'] with x hx using hx.symm

theorem integrable_cis {U : Window} [IsFiniteMeasure P] {h : Ω → Fld U} (hh : AEMeasurable h P) (φ : Test U) :
    Integrable (fun ω => cis (h ω φ)) P := by
  refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
  have h1 : AEMeasurable (fun ω => h ω φ) P := (measurable_distOn_apply φ).comp_aemeasurable hh
  have h2 : Measurable cis := by unfold cis; fun_prop
  exact (h2.comp_aemeasurable h1).aestronglyMeasurable

/-- A split mean stays a split mean after conditioning on an event of the observation and
rescaling. -/
theorem splitMean_restrict [IsFiniteMeasure P] (hG : G ≤ mΩ) {b : Background} {h M : Ω → Fld b.U}
    {A : Ω → Window} (hh : AEMeasurable h P) (hs : letI := mΩ; SplitMean b P G h A M)
    {E : Set Ω} (hE : MeasurableSet[G] E) {c : ℝ≥0∞} (hc : c ≠ 0) (hc' : c ≠ ∞) :
    letI := mΩ; SplitMean b (c • P.restrict E) G h A M := by
  let _ := mΩ
  have hac : c • P.restrict E ≪ P := (Measure.smul_absolutelyContinuous).trans Measure.absolutelyContinuous_restrict
  have hrec : ∀ {X : Type} [MeasurableSpace X] {Y : Ω → X}, Recorded P G Y → Recorded (c • P.restrict E) G Y :=
    fun {X} _ {Y} hY => ⟨hY.1.mono_ac hac, fun B hB => by
      obtain ⟨C, hC, he⟩ := hY.2 B hB
      exact ⟨C, hC, hac.ae_le he⟩⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hs
  refine ⟨hrec h1, h2.mono_ac hac, hrec h3, hac.ae_le h4, h5.mono_ac hac, fun B hB => ?_, fun φ => ?_⟩
  · obtain ⟨C, hC, he⟩ := h6 B hB
    exact ⟨C, hC, hac.ae_le he⟩
  · have hi : Integrable (fun ω => cis ((h ω - M ω) φ)) P := by
      have hm : AEMeasurable (fun ω => (h ω - M ω) φ) P := by
        have := ((measurable_distOn_apply φ).comp_aemeasurable hh).sub
          ((measurable_distOn_apply φ).comp_aemeasurable h2)
        exact this
      refine Integrable.of_bound (C := 1) ?_ (ae_of_all _ fun ω => (Complex.norm_exp_ofReal_mul_I _).le)
      have h2 : Measurable cis := by unfold cis; fun_prop
      exact (h2.comp_aemeasurable hm).aestronglyMeasurable
    have e1 := condExp_smul_measure' (P := P.restrict E) hG hc hc' hi.restrict
    have e2 := condExp_restrict_ae_eq_restrict hG hE hi
    have e3 := ae_restrict_of_ae (s := E) (h7 φ)
    refine (Measure.ae_ennreal_smul_measure_iff hc).2 ?_
    filter_upwards [e1, e2, e3] with ω a1 a2 a3
    rw [a1, a2, a3]

/-- The probability conditioned on a positive event. -/
theorem isProbability_cond [IsFiniteMeasure P] {E : Set Ω} (hE : P E ≠ 0) :
    IsProbabilityMeasure ((P E)⁻¹ • P.restrict E) := ⟨by
  rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hE (measure_ne_top _ _)⟩

end IGBlueprint.Lib.N30_2Fin
