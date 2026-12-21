import IGBlueprint.Lib.N4_1AmbientBankCertificate
import IGBlueprint.Lib.N4_1AmbientRecordBoundaryRead

/-! The protected bank condition has a countable Borel certificate on
the actual physical record, through the inverse and passive reads. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Topology QuantumZipper InteractingSLE Classical
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

def ambientRecordCenteredCorrection {Y : Type} (q : ℝ) (w v : Word)
    (R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)) (J : Set ℂ) (ψ : ℂ → ℂ) (a₀ : ℂ → ℝ)
    (d : Y) (z : ℂ) : ℝ :=
  if z∈H then -ambientRecordPointTarget q w v R₁ R₂ J ψ a₀ (d,ambientRecordInverse R₁ d z) else 0

theorem ambient_record_centered_correction_measurable {Y : Type} [MeasurableSpace Y] {q : ℝ} {w v : Word}
    {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hR₁ : Measurable R₁) (hR₂ : Measurable R₂)
    (hc₁ : ∀ d, Continuous (R₁ d).2) (hc₂ : ∀ d, Continuous (R₂ d).2)
    {J : Set ℂ} (hJ : MeasurableSet J) {ψ : ℂ → ℂ} (hψ : Measurable ψ)
    {a₀ : ℂ → ℝ} (ha₀ : Measurable a₀) (z : ℂ) :
    Measurable (fun d => ambientRecordCenteredCorrection q w v R₁ R₂ J ψ a₀ d z) := by
  by_cases hz : z∈H
  · simp only [ambientRecordCenteredCorrection,if_pos hz]
    exact ((ambient_record_point_target_measurable hR₁ hR₂ hc₁ hc₂ hJ hψ ha₀).comp
      (measurable_id.prodMk (ambient_record_inverse_measurable hR₁ hc₁ hz))).neg
  · simp only [ambientRecordCenteredCorrection,if_neg hz]
    exact measurable_const

theorem ambient_record_bank_certificate_measurable {Y : Type} [MeasurableSpace Y] {q : ℝ} {w v : Word}
    {R₁ R₂ : Y → ℝ≥0∞ × (ℝ≥0 → ℝ)} (hR₁ : Measurable R₁) (hR₂ : Measurable R₂)
    (hc₁ : ∀ d, Continuous (R₁ d).2) (hc₂ : ∀ d, Continuous (R₂ d).2)
    {J : Set ℂ} (hJ : MeasurableSet J) {ψ : ℂ → ℂ} (hψ : Measurable ψ)
    {a₀ : ℂ → ℝ} (ha₀ : Measurable a₀) (l r : ℝ) (D : ℕ → ℂ) :
    MeasurableSet {d | ambientBankCertificate D
      (ambientRecordPassive R₁ d l-(R₁ d).2 (R₁ d).1.toNNReal)
      (ambientRecordPassive R₁ d r-(R₁ d).2 (R₁ d).1.toNNReal)
      (ambientRecordCenteredCorrection q w v R₁ R₂ J ψ a₀ d)} := by
  have hW : Measurable (fun d => (R₁ d).2 (R₁ d).1.toNNReal) :=
    (measurable_uncurry_of_continuous_of_measurable hc₁
      (fun t => (measurable_pi_apply t).comp hR₁.snd)).comp
      ((ENNReal.measurable_toNNReal.comp hR₁.fst).prodMk measurable_id)
  exact ambient_bank_certificate_measurable_at_probes
    ((ambient_record_passive_measurable hR₁ hc₁ l).sub hW)
    ((ambient_record_passive_measurable hR₁ hc₁ r).sub hW) D
    (fun k => ambient_record_centered_correction_measurable hR₁ hR₂ hc₁ hc₂ hJ hψ ha₀ (D k))

end IGBlueprint.Lib.N4_1
