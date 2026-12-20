import IGBlueprint.Lib.N4_1AmbientPairTestMean
import IGBlueprint.Lib.N4_1AmbientMeanLocalIntegrability

/-! The two physical marginals have the same reference scalar and initial
lift. Their tested residual difference is a simultaneous distribution
identity on the common record law. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory LQGMetric
namespace IGBlueprint.Lib.N4_1

theorem ambient_paired_physical_means {Y : Type} [MeasurableSpace Y]
    {μ ν : Measure Y} (hAC : μ≪ν) {U : Window}
    {M₁ M₂ : Y → Fld U} {a₁ a₂ : ℂ → ℝ} {d₁ d₂ : Y → ℂ → ℝ}
    (ha : EqOn a₁ a₂ (points U))
    (hmean : ∀ φ : Test U, ∃ (m : ℝ) (j : Y → ℝ),
      (∀ᵐ y ∂μ, Integrable (fun z => d₁ y z*φ z) ∧ Integrable (fun z => a₁ z*φ z) ∧
        M₁ y φ=m-j y-against a₁ φ-against (d₁ y) φ) ∧
      (∀ᵐ y ∂ν, Integrable (fun z => d₂ y z*φ z) ∧ Integrable (fun z => a₂ z*φ z) ∧
        M₂ y φ=m-j y-against a₂ φ-against (d₂ y) φ)) :
    let δ := fun y z => d₂ y z-d₁ y z
    ∀ᵐ y ∂μ, (∀ φ : Test U, Integrable (fun z => δ y z*φ z)) ∧
      (∀ φ : Test U, M₁ y φ-M₂ y φ=against (δ y) φ) := by
  intro δ
  have htest (φ : Test U) : ∀ᵐ y ∂μ, Integrable (fun z => δ y z*φ z) ∧
      M₁ y φ-M₂ y φ=against (δ y) φ := by
    obtain ⟨m,j,h₁,h₂⟩ := hmean φ
    filter_upwards [h₁,hAC.ae_le h₂] with y hy₁ hy₂
    exact ambient_pair_test_mean φ hy₁.2.1 hy₂.2.1 hy₁.1 hy₂.1 hy₁.2.2 hy₂.2.2 (fun z hz => by
      unfold δ
      rw [ha hz]
      ring)
  exact ambient_mean_simultaneous_of_test_integrable (fun φ => (htest φ).mono fun _ h => h.1)
    (fun i => (htest (comb U i)).mono fun _ h => h.2)

end IGBlueprint.Lib.N4_1
