import IGBlueprint.Lib.N4_1AmbientSuccessfulMean
import IGBlueprint.Lib.N4_1AmbientBrownianStop

/-! An original local tested mean agrees with the true full-record
mean exactly on successful localization. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito N2_2Adapt N2_2Integrand
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {σ T : Ω → ℝ≥0}

theorem ambient_local_original_mean (hB : IsFilteredBrownianReal F B P)
    (hBc : ∀ ω, Continuous (B · ω))
    (hW : ∀ t, Measurable[F t] (drvW X t)) (hWc : ∀ ω, Continuous (drvW X · ω))
    (hW0 : ∀ ω, (X ω).W 0=0)
    (hg : ∀ ω, IsGeneratingTrace (X ω).W (X ω).life (X ω).η)
    (hσ : IsStoppingTime F (stopE σ)) (hle : ∀ ω, (σ ω:ℝ≥0∞)≤(X ω).life)
    (hTm : Measurable T) (ξ : HTest) (m : ℝ) {M₀ : Ω → ℝ}
    (hFull : TendstoInMeasure P (predSum (stoppedProcess B (stopE T)) (ambientTestedPoisson (drvW X) T ξ))
      atTop (fun ω => m-M₀ ω)) :
    ∃ Mloc : Ω → ℝ,
      TendstoInMeasure P (predSum (stoppedProcess B (stopE σ)) (ambientTestedPoisson (drvW X) σ ξ))
      atTop (fun ω => m-Mloc ω) ∧
      ∀ᵐ ω ∂P, σ ω=T ω → Mloc ω=M₀ ω := by
  have hp := ambient_tested_poisson_data hW hWc hW0 hg hσ hle ξ
  have hX := ambient_continuous_brownian_sqMart hB hBc hσ
  obtain ⟨J,hJ,_,hlim⟩ := hX.exists_limit_predSum hσ.measurable' hp
  let Mloc (ω : Ω) := m-J ω
  have he : J=fun ω => m-Mloc ω := by funext ω; simp [Mloc]
  have hσm := ENNReal.measurable_toNNReal.comp hσ.measurable'
  have hsuccess := ambient_successful_mean ξ hlim hFull hσm hTm
  refine ⟨Mloc,he ▸ hlim,?_⟩
  filter_upwards [hsuccess] with ω hω hEq
  change m-J ω=M₀ ω
  rw [hω hEq]
  ring

end IGBlueprint.Lib.N4_1
