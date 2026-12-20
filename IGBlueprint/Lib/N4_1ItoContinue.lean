import IGBlueprint.Lib.N4_1ItoExp
import IGBlueprint.Lib.ChartSplice

/-! Continue the chart martingale by fresh increments of the original
Brownian motion. Its clock then runs at unit speed beyond the stop. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal
namespace IGBlueprint.Lib.N4_1
open ChartIto

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ℝ≥0 mΩ} {M I B : ℝ≥0 → Ω → ℝ} {K : ℝ} {σ : Ω → ℝ≥0}

theorem continued_exp (hB : IsFilteredBrownianReal 𝓕 B P)
    (hBc : ∀ ω, Continuous (B · ω)) (hσ : IsStoppingTime 𝓕 fun ω => (σ ω : WithTop ℝ≥0))
    (hM : Martingale M 𝓕 P) (hQ : Martingale (fun t ω => M t ω ^ 2 - I t ω) 𝓕 P)
    (hmc : ∀ ω, Continuous (M · ω)) (hic : ∀ ω, Continuous (I · ω))
    (him : StronglyAdapted 𝓕 I)
    (hmσ : ∀ t ω, M (min t (σ ω)) ω = M t ω) (hiσ : ∀ t ω, I (min t (σ ω)) ω = I t ω)
    (hmK : ∀ t ω, |M t ω| ≤ K) (hiK : ∀ t ω, |I t ω| ≤ K)
    (hbK : ∀ t ω, |B (min t (σ ω)) ω| ≤ K) (hσK : ∀ ω, (σ ω : ℝ) ≤ K)
    (hi : ∀ ω, I 0 ω = 0)
    (hs : ∀ p q : ℝ≥0, p ≤ q → ∀ ω, 0 ≤ I q ω - I p ω ∧
      I q ω - I p ω ≤ K * ((q : ℝ) - p)) (ν : ℝ) :
    Martingale (fun t ω => Real.exp (ν * (M t ω + (B t ω - B (min t (σ ω)) ω)) -
      ν ^ 2 * (I t ω + ((t : ℝ) - ↑(min t (σ ω)))) / 2)) 𝓕 P := by
  haveI := hB.isProbabilityMeasure'
  let H := fun t ω => ν * M t ω - ν ^ 2 * I t ω / 2
  have hHm : ∀ t, Measurable[𝓕 t] (H t) := fun t =>
    (measurable_const.mul (hM.stronglyAdapted t).measurable).sub
      ((measurable_const.mul (him t).measurable).div_const 2)
  have hHc : ∀ ω, Continuous (H · ω) := fun ω =>
    (continuous_const.mul (hmc ω)).sub ((continuous_const.mul (hic ω)).div_const 2)
  have hHσ : ∀ t ω, H (min t (σ ω)) ω = H t ω := by
    intro t ω
    simp only [H, hmσ t ω, hiσ t ω]
  have hHb : ∀ t ω, |H t ω - ν * B (min t (σ ω)) ω + ν ^ 2 * (min t (σ ω) : ℝ) / 2| ≤
      |ν| * K + ν ^ 2 * K / 2 + |ν| * K + ν ^ 2 * K / 2 := by
    intro t ω
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hmK t ω) (abs_nonneg _)
    · rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg ν), abs_of_pos (by norm_num : (0:ℝ) < 2)]
      gcongr
      exact hiK t ω
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hbK t ω) (abs_nonneg _)
    · have hl : (min t (σ ω) : ℝ) ≤ K := (min_le_right _ _).trans (hσK ω)
      rw [abs_of_nonneg (by positivity)]
      gcongr
  have he := martingale_splice hB hBc hσ ν hHm hHc hHσ hHb
    (exp_of_lipschitz_bracket hM hQ hmK hmc hi hs ν)
  convert he using 1
  funext t ω
  simp only [H, NNReal.coe_min]
  congr 1
  ring

end IGBlueprint.Lib.N4_1
