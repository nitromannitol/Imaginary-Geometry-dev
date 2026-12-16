import IGBlueprint.Lib.ChartSplice
import InteractingSLE.Spec.Sec7.TwoForceMain2Riemann

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real ENNReal

/-! # Removing the localization from exponential martingales

If `exp(ν Xₙ - ν² Cₙ/2)` are martingales for every `ν` and `n`, with `Xₙ(0) = Cₙ(0) = 0`, `Cₙ(t)`
bounded uniformly in `n` and `ω`, and `Xₙ → X`, `Cₙ → C` a.s. at each time, then
`exp(ν X - ν² C/2)` is a martingale for every `ν` (`martingale_exp_limit`). -/

namespace IGBlueprint.Lib.ChartIto

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {𝓗 : Filtration ℝ≥0 mΩ}

/-- The exponential with parameter `ν`. -/
def ex (ν : ℝ) (X C : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (ν * X t ω - ν ^ 2 * C t ω / 2)

theorem ex_sq (ν : ℝ) (X C : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ex ν X C t ω ^ 2 = ex (2 * ν) X C t ω * Real.exp (ν ^ 2 * C t ω) := by
  simp only [ex, sq, ← Real.exp_add]
  congr 1
  ring

theorem integral_ex_eq_one {P : Measure Ω} [IsProbabilityMeasure P] {X C : ℝ≥0 → Ω → ℝ}
    {ν : ℝ} (hM : Martingale (ex ν X C) 𝓗 P) (hX0 : ∀ ω, X 0 ω = 0) (hC0 : ∀ ω, C 0 ω = 0)
    (t : ℝ≥0) : ∫ ω, ex ν X C t ω ∂P = 1 := by
  have h := hM.setIntegral_eq (bot_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ
  simp only [Measure.restrict_univ] at h
  rw [← h]
  simp [ex, hX0, hC0]

theorem memLp_ex {P : Measure Ω} [IsProbabilityMeasure P] {X C : ℝ≥0 → Ω → ℝ} {ν : ℝ}
    (hM : ∀ ν, Martingale (ex ν X C) 𝓗 P) {t : ℝ≥0} {c : ℝ} (hc : ∀ ω, |C t ω| ≤ c) :
    MemLp (ex ν X C t) 2 P := by
  have hm : ∀ ν, Measurable (ex ν X C t) := fun ν =>
    ((hM ν).stronglyAdapted t).measurable.mono (𝓗.le t) le_rfl
  refine (memLp_two_iff_integrable_sq (hm ν).aestronglyMeasurable).2 ?_
  simp only [ex_sq]
  have hb : ∀ ω, ‖Real.exp (ν ^ 2 * C t ω)‖ ≤ Real.exp (ν ^ 2 * c) := fun ω => by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hc ω))
      (sq_nonneg ν))
  have hmC : Measurable fun ω => Real.exp (ν ^ 2 * C t ω) := by
    have : (fun ω => Real.exp (ν ^ 2 * C t ω)) = fun ω =>
        ex ν X C t ω ^ 2 / ex (2 * ν) X C t ω := by
      funext ω
      rw [ex_sq, mul_div_cancel_left₀ _ (show ex (2 * ν) X C t ω ≠ 0 from (Real.exp_pos _).ne')]
    rw [this]
    exact ((hm ν).pow_const 2).div (hm (2 * ν))
  have h := ((hM (2 * ν)).integrable t).bdd_mul hmC.aestronglyMeasurable
    (Eventually.of_forall hb)
  convert h using 1
  funext ω
  ring

theorem integral_ex_sq_le {P : Measure Ω} [IsProbabilityMeasure P] {X C : ℝ≥0 → Ω → ℝ}
    {ν : ℝ} (hM : ∀ ν, Martingale (ex ν X C) 𝓗 P) (hX0 : ∀ ω, X 0 ω = 0)
    (hC0 : ∀ ω, C 0 ω = 0) {t : ℝ≥0} {c : ℝ} (hc : ∀ ω, |C t ω| ≤ c) :
    ∫ ω, ex ν X C t ω ^ 2 ∂P ≤ Real.exp (ν ^ 2 * c) := by
  simp only [ex_sq]
  have hi := (hM (2 * ν)).integrable t
  have hle : ∀ ω, ex (2 * ν) X C t ω * Real.exp (ν ^ 2 * C t ω) ≤
      ex (2 * ν) X C t ω * Real.exp (ν ^ 2 * c) := fun ω =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hc ω)) (sq_nonneg ν))) (Real.exp_pos _).le
  calc ∫ ω, ex (2 * ν) X C t ω * Real.exp (ν ^ 2 * C t ω) ∂P
      ≤ ∫ ω, ex (2 * ν) X C t ω * Real.exp (ν ^ 2 * c) ∂P := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun ω => ?_) (hi.mul_const _)
          (Eventually.of_forall hle)
        exact mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (ν ^ 2 * c) := by
        rw [integral_mul_const, integral_ex_eq_one (hM (2 * ν)) hX0 hC0 t, one_mul]

/-- **Removing the localization.** -/
theorem martingale_exp_limit {P : Measure Ω} [IsProbabilityMeasure P] {X C : ℝ≥0 → Ω → ℝ}
    {Xn Cn : ℕ → ℝ≥0 → Ω → ℝ} (hM : ∀ n ν, Martingale (ex ν (Xn n) (Cn n)) 𝓗 P)
    (hX0 : ∀ n ω, Xn n 0 ω = 0) (hC0 : ∀ n ω, Cn n 0 ω = 0)
    (hCb : ∀ t, ∃ c, ∀ n ω, |Cn n t ω| ≤ c)
    (hXl : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n => Xn n t ω) atTop (𝓝 (X t ω)))
    (hCl : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n => Cn n t ω) atTop (𝓝 (C t ω)))
    (hXm : ∀ t, Measurable[𝓗 t] (X t)) (hCm : ∀ t, Measurable[𝓗 t] (C t)) (ν : ℝ) :
    Martingale (ex ν X C) 𝓗 P := by
  have hlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n => ex ν (Xn n) (Cn n) t ω) atTop
      (𝓝 (ex ν X C t ω)) := fun t => by
    filter_upwards [hXl t, hCl t] with ω h1 h2
    exact (Real.continuous_exp.tendsto _).comp
      (((h1.const_mul ν).sub ((h2.const_mul (ν ^ 2)).div_const 2)))
  have hYm : ∀ t, Measurable[𝓗 t] (ex ν X C t) := fun t =>
    Real.continuous_exp.measurable.comp
      ((measurable_const.mul (hXm t)).sub ((measurable_const.mul (hCm t)).div_const 2))
  have hYi : ∀ t, Integrable (ex ν X C t) P := fun t => by
    have hmn : ∀ n, AEStronglyMeasurable (ex ν (Xn n) (Cn n) t) P := fun n =>
      (((hM n ν).stronglyAdapted t).measurable.mono (𝓗.le t) le_rfl).aestronglyMeasurable
    have hle := MeasureTheory.Lp.eLpNorm_lim_le_liminf_eLpNorm (p := 1) hmn _ (hlim t)
    have hone : ∀ n, eLpNorm (ex ν (Xn n) (Cn n) t) 1 P = 1 := fun n => by
      rw [eLpNorm_one_eq_lintegral_enorm]
      have he : ∀ ω, ‖ex ν (Xn n) (Cn n) t ω‖ₑ = ENNReal.ofReal (ex ν (Xn n) (Cn n) t ω) :=
        fun ω => Real.enorm_of_nonneg (Real.exp_pos _).le
      simp only [he]
      rw [← ofReal_integral_eq_lintegral_ofReal ((hM n ν).integrable t)
        (Eventually.of_forall fun ω => (Real.exp_pos _).le),
        integral_ex_eq_one (hM n ν) (hX0 n) (hC0 n) t, ENNReal.ofReal_one]
    simp only [hone, liminf_const] at hle
    refine memLp_one_iff_integrable.1 ⟨((hYm t).mono (𝓗.le t) le_rfl).aestronglyMeasurable, ?_⟩
    exact hle.trans_lt ENNReal.one_lt_top
  refine InteractingSLE.Sec7.martingale_of_tendsto_of_sq_bound (fun n => hM n ν) ?_ ?_ hlim
    (fun t => (hYm t).stronglyMeasurable) hYi
  · intro n t
    obtain ⟨c, hc⟩ := hCb t
    exact memLp_ex (fun ν => hM n ν) (hc n)
  · intro t
    obtain ⟨c, hc⟩ := hCb t
    exact ⟨Real.exp (ν ^ 2 * c), fun n => integral_ex_sq_le (fun ν => hM n ν) (hX0 n) (hC0 n)
      (hc n)⟩

end IGBlueprint.Lib.ChartIto
