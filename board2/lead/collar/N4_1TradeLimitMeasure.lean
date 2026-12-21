import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! A uniformly square-integrable error which converges to zero in
probability has vanishing expected absolute error. The estimate uses
an explicit bounded region and quadratic tail bound. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace IGBlueprint.Lib.N4_1

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

theorem integral_abs_tendsto_zero_of_sq_bound {f : ℕ → Ω → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hm : ∀ n, Measurable (f n)) (hi : ∀ n, Integrable (f n) P)
    (hsq : ∀ n, Integrable (fun ω => f n ω ^ 2) P)
    (hb : ∀ n, ∫ ω, f n ω ^ 2 ∂P ≤ K)
    (hconv : TendstoInMeasure P f atTop (fun _ => 0)) :
    Tendsto (fun n => ∫ ω, |f n ω| ∂P) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall (fun n => hx.trans_le (integral_nonneg (fun ω => abs_nonneg _))),?_⟩
  intro δ hδ
  let e := δ/3
  let M := 3*(K+1)/δ
  have he : 0 < e := by dsimp [e]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  let S (n : ℕ) := {ω | e ≤ |f n ω|}
  have hS (n : ℕ) : MeasurableSet (S n) := measurableSet_le measurable_const (continuous_abs.measurable.comp (hm n))
  have hμ : Tendsto (fun n => P.real (S n)) atTop (𝓝 0) := by
    have h := (tendstoInMeasure_iff_measureReal_norm.1 hconv) e he
    simpa only [Pi.sub_apply,sub_zero,Real.norm_eq_abs,S] using h
  have hμM := hμ.const_mul M
  rw [mul_zero] at hμM
  filter_upwards [hμM.eventually (gt_mem_nhds he)] with n hn
  have hp (ω : Ω) : |f n ω| ≤ e+(S n).indicator (fun _ => M) ω+f n ω^2/M := by
    by_cases h : ω ∈ S n
    · rw [indicator_of_mem h]
      by_cases h' : |f n ω| ≤ M
      · exact h'.trans (by linarith [div_nonneg (sq_nonneg (f n ω)) hM.le])
      · have hh : M ≤ |f n ω| := (lt_of_not_ge h').le
        have hle : |f n ω| ≤ f n ω^2/M := (le_div_iff₀ hM).2 (by
          rw [← sq_abs]; nlinarith [mul_le_mul_of_nonneg_left hh (abs_nonneg (f n ω))])
        linarith
    · rw [indicator_of_notMem h]
      have he' : |f n ω| < e := lt_of_not_ge h
      linarith [div_nonneg (sq_nonneg (f n ω)) hM.le]
  have hI₁ : Integrable (fun _ : Ω => e) P := integrable_const e
  have hI₂ : Integrable ((S n).indicator (fun _ : Ω => M)) P := (integrable_const M).indicator (hS n)
  have hI := hI₁.add hI₂
  have hle : (∫ ω, |f n ω| ∂P) ≤ e+M*P.real (S n)+(∫ ω, f n ω^2 ∂P)/M := by
    calc
      _ ≤ ∫ ω, e+(S n).indicator (fun _ => M: Ω → ℝ) ω+f n ω^2/M ∂P :=
        integral_mono (hi n).abs (hI.add ((hsq n).div_const M)) hp
      _ = (∫ ω, e+(S n).indicator (fun _ => M: Ω → ℝ) ω ∂P)+∫ ω, f n ω^2/M ∂P :=
        integral_add hI ((hsq n).div_const M)
      _ = ((∫ _ : Ω, e ∂P)+∫ ω, (S n).indicator (fun _ => M) ω ∂P)+(∫ ω, f n ω^2 ∂P)/M := by
        rw [integral_add hI₁ hI₂]
        simp only [integral_div]
      _ = _ := by
        rw [integral_indicator (hS n),setIntegral_const,integral_const]
        simp [smul_eq_mul,mul_comm]
  have hKM : K/M < e := by
    apply (div_lt_iff₀ hM).2
    have hME : e*M = K+1 := by dsimp [e,M]; field_simp
    linarith
  have h := div_le_div_of_nonneg_right (hb n) hM.le
  dsimp [e] at he hKM hn hle
  linarith

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.integral_abs_tendsto_zero_of_sq_bound
