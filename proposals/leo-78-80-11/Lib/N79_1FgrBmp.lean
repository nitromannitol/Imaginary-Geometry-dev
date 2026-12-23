import IGBlueprint.Lib.N79_1RulGroLog
import IGBlueprint.Lib.N21_1DiskKilled
import IGBlueprint.Lib.N25_2FieldBasics

/-!
# Node 79.1, `GrowStep`: bump means of continuous functions, and measurability from characters

`avg_close`: a function which is `ε`-close to `c` on a ball has a bump mean `ε`-close to `c`.
`avg_tendsto`: the bump means of a continuous function converge to its value.
`aemeas_of_cis`: a real function is almost surely measurable when all its characters are.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal

namespace IGBlueprint.Lib.N79_1Fgr

open IGBlueprint
open InteractingSLE.GFF (bumpFun bumpTest bumpMass bumpMass_pos coe_bumpTest bumpFun_nonneg bumpFun_eq_zero integral_bumpFun contDiff_bumpFun
  hasCompactSupport_bumpFun)

theorem int_bump (y : ℂ) {δ : ℝ} (hδ : 0 < δ) : Integrable (bumpFun y δ) :=
  (contDiff_bumpFun y δ).continuous.integrable_of_hasCompactSupport (hasCompactSupport_bumpFun hδ)

theorem avg_close {f : ℂ → ℝ} {y : ℂ} {δ c ε : ℝ} (hδ : 0 < δ) (hf : Integrable fun z => f z * bumpFun y δ z)
    (h : ∀ z ∈ closedBall y δ, |f z - c| ≤ ε) :
    |(∫ z, f z * bumpFun y δ z) - c * (δ ^ 2 * bumpMass)| ≤ ε * (δ ^ 2 * bumpMass) := by
  have hb := int_bump y hδ
  have e : ∫ z, (f z * bumpFun y δ z - c * bumpFun y δ z) = (∫ z, f z * bumpFun y δ z) - c * (δ ^ 2 * bumpMass) := by
    rw [← integral_bumpFun (x := y) hδ, ← integral_const_mul]
    exact integral_sub hf (hb.const_mul c)
  have e' : ∫ z, ε * bumpFun y δ z = ε * (δ ^ 2 * bumpMass) := by rw [← integral_bumpFun (x := y) hδ, ← integral_const_mul]
  rw [← e, ← e', ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hb.const_mul ε) (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (bumpFun_nonneg y δ z)]
  by_cases hz : z ∈ closedBall y δ
  · exact mul_le_mul_of_nonneg_right (h z hz) (bumpFun_nonneg y δ z)
  · rw [bumpFun_eq_zero hδ (not_le.1 fun h => hz (mem_closedBall.2 h)).le, mul_zero, mul_zero]

theorem avg_tendsto {f : ℂ → ℝ} {y : ℂ} (hf : ContinuousAt f y) {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0))
    (hi : ∀ n, Integrable fun z => f z * bumpFun y (d n) z) :
    Tendsto (fun n => (∫ z, f z * bumpFun y (d n) z) / (d n ^ 2 * bumpMass)) atTop (𝓝 (f y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨r, hr, h1⟩ := Metric.continuousAt_iff.1 hf (ε / 2) (by linarith)
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hd0) r hr
  refine ⟨N, fun n hn => ?_⟩
  have h2 : d n < r := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_pos (hd n)] at this
  have ha : 0 < d n ^ 2 * bumpMass := mul_pos (pow_pos (hd n) 2) bumpMass_pos
  have h3 := avg_close (c := f y) (ε := ε / 2) (hd n) (hi n) fun z hz => by
    have := h1 (lt_of_le_of_lt (mem_closedBall.1 hz) h2)
    rw [Real.dist_eq] at this
    exact this.le
  rw [Real.dist_eq, show (∫ z, f z * bumpFun y (d n) z) / (d n ^ 2 * bumpMass) - f y =
    ((∫ z, f z * bumpFun y (d n) z) - f y * (d n ^ 2 * bumpMass)) / (d n ^ 2 * bumpMass) by rw [sub_div, mul_div_assoc, div_self ha.ne', mul_one], abs_div, abs_of_pos ha]
  exact lt_of_le_of_lt ((div_le_iff₀ ha).2 h3) (by linarith)

theorem aemeas_of_cis {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}
    (h : ∀ t : ℝ, AEStronglyMeasurable (fun x => cis (t * Y x)) P) : AEMeasurable Y P := by
  have h1 : ∀ n : ℕ, AEMeasurable (fun x => ((n : ℝ) + 1) * Real.sin (((n : ℝ) + 1)⁻¹ * Y x)) P := fun n => by
    refine AEMeasurable.const_mul ?_ _
    refine (Complex.measurable_im.comp_aemeasurable (h ((n : ℝ) + 1)⁻¹).aemeasurable).congr (ae_of_all _ fun x => ?_)
    show (cis _).im = _
    unfold cis
    rw [Complex.exp_ofReal_mul_I_im]
  refine aemeasurable_of_tendsto_metrizable_ae atTop h1 (ae_of_all _ fun x => ?_)
  by_cases h0 : Y x = 0
  · simp [h0]
  have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * Y x) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => mul_ne_zero (by positivity) h0⟩
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (Y x)
    simpa only [one_div, zero_mul] using this
  have h3 : Tendsto (fun u : ℝ => Real.sin u / u) (𝓝[≠] 0) (𝓝 1) := by
    have := (Real.hasDerivAt_sin 0).tendsto_slope_zero
    simpa [div_eq_inv_mul] using this
  have h4 := (h3.comp h2).mul_const (Y x)
  rw [one_mul] at h4
  refine h4.congr fun n => ?_
  have h5 : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [Function.comp_apply]
  field_simp

end IGBlueprint.Lib.N79_1Fgr
