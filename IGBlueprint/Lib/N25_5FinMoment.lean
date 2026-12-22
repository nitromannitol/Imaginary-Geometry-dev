import IGBlueprint.S25Bank
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Second moments of the residual of a Green conditional kernel at a test chosen from a countable
list by the conditioning sigma field (Lib for node 25.5). Only the conditional characters are used,
so no measurability of the field and no admissibility of the background is needed. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N25_5Fin

theorem charGaussian_zero (v : ℝ) : charGaussian 0 v = ((Real.exp (-(v / 2)) : ℝ) : ℂ) := by
  unfold charGaussian
  rw [Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- `2 (1 - cos (t y)) / t² → y²`. -/
theorem tendsto_cos_quot (y : ℝ) :
    Tendsto (fun n : ℕ => 2 * (((n:ℝ) + 1) ^ 2) * (1 - Real.cos (((n:ℝ) + 1)⁻¹ * y))) atTop
      (𝓝 (y ^ 2)) := by
  have h1 : Tendsto (fun n : ℕ => ((n:ℝ) + 1)⁻¹ * y / 2) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (y / 2)
    rw [zero_mul] at this
    refine this.congr fun n => ?_
    rw [one_div]
    ring
  have h2 := (((Real.continuous_sinc.tendsto 0).comp h1).pow 2).const_mul (y ^ 2)
  rw [Real.sinc_zero, one_pow, mul_one] at h2
  refine h2.congr fun n => ?_
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  simp only [Function.comp_apply]
  by_cases hy : y = 0
  · simp [hy]
  · have hx : ((n:ℝ) + 1)⁻¹ * y / 2 ≠ 0 := by positivity
    have hc : Real.cos (((n:ℝ) + 1)⁻¹ * y) = 1 - 2 * Real.sin (((n:ℝ) + 1)⁻¹ * y / 2) ^ 2 := by
      have e : ((n:ℝ) + 1)⁻¹ * y = 2 * (((n:ℝ) + 1)⁻¹ * y / 2) := by ring
      conv_lhs => rw [e]
      rw [Real.cos_two_mul, Real.cos_sq']
      ring
    rw [Real.sinc_of_ne_zero hx, hc]
    field_simp
    ring

/-- `(n+1) sin (y/(n+1)) → y`. -/
theorem tendsto_sin_quot (y : ℝ) :
    Tendsto (fun n : ℕ => ((n:ℝ) + 1) * Real.sin (((n:ℝ) + 1)⁻¹ * y)) atTop (𝓝 y) := by
  have h1 : Tendsto (fun n : ℕ => ((n:ℝ) + 1)⁻¹ * y) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const y
    rw [zero_mul] at this
    refine this.congr fun n => ?_
    rw [one_div]
  have h2 := ((Real.continuous_sinc.tendsto 0).comp h1).const_mul y
  rw [Real.sinc_zero, mul_one] at h2
  refine h2.congr fun n => ?_
  have hn : (0:ℝ) < (n:ℝ) + 1 := by positivity
  simp only [Function.comp_apply]
  by_cases hy : y = 0
  · simp [hy]
  · rw [Real.sinc_of_ne_zero (by positivity)]
    field_simp

variable {Ω : Type} {G mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {U : Window} {A : Ω → Window} {Y : Ω → Fld U}

/-- The characters of a field with a Green conditional kernel are integrable. -/
theorem integrable_cis (hc : @GreenGiven U Ω mΩ P G Y (fun _ => 0) (points ∘ A)) (φ : Test U) :
    Integrable (fun ω => cis (Y ω φ)) P := by
  by_contra hi
  have h := hc.2.2 φ
  rw [condExp_of_not_integrable hi] at h
  obtain ⟨ω, hω⟩ := h.exists
  have h0 : charGaussian 0 (greenCov (points (A ω)) φ φ) = 0 := hω.symm
  exact Complex.exp_ne_zero _ h0

theorem cis_smul (y t : ℝ) : (cis (t * y)).re = Real.cos (t * y) ∧ (cis (t * y)).im = Real.sin (t * y) := by
  unfold cis
  exact ⟨Complex.exp_ofReal_mul_I_re _, Complex.exp_ofReal_mul_I_im _⟩

/-- Each reading of such a field is almost everywhere measurable. -/
theorem aemeasurable_apply (hc : @GreenGiven U Ω mΩ P G Y (fun _ => 0) (points ∘ A)) (φ : Test U) :
    AEMeasurable (fun ω => Y ω φ) P := by
  refine aemeasurable_of_tendsto_metrizable_ae' (f := fun (n : ℕ) ω => ((n:ℝ) + 1) *
    Real.sin (((n:ℝ) + 1)⁻¹ * Y ω φ)) (fun n => ?_)
    (Eventually.of_forall fun ω => tendsto_sin_quot (Y ω φ))
  have h := (integrable_cis hc (((n:ℝ) + 1)⁻¹ • φ)).aestronglyMeasurable.aemeasurable
  refine ((Complex.measurable_im.comp_aemeasurable h).const_mul ((n:ℝ) + 1)).congr
    (Eventually.of_forall fun ω => ?_)
  simp only [Function.comp_apply]
  rw [map_smul, smul_eq_mul, (cis_smul _ _).2]

/-- **Second moment on an event of the conditioning.** -/
theorem lintegral_sq_le (hG : G ≤ mΩ) (hc : @GreenGiven U Ω mΩ P G Y (fun _ => 0) (points ∘ A))
    (φ : Test U) {S : Set Ω} (hS : MeasurableSet[G] S) {C : ℝ} (hC : 0 ≤ C)
    (hV : ∀ᵐ ω ∂P, ω ∈ S → ∀ t : ℝ,
      greenCov (points (A ω)) (t • φ : Test U) (t • φ : Test U) ≤ t ^ 2 * C) :
    ∫⁻ ω in S, ENNReal.ofReal ((Y ω φ) ^ 2) ∂P ≤ ENNReal.ofReal C * P S := by
  have hSm : MeasurableSet S := hG _ hS
  have hcos : ∀ t : ℝ, Integrable (fun ω => Real.cos (t * Y ω φ)) P := fun t => by
    refine (integrable_cis hc (t • φ)).re.congr (Eventually.of_forall fun ω => ?_)
    show (cis (Y ω (t • φ))).re = _
    rw [map_smul, smul_eq_mul, (cis_smul _ _).1]
  have hstep : ∀ t : ℝ, ∫⁻ ω in S, ENNReal.ofReal (1 - Real.cos (t * Y ω φ)) ∂P ≤
      ENNReal.ofReal (t ^ 2 * C / 2) * P S := fun t => by
    have hv := hc.2.2 (t • φ)
    have hvi : Integrable (fun ω => Real.exp (-(greenCov (points (A ω)) (t • φ : Test U)
        (t • φ : Test U) / 2))) P := by
      refine (integrable_condExp (m := G) (μ := P) (f := fun ω => cis (Y ω (t • φ)))).re.congr ?_
      filter_upwards [hv] with ω hω
      rw [hω]
      show (charGaussian 0 (greenCov (points (A ω)) (t • φ : Test U) (t • φ : Test U))).re = _
      rw [charGaussian_zero, Complex.ofReal_re]
    have h1 : ∫ ω in S, Real.cos (t * Y ω φ) ∂P =
        ∫ ω in S, Real.exp (-(greenCov (points (A ω)) (t • φ : Test U) (t • φ : Test U) / 2)) ∂P := by
      have e := setIntegral_condExp hG (integrable_cis hc (t • φ)) hS
      have e2 : ∫ ω in S, (condExp G P fun ω => cis (Y ω (t • φ))) ω ∂P =
          ∫ ω in S, ((Real.exp (-(greenCov (points (A ω)) (t • φ : Test U) (t • φ : Test U) / 2)) : ℝ) : ℂ) ∂P := by
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hv] with ω hω
        rw [hω]
        exact charGaussian_zero _
      rw [e2, integral_complex_ofReal] at e
      have e3 := congrArg Complex.re e
      rw [Complex.ofReal_re] at e3
      rw [e3]
      have e4 := integral_re (𝕜 := ℂ) (μ := P.restrict S) (integrable_cis hc (t • φ)).restrict
      refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_)) e4
      show _ = (cis (Y ω (t • φ))).re
      rw [map_smul, smul_eq_mul, (cis_smul _ _).1]
    have h2 : ∫ ω in S, (1 - Real.cos (t * Y ω φ)) ∂P ≤ t ^ 2 * C / 2 * P.real S := by
      rw [integral_sub (integrable_const 1).restrict (hcos t).restrict, h1,
        ← integral_sub (integrable_const 1).restrict hvi.restrict]
      refine (setIntegral_mono_on_ae ((integrable_const 1).sub hvi).integrableOn
        (integrable_const (t ^ 2 * C / 2)).integrableOn hSm ?_).trans_eq ?_
      · filter_upwards [hV] with ω hω hωS
        have := hω hωS t
        have h3 := Real.add_one_le_exp (-(greenCov (points (A ω)) (t • φ : Test U) (t • φ : Test U) / 2))
        show 1 - Real.exp _ ≤ _
        linarith
      · rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hint : Integrable (fun ω => 1 - Real.cos (t * Y ω φ)) (P.restrict S) :=
      ((integrable_const 1).sub (hcos t)).restrict
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun ω => by
        show 0 ≤ 1 - Real.cos _
        linarith [Real.cos_le_one (t * Y ω φ)])]
    refine (ENNReal.ofReal_le_ofReal h2).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ofReal_measureReal]
  have hlim : ∀ ω, Tendsto (fun n : ℕ => ENNReal.ofReal (2 * (((n:ℝ) + 1) ^ 2) *
      (1 - Real.cos (((n:ℝ) + 1)⁻¹ * Y ω φ)))) atTop (𝓝 (ENNReal.ofReal ((Y ω φ) ^ 2))) :=
    fun ω => ENNReal.tendsto_ofReal (tendsto_cos_quot _)
  have hn : ∀ n : ℕ, ∫⁻ ω in S, ENNReal.ofReal (2 * (((n:ℝ) + 1) ^ 2) *
      (1 - Real.cos (((n:ℝ) + 1)⁻¹ * Y ω φ))) ∂P ≤ ENNReal.ofReal C * P S := fun n => by
    have hp : (0:ℝ) < (n:ℝ) + 1 := by positivity
    simp_rw [ENNReal.ofReal_mul (show (0:ℝ) ≤ 2 * (((n:ℝ) + 1) ^ 2) by positivity)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (hstep ((n:ℝ) + 1)⁻¹) _).trans_eq ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  calc ∫⁻ ω in S, ENNReal.ofReal ((Y ω φ) ^ 2) ∂P
      = ∫⁻ ω in S, liminf (fun n : ℕ => ENNReal.ofReal (2 * (((n:ℝ) + 1) ^ 2) *
          (1 - Real.cos (((n:ℝ) + 1)⁻¹ * Y ω φ)))) atTop ∂P :=
        lintegral_congr fun ω => (hlim ω).liminf_eq.symm
    _ ≤ liminf (fun n : ℕ => ∫⁻ ω in S, ENNReal.ofReal (2 * (((n:ℝ) + 1) ^ 2) *
          (1 - Real.cos (((n:ℝ) + 1)⁻¹ * Y ω φ))) ∂P) atTop := by
        refine lintegral_liminf_le' fun n => ?_
        exact ((aemeasurable_const.sub (hcos _).aestronglyMeasurable.aemeasurable).const_mul _
          |>.ennreal_ofReal).restrict
    _ ≤ ENNReal.ofReal C * P S :=
        liminf_le_of_frequently_le' (Frequently.of_forall hn)

/-- **An index chosen by the conditioning.** -/
theorem lintegral_index_le (hG : G ≤ mΩ) {F : ℕ → Ω → ℝ≥0∞} {J : Ω → ℕ}
    (hJ : ∀ i, Known P G (J ⁻¹' {i})) {C : ℝ≥0∞}
    (h : ∀ i (S : Set Ω), MeasurableSet[G] S → (∀ᵐ ω ∂P, ω ∈ S → J ω = i) →
      ∫⁻ ω in S, F i ω ∂P ≤ C * P S) :
    ∫⁻ ω, F (J ω) ω ∂P ≤ C := by
  choose E hE hEJ using hJ
  have hEJ' : ∀ᵐ ω ∂P, ∀ i, J ω = i ↔ ω ∈ E i := ae_all_iff.2 hEJ
  have hcov : ∀ᵐ ω ∂P, ω ∈ ⋃ i, E i := by
    filter_upwards [hEJ'] with ω hω
    exact mem_iUnion.2 ⟨J ω, (hω _).1 rfl⟩
  calc ∫⁻ ω, F (J ω) ω ∂P = ∫⁻ ω in ⋃ i, E i, F (J ω) ω ∂P := by
        rw [Measure.restrict_eq_self_of_ae_mem hcov]
    _ ≤ ∑' i, ∫⁻ ω in E i, F (J ω) ω ∂P := lintegral_iUnion_le _ _
    _ ≤ ∑' i, C * P (E i) := by
        refine ENNReal.tsum_le_tsum fun i => ?_
        refine le_trans (le_of_eq ?_) (h i (E i) (hE i) (hEJ'.mono fun ω hω h' => (hω i).2 h'))
        refine setLIntegral_congr_fun_ae (hG _ (hE i)) ?_
        filter_upwards [hEJ'] with ω hω hi
        rw [(hω i).2 hi]
    _ = C * P (⋃ i, E i) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion₀ (fun i j hij => ?_)
          fun i => (hG _ (hE i)).nullMeasurableSet]
        refine measure_mono_null (t := {ω | ¬ ∀ i, J ω = i ↔ ω ∈ E i}) (fun ω hω h' => hij ?_) hEJ'
        exact ((h' i).2 hω.1).symm.trans ((h' j).2 hω.2)
    _ ≤ C := mul_le_of_le_one_right' prob_le_one

end IGBlueprint.Lib.N25_5Fin
