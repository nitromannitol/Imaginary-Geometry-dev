import IGBlueprint.Lib.N25_6FinPlc
import IGBlueprint.Lib.N21_1SealedTest
import IGBlueprint.Lib.N28_3BankAlmostSure
import IGBlueprint.Lib.N4_1KernelMean

/-!
# Node 25.6: the proper field given the record of a stop of the exit law

For almost every record `y` the proper field is under the conditional law a Gaussian field with the
grounded mean of `y` and the Green form of the complement of the trace, for all tests at once
(`ae_gauss`). Hence tests whose Green variances decrease geometrically read the mean almost surely
(`tendsto_read`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint LQGMetric IGBlueprint.Lib.N22_1Fin
open IGBlueprint.Lib.N21_2Fin (GivenL givenL_of_given)
open IGBlueprint.Lib.N30_2AmbientCov (ambientRiesz)
open IGBlueprint.Lib.N26_1Fin (ambientRiesz_add ambientRiesz_smul)

/-! ### Continuity in the test -/

section Cont

variable {U A : Window}

theorem charGaussian_zero_re (v : ℝ) : (charGaussian 0 v).re = Real.exp (-v / 2) := by
  have h : charGaussian 0 v = ((Real.exp (-v / 2) : ℝ) : ℂ) := by
    rw [charGaussian, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [h, Complex.ofReal_re]

theorem measurable_cis_apply (φ : Test U) : Measurable fun h : Fld U => cis (h φ) :=
  continuous_cis'.measurable.comp (measurable_distOn_apply φ)

theorem tendsto_cis_int {Ω : Type} [MeasurableSpace Ω] {Γ : Measure Ω} [IsProbabilityMeasure Γ]
    {h : Ω → Fld U} (hh : Measurable h) {φ : Test U} {ψ : ℕ → Test U} (hψ : Tendsto ψ atTop (𝓝 φ)) :
    Tendsto (fun k => ∫ x, cis (h x (ψ k)) ∂Γ) atTop (𝓝 (∫ x, cis (h x φ) ∂Γ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
    (fun k => ((measurable_cis_apply _).comp hh).aestronglyMeasurable) (integrable_const _)
    (fun k => ae_of_all _ fun x => (norm_cis1 _).le) (ae_of_all _ fun x => ?_)
  exact (continuous_cis'.tendsto _).comp (((h x).continuous.tendsto φ).comp hψ)

theorem tendsto_green_zero (hU : ZBAdmissible U) {ψ : ℕ → Test U} (hψ : Tendsto ψ atTop (𝓝 0)) :
    Tendsto (fun k => greenCov (points U) (ψ k) (ψ k)) atTop (𝓝 0) := by
  have hG := N25_2.gff_gffLaw hU (m := fun _ => 0) (locallyIntegrableOn_const 0)
  have hP := hG.1
  have h1 := tendsto_cis_int (Γ := gffLaw U fun _ => 0) measurable_id hψ
  have h2 : ∀ φ : Test U, ∫ x : Fld U, cis (id x φ) ∂gffLaw U (fun _ => 0) =
      charGaussian 0 (greenCov (points U) φ φ) := fun φ => by
    have := N26_1Fin.gff_char hU hG φ
    simpa using this
  simp only [h2] at h1
  have h3 := (Complex.continuous_re.tendsto _).comp h1
  simp only [Function.comp_def, charGaussian_zero_re] at h3
  have h4 := ((Real.continuousAt_log (Real.exp_ne_zero _)).tendsto).comp h3
  simp only [Function.comp_def, Real.log_exp] at h4
  have h5 := h4.const_mul (-2)
  have h6 : greenCov (points U) (0 : Test U) (0 : Test U) = 0 := by
    rw [N26_1Fin.greenCov_eq hU le_rfl, show ambientRiesz U (0 : Test U) = 0 by
      have := ambientRiesz_smul hU le_rfl 0 (0 : Test U)
      rwa [zero_smul, zero_smul] at this, inner_zero_left]
  rw [h6] at h5
  convert h5 using 1
  · funext k; ring
  · simp

theorem tendsto_green (hU : ZBAdmissible U) (hAU : A ≤ U) {φ : Test U} {ψ : ℕ → Test U}
    (hψ : Tendsto ψ atTop (𝓝 φ)) :
    Tendsto (fun k => greenCov (points A) (ψ k) (ψ k)) atTop (𝓝 (greenCov (points A) φ φ)) := by
  have h0 : Tendsto (fun k => ψ k - φ) atTop (𝓝 0) := by simpa using hψ.sub_const φ
  have h1 := tendsto_green_zero hU h0
  have hi : ∀ χ : Test U, greenCov (points A) χ χ = ‖ambientRiesz A χ‖ ^ 2 := fun χ => by
    rw [N26_1Fin.greenCov_eq hU hAU, real_inner_self_eq_norm_sq]
  have hs : ∀ χ : Test U, ambientRiesz A (χ - φ) = ambientRiesz A χ - ambientRiesz A φ := fun χ => by
    have h2 := ambientRiesz_add hU hAU (χ - φ) φ
    rw [sub_add_cancel] at h2
    rw [h2, add_sub_cancel_right]
  have h2 : Tendsto (fun k => ambientRiesz A (ψ k)) atTop (𝓝 (ambientRiesz A φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : Tendsto (fun k => √(greenCov (points U) (ψ k - φ : Test U) (ψ k - φ : Test U)))
        atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto _).comp h1
      rwa [Real.sqrt_zero] at this
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h3
    rw [← hs]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← hi]
    exact N26_1Fin.greenCov_le hU hAU _
  simp only [hi]
  exact (h2.norm).pow 2

/-- **Gaussian characters on the generating tests hold on every test.** -/
theorem char_all (hU : ZBAdmissible U) (hAU : A ≤ U) {Ω : Type} [MeasurableSpace Ω] {Γ : Measure Ω}
    [IsProbabilityMeasure Γ] {h : Ω → Fld U} (hh : Measurable h) {M : Fld U}
    (hc : ∀ c : CoordJ, ∫ x, cis (h x (comb U c)) ∂Γ =
      charGaussian (M (comb U c)) (greenCov (points A) (comb U c) (comb U c))) (φ : Test U) :
    ∫ x, cis (h x φ) ∂Γ = charGaussian (M φ) (greenCov (points A) φ φ) := by
  obtain ⟨c, hc'⟩ := N21_1Sealed.exists_comb_tendsto U φ
  have h1 := tendsto_cis_int (Γ := Γ) hh hc'
  simp only [hc] at h1
  refine tendsto_nhds_unique h1 ?_
  exact (N4_1Kernel.continuous_charGaussian.tendsto _).comp
    (((M.continuous.tendsto φ).comp hc').prodMk_nhds (tendsto_green hU hAU hc'))

/-- **Tests with geometrically small variances read the mean.** -/
theorem tendsto_read (hU : ZBAdmissible U) (hAU : A ≤ U) {Ω : Type} [MeasurableSpace Ω]
    {Γ : Measure Ω} [IsProbabilityMeasure Γ] {h : Ω → Fld U} (hh : Measurable h) {M : Fld U}
    (hc : ∀ φ : Test U, ∫ x, cis (h x φ) ∂Γ = charGaussian (M φ) (greenCov (points A) φ φ))
    (φ : ℕ → Test U) {C : ℝ}
    (hV : ∀ᶠ n in atTop, greenCov (points A) (φ n) (φ n) ≤ C * (1 / 2 : ℝ) ^ n) :
    ∀ᵐ x ∂Γ, Tendsto (fun n => h x (φ n) - M (φ n)) atTop (𝓝 0) := by
  have hv0 : ∀ χ : Test U, 0 ≤ greenCov (points A) χ χ := N26_1Fin.greenCov_nonneg hU hAU
  have hm : ∀ χ : Test U, Measurable fun x => h x χ := fun χ => (measurable_distOn_apply χ).comp hh
  have hlaw : ∀ χ : Test U, Γ.map (fun x => h x χ) =
      gaussianReal (M χ) (greenCov (points A) χ χ).toNNReal := fun χ => by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_gaussianReal, charFun_apply_real,
      integral_map (hm χ).aemeasurable (by fun_prop)]
    have h1 := hc (t • χ)
    have h2 : greenCov (points A) (t • χ : Test U) (t • χ : Test U) =
        t ^ 2 * greenCov (points A) χ χ := by
      rw [N26_1Fin.greenCov_eq hU hAU, N26_1Fin.greenCov_eq hU hAU, ambientRiesz_smul hU hAU,
        real_inner_smul_left, real_inner_smul_right]
      ring
    rw [h2] at h1
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) (h1.trans ?_)
    · show Complex.exp (t * h x χ * Complex.I) = Complex.exp _
      rw [map_smul, smul_eq_mul]
      push_cast; ring_nf
    · unfold charGaussian
      rw [map_smul, smul_eq_mul, Real.coe_toNNReal _ (hv0 χ)]
      congr 1
      push_cast; ring
  have hL : ∀ n, Integrable (fun x => (h x (φ n) - M (φ n)) ^ 2) Γ ∧
      ∫ x, (h x (φ n) - M (φ n)) ^ 2 ∂Γ = greenCov (points A) (φ n) (φ n) := fun n => by
    set v := (greenCov (points A) (φ n) (φ n)).toNNReal
    have h1 : MemLp (fun y : ℝ => y - M (φ n)) 2 (gaussianReal (M (φ n)) v) :=
      (memLp_id_gaussianReal' 2 (by simp)).sub (memLp_const _)
    have h2 : ∫ y, (y - M (φ n)) ^ 2 ∂gaussianReal (M (φ n)) v = v := by
      have h3 := variance_id_gaussianReal (μ := M (φ n)) (v := v)
      rw [variance_eq_integral measurable_id.aemeasurable] at h3
      simpa using h3
    rw [← hlaw] at h1 h2
    constructor
    · exact h1.integrable_sq.comp_measurable (hm _)
    · rw [integral_map (hm _).aemeasurable (by fun_prop)] at h2
      rw [h2]; exact Real.coe_toNNReal _ (hv0 _)
  refine N28_3.ae_zero_of_summable_second_moments (fun n x => h x (φ n) - M (φ n))
    (fun n => (hm _).sub_const _) (fun n => (hL n).1) ?_
  have hg' : Summable fun n => C * (1 / 2 : ℝ) ^ n :=
    (summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _
  refine hg'.of_norm_bounded_eventually_nat ?_
  filter_upwards [hV] with n hn
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _), (hL n).2]
  exact hn

end Cont

end IGBlueprint.Lib.N25_6Fin
