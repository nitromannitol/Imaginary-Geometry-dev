import IGBlueprint.Lib.N37_4FinGau
import IGBlueprint.Lib.N30_5FinMkLim

/-!
# Node 37.4: the mean of a Gaussian law on distributions

If the characters of a law on `Fld U` along a countable dense set of tests are those of a Gaussian variable with the Green form of `A` and
some mean, there is one distribution `M` which gives the means of all tests (`exists_mean`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N37_4Fin
open IGBlueprint IGBlueprint.Lib LQGMetric

/-- Constants whose characters converge to those of `0`. -/
theorem lim_of_char {c : ℕ → ℝ} (h : ∀ t : ℝ, Tendsto (fun k => cis (t * c k)) atTop (𝓝 1)) : Tendsto c atTop (𝓝 0) := by
  have h1 : Tendsto (fun k => ∫ t in (0 : ℝ)..1, (1 - Real.cos (t * c k))) atTop (𝓝 (∫ t in (0 : ℝ)..1, (0 : ℝ))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (2 : ℝ)) (.of_forall fun k => ?_)
      (.of_forall fun k => ae_of_all _ fun t _ => ?_) intervalIntegrable_const (ae_of_all _ fun t _ => ?_)
    · exact (show Continuous fun t : ℝ => 1 - Real.cos (t * c k) by fun_prop).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [Real.neg_one_le_cos (t * c k), Real.cos_le_one (t * c k)]
    · have h2 := (Complex.continuous_re.tendsto _).comp (h t)
      have h3 : ∀ k, (Complex.re ∘ fun k => cis (t * c k)) k = Real.cos (t * c k) := fun k => by
        show (cis (t * c k)).re = _
        rw [cis, Complex.exp_ofReal_mul_I_re]
      rw [tendsto_congr h3, Complex.one_re] at h2
      simpa using h2.const_sub 1
  rw [intervalIntegral.integral_zero] at h1
  have h2 : Tendsto (fun k => 15 * ∫ t in (0 : ℝ)..1, (1 - Real.cos (t * c k))) atTop (𝓝 0) := by simpa using h1.const_mul 15
  have h3 : Tendsto (fun k => min 1 ((c k) ^ 2)) atTop (𝓝 0) :=
    squeeze_zero (fun k => le_min zero_le_one (sq_nonneg _)) (fun k => by linarith [N30_5Fin.cosMean_lower (c k)]) h2
  rw [Metric.tendsto_atTop] at h3 ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := h3 (min 1 (ε ^ 2)) (by positivity)
  refine ⟨N, fun k hk => ?_⟩
  have h4 := hN k hk
  rw [Real.dist_eq, sub_zero] at h4 ⊢
  rw [abs_of_nonneg (le_min zero_le_one (sq_nonneg _))] at h4
  have h5 : (c k) ^ 2 < ε ^ 2 := by
    by_contra h6
    exact absurd h4 (not_lt.2 (min_le_min le_rfl (not_lt.1 h6)))
  exact abs_lt_of_sq_lt_sq h5 hε.le

/-- Constants whose characters converge to some limits converge. -/
theorem lim_of_char' {c : ℕ → ℝ} {m : ℝ → ℂ} (h : ∀ t : ℝ, Tendsto (fun k => cis (t * c k)) atTop (𝓝 (m t))) :
    ∃ b, ∀ t, m t = cis (t * b) := by
  have h1 := N30_5Fin.exists_subseq_lim (Ω := Unit) (μ := Measure.dirac ()) (G := ⊤) le_top (c := fun k _ => c k)
    (fun k => measurable_const) (m := fun t _ => m t) (fun t => integrable_const _) fun t => by
      have := (tendsto_iff_norm_sub_tendsto_zero.1 (h t))
      simpa using this
  obtain ⟨φ, -, b, -, -, hb⟩ := h1
  exact ⟨b (), fun t => by simpa using hb t⟩

variable {U A : Window} {μ : Measure (Fld U)} [IsProbabilityMeasure μ]

/-- A variable with the characters of a Gaussian variable has the mean of this variable. -/
theorem mean_of_char {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {c v : ℝ}
    (hv : 0 ≤ v) (h : ∀ t : ℝ, ∫ x, cis (t * X x) ∂P = charGaussian (t * c) (t ^ 2 * v)) : Integrable X P ∧ ∫ x, X x ∂P = c := by
  have hX' : AEMeasurable (fun x => X x - c) P := hX.sub_const _
  have h1 : P.map (fun x => X x - c) = gaussianReal 0 v.toNNReal := by
    refine N42_1Fin.law_of_char hX' hv fun t => ?_
    have h3 : ∀ x, cis (t * (X x - c)) = cis (t * X x) * cis (-(t * c)) := fun x => by rw [← N42_1Fin.cis_add]; ring_nf
    simp_rw [h3]
    rw [integral_mul_const, h, ← N24_3Fin.charG_add, add_neg_cancel]
    ring_nf
  have h2 : Integrable (fun x => X x - c) P := by
    have h3 : Integrable id (P.map fun x => X x - c) := by rw [h1]; exact (memLp_id_gaussianReal 1).integrable le_rfl
    exact h3.comp_aemeasurable hX'
  have h3 : Integrable X P := (h2.add (integrable_const c)).congr (ae_of_all _ fun x => sub_add_cancel (X x) c)
  refine ⟨h3, ?_⟩
  have h4 : ∫ y, y ∂P.map (fun x => X x - c) = ∫ x, (X x - c) ∂P := integral_map hX' (f := fun y : ℝ => y) measurable_id.aestronglyMeasurable
  rw [h1, integral_id_gaussianReal, integral_sub h3 (integrable_const _), integral_const, probReal_univ, one_smul] at h4
  linarith

theorem tendsto_chars {ψ : ℕ → Test U} {φ : Test U} (h : Tendsto ψ atTop (𝓝 φ)) (t : ℝ) :
    Tendsto (fun i => ∫ T, cis (t * T (ψ i)) ∂μ) atTop (𝓝 (∫ T, cis (t * T φ) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_) (integrable_const _)
    (fun k => ae_of_all _ fun T => (N30_5Fin.norm_cisR _).le) (ae_of_all _ fun T => ?_)
  · exact (N30_5Fin.continuous_cisR.measurable.comp ((measurable_distOn_apply _).const_mul t)).aestronglyMeasurable
  · exact (N30_5Fin.continuous_cisR.tendsto _).comp (((T.continuous.tendsto φ).comp h).const_mul t)

/-- The characters of the single tests. -/
theorem all_chars (hU : ZBAdmissible U) (hAU : A ≤ U) (h : ∀ j, ∃ c : ℝ, ∀ t : ℝ, ∫ T, cis (t * T (distGen U j)) ∂μ =
    charGaussian (t * c) (t ^ 2 * greenCov (points A) (distGen U j) (distGen U j))) (φ : Test U) :
    ∃ c : ℝ, ∀ t : ℝ, ∫ T, cis (t * T φ) ∂μ = charGaussian (t * c) (t ^ 2 * greenCov (points A) φ φ) := by
  obtain ⟨j, hj⟩ := N27_1Fin.exists_seq_test φ
  choose c hc using h
  have h5 := N27_1Fin.tendsto_cov (A := A) hU hAU hj
  set V := greenCov (points A) φ φ with hV
  have h6 : ∀ t : ℝ, Tendsto (fun i => cis (t * c (j i))) atTop (𝓝 ((∫ T, cis (t * T φ) ∂μ) * (Real.exp (t ^ 2 * V / 2) : ℂ))) := fun t => by
    have h7 : Tendsto (fun i => ((Real.exp (t ^ 2 * greenCov (points A) (distGen U (j i)) (distGen U (j i)) / 2) : ℝ) : ℂ)) atTop
        (𝓝 (Real.exp (t ^ 2 * V / 2) : ℂ)) :=
      ((Complex.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp ((h5.const_mul (t ^ 2)).div_const 2)
    refine ((tendsto_chars hj t).mul h7).congr fun i => ?_
    rw [hc, N30_5Fin.charG_cis, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  obtain ⟨b, hb⟩ := lim_of_char' h6
  refine ⟨b, fun t => ?_⟩
  rw [N30_5Fin.charG_cis, ← hb t, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
  simp

/-- **The mean of a Gaussian law on distributions.** -/
theorem exists_mean_dist (hU : ZBAdmissible U) (hAU : A ≤ U) (h : ∀ j, ∃ c : ℝ, ∀ t : ℝ, ∫ T, cis (t * T (distGen U j)) ∂μ =
    charGaussian (t * c) (t ^ 2 * greenCov (points A) (distGen U j) (distGen U j))) : ∃ M : Fld U, Gau A μ id M := by
  choose c hc using all_chars hU hAU h
  have hm : ∀ φ : Test U, Integrable (fun T : Fld U => T φ) μ ∧ ∫ T : Fld U, T φ ∂μ = c φ := fun φ =>
    mean_of_char (measurable_distOn_apply φ).aemeasurable (N26_1Fin.greenCov_nonneg hU hAU φ) (hc φ)
  have hadd : ∀ φ ψ, c (φ + ψ) = c φ + c ψ := fun φ ψ => by
    rw [← (hm _).2, ← (hm φ).2, ← (hm ψ).2, ← integral_add (hm φ).1 (hm ψ).1]
    exact integral_congr_ae (ae_of_all _ fun T => map_add T φ ψ)
  have hsmul : ∀ (a : ℝ) φ, c (a • φ) = a • c φ := fun a φ => by
    rw [← (hm _).2, ← (hm φ).2, ← integral_smul]
    exact integral_congr_ae (ae_of_all _ fun T => map_smul T a φ)
  refine ⟨TestFunction.mkCLM ℝ c hadd hsmul fun K hK => ?_, fun φ => ?_⟩
  · let Λ : ContDiffMapSupportedIn ℂ ℝ ⊤ K →+ ℝ :=
      { toFun := fun f => c (TestFunction.ofSupportedIn hK f)
        map_zero' := by
          have := hsmul 0 0
          rw [zero_smul, zero_smul] at this
          exact this
        map_add' := fun f g => hadd (TestFunction.ofSupportedIn hK f) (TestFunction.ofSupportedIn hK g) }
    change Continuous Λ
    refine continuous_of_continuousAt_zero Λ ?_
    rw [ContinuousAt, map_zero]
    refine tendsto_of_seq_tendsto fun f hf => lim_of_char fun t => ?_
    have h1 : Tendsto (fun k => (TestFunction.ofSupportedIn hK (f k) : Test U)) atTop (𝓝 0) := by
      have h2 := ((TestFunction.ofSupportedInCLM ℝ hK).continuous.tendsto 0).comp hf
      rw [map_zero] at h2
      exact h2
    have h5 := N27_1Fin.tendsto_cov (A := A) hU hAU h1
    have h7 : Tendsto (fun i => ((Real.exp (t ^ 2 * greenCov (points A) (TestFunction.ofSupportedIn hK (f i) : Test U)
        (TestFunction.ofSupportedIn hK (f i) : Test U) / 2) : ℝ) : ℂ)) atTop
        (𝓝 (Real.exp (t ^ 2 * greenCov (points A) (0 : Test U) (0 : Test U) / 2) : ℂ)) :=
      ((Complex.continuous_ofReal.comp Real.continuous_exp).tendsto _).comp ((h5.const_mul (t ^ 2)).div_const 2)
    have h8 := ((tendsto_chars (μ := μ) h1 t).mul h7).congr fun i => by
      rw [hc, N30_5Fin.charG_cis, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    have h9 : c (0 : Test U) = 0 := by have := hsmul 0 0; rwa [zero_smul, zero_smul] at this
    rw [hc, N30_5Fin.charG_cis, mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, h9] at h8
    have h10 : cis (t * 0) * ((Real.exp (-(t ^ 2 * greenCov (points A) (0 : Test U) (0 : Test U) / 2) +
        t ^ 2 * greenCov (points A) (0 : Test U) (0 : Test U) / 2) : ℝ) : ℂ) = 1 := by simp [cis]
    rw [h10] at h8
    exact h8.congr fun i => by
      show _ = cis (t * c (TestFunction.ofSupportedIn hK (f i)))
      simp
  · have := hc φ 1
    simp only [one_mul, one_pow] at this
    exact this

end IGBlueprint.Lib.N37_4Fin
