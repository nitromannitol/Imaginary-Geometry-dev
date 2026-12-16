import IGBlueprint.Lib.N2_2Ref2

/-!
# Node 2.2, item 6: the reference kernel on every test

Continuity in the test: the limits satisfy the isometry bound `‖I_τ(φ)‖₂² ≤ G_ℍ(φ, φ)`
(`eLpNorm_ilimF_le`); the remaining forms satisfy the Cauchy–Schwarz inequality (`vcov_sq_le`), so
`G_τ(ψ, ψ) → G_τ(χ, χ)` when `G_ℍ(ψ − χ) → 0` (`abs_vcov_sub_le`); and `G_ℍ(ψ_k − χ) → 0` when
`ψ_k → χ` as tests, read off the characteristic function of the coupled field
(`tendsto_greenCov_sub`). Integer combinations of generating tests are dense (`exists_comb_tendsto`).
Hence the kernel identity of the reference field holds for every test
(`setIntegral_href`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-! ### The isometry bound -/

theorem integral_sq_predSum_le (hC : SignedCoupling q w P F X B h) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (φ : HTest) (n : ℕ) :
    ∫ ω, predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ) n ω ^ 2 ∂P ≤
      greenCov (points hWin) φ φ := by
  have : IsProbabilityMeasure P := hC.1
  have hg := isIntegrand_coupling hC φ
  have hX := isSqMart_noiseC hC hτ
  have e := hX.integral_elemSum_mul_eq hτ.measurable' (hg.adapted n) (hg.adapted n)
    (hg.abs_coef_le n) (hg.abs_coef_le n)
  have e' : ∫ ω, predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ) n ω ^ 2 ∂P =
      ∫ ω, (∫ u in below τ ω, N2_2Avg.stepF n (integrand P X φ ω) u ^ 2) ∂P := by
    simp only [sq]
    exact e
  rw [e']
  refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => setIntegral_nonneg_of_ae
    (Eventually.of_forall fun u => sq_nonneg _)) (integrable_const (greenCov (points hWin) φ φ))
    (Eventually.of_forall fun ω => ?_)).trans (by simp)
  refine (setIntegral_le_integral ?_ (Eventually.of_forall fun u => sq_nonneg _)).trans
    ((N2_2Avg.integral_stepF_sq_le n (hg.memLp ω)).trans (hg.bound ω))
  have := integrable_stepC_mul univ n n (N2_2Avg.avgB n (integrand P X φ ω))
    (N2_2Avg.avgB n (integrand P X φ ω))
  rw [Measure.restrict_univ] at this
  refine this.congr (Eventually.of_forall fun u => ?_)
  simp only [sq, stepF_eq_stepC]

/-- **The isometry bound.** -/
theorem eLpNorm_ilimF_le (hC : SignedCoupling q w P F X B h) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (φ : HTest) :
    eLpNorm (ilimF hC hτ φ) 2 P ≤ ENNReal.ofReal (Real.sqrt (greenCov (points hWin) φ φ)) := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨hI, hL, -⟩ := ilimF_spec hC hτ φ
  have hb : ∀ n, eLpNorm (ilimF hC hτ φ) 2 P ≤
      eLpNorm (predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ) n - ilimF hC hτ φ) 2 P +
        ENNReal.ofReal (Real.sqrt (greenCov (points hWin) φ φ)) := by
    intro n
    have hS := memLp_predSum hC hτ φ n
    have e : ilimF hC hτ φ = -(predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ) n -
        ilimF hC hτ φ) + predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ) n := by abel
    calc eLpNorm (ilimF hC hτ φ) 2 P
        ≤ eLpNorm (-(predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ) n -
            ilimF hC hτ φ)) 2 P +
          eLpNorm (predSum (stoppedProcess (noiseC P B) τ) (integrand P X φ) n) 2 P := by
          conv_lhs => rw [e]
          exact eLpNorm_add_le (hS.sub hI).neg.aestronglyMeasurable hS.aestronglyMeasurable
            one_le_two
      _ ≤ _ := by
          rw [eLpNorm_neg]
          gcongr
          rw [eLpNorm_two_eq_sqrt hS]
          exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (integral_sq_predSum_le hC hτ φ n))
  have hlim : Tendsto (fun n => eLpNorm (predSum (stoppedProcess (noiseC P B) τ)
      (integrand P X φ) n - ilimF hC hτ φ) 2 P +
        ENNReal.ofReal (Real.sqrt (greenCov (points hWin) φ φ))) atTop
      (𝓝 (0 + ENNReal.ofReal (Real.sqrt (greenCov (points hWin) φ φ)))) :=
    hL.add tendsto_const_nhds
  rw [zero_add] at hlim
  exact ge_of_tendsto' hlim hb

/-! ### Cauchy–Schwarz for the remaining forms -/

theorem vcov_sq_le (hC : SignedCoupling q w P F X B h) (τ : Ω → ℝ≥0∞) (x y : HTest) (ω : Ω) :
    vcov P X τ x y ω ^ 2 ≤ vcov P X τ x x ω * vcov P X τ y y ω := by
  have hq : ∀ t : ℝ, 0 ≤ vcov P X τ y y ω * (t * t) + 2 * vcov P X τ x y ω * t +
      vcov P X τ x x ω := by
    intro t
    have h0 := vcov_self_nonneg hC τ (x + t • y) ω
    rw [vcov_add_left hC, vcov_add_right hC, vcov_add_right hC, vcov_smul_left, vcov_smul_left,
      vcov_smul_right, vcov_smul_right, vcov_comm τ y x] at h0
    nlinarith [h0]
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith [hd]

theorem vcov_le_greenCov (hC : SignedCoupling q w P F X B h) (τ : Ω → ℝ≥0∞) (x : HTest)
    (ω : Ω) : vcov P X τ x x ω ≤ greenCov (points hWin) x x := by
  rw [vcov_self_eq]
  have : 0 ≤ Qf (integrand P X x) τ ω :=
    setIntegral_nonneg_of_ae (Eventually.of_forall fun u => sq_nonneg _)
  linarith

/-- **Continuity of the remaining form in the test.** -/
theorem abs_vcov_sub_le (hC : SignedCoupling q w P F X B h) (τ : Ω → ℝ≥0∞) (ψ χ : HTest)
    (ω : Ω) :
    |vcov P X τ ψ ψ ω - vcov P X τ χ χ ω| ≤
      Real.sqrt (greenCov (points hWin) ((ψ - χ : HTest) : ℂ → ℝ) ((ψ - χ : HTest) : ℂ → ℝ)) *
        Real.sqrt (greenCov (points hWin) ((ψ + χ : HTest) : ℂ → ℝ) ((ψ + χ : HTest) : ℂ → ℝ)) := by
  have hsubL : ∀ y, vcov P X τ (ψ - χ) y ω = vcov P X τ ψ y ω - vcov P X τ χ y ω := fun y => by
    have := vcov_add_left hC τ (ψ - χ) χ y ω
    rw [sub_add_cancel] at this
    linarith
  have e : vcov P X τ ψ ψ ω - vcov P X τ χ χ ω = vcov P X τ (ψ - χ) (ψ + χ) ω := by
    rw [hsubL, vcov_add_right hC, vcov_add_right hC, vcov_comm τ χ ψ]
    ring
  rw [e, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (greenCov_self_nonneg _)]
  refine Real.sqrt_le_sqrt ((vcov_sq_le hC τ _ _ ω).trans ?_)
  exact mul_le_mul (vcov_le_greenCov hC τ _ ω) (vcov_le_greenCov hC τ _ ω)
    (vcov_self_nonneg hC τ _ ω) (greenCov_self_nonneg _)

end IGBlueprint.Lib.N2_2Integrand
