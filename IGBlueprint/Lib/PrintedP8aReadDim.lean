import LQGMetric.Field.StandardBorelRange
import InteractingSLE.GFF.LocalSets.SubdomainLaw
import IGBlueprint.Lib.P4R1DThin

/-!
# A mean of a local set with a thin set: three facts

The mean of the zero-boundary part given the germ σ-algebra is the conditional expectation of every pairing, it is
locally `H^{-1/8}`, and there are countably many tests which separate distributions off any set.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open QuantumZipper InteractingSLE InteractingSLE.LocalSets LQGMetric
open scoped NNReal ENNReal Distributions

namespace IGBlueprint.PrintedIV

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-! ### The variance -/

theorem dualNormSq_ofReal_smul (U : Set ℂ) (V : Set (ℂ → ℝ)) (μ : Measure ℂ) {t : ℝ} (ht : 0 ≤ t) :
    dualNormSq U V (ENNReal.ofReal t • μ) = ENNReal.ofReal (t ^ 2) * dualNormSq U V μ := by
  unfold dualNormSq
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun f => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal ht, smul_eq_mul, mul_pow, mul_div_assoc,
    ENNReal.ofReal_mul (sq_nonneg t)]

theorem dualCov_ofReal_smul (U : Set ℂ) (V : Set (ℂ → ℝ)) (μ ν : Measure ℂ) {t : ℝ} (ht : 0 ≤ t) :
    dualCov U V (ENNReal.ofReal t • μ) (ENNReal.ofReal t • ν) = t ^ 2 * dualCov U V μ ν := by
  unfold dualCov
  rw [← smul_add, dualNormSq_ofReal_smul U V _ ht, dualNormSq_ofReal_smul U V _ ht,
    dualNormSq_ofReal_smul U V _ ht]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg t)]
  ring

theorem testMeasPos_smul (f : ℂ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    testMeasPos (t • f) = ENNReal.ofReal t • testMeasPos f := by
  unfold testMeasPos
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext z
  simp only [Pi.smul_apply, smul_eq_mul]
  exact ENNReal.ofReal_mul ht

theorem testMeasNeg_smul (f : ℂ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    testMeasNeg (t • f) = ENNReal.ofReal t • testMeasNeg f := by
  unfold testMeasNeg
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext z
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← mul_neg]
  exact ENNReal.ofReal_mul ht

theorem zeroGFFTestCov_neg_self (U : Set ℂ) (f : ℂ → ℝ) :
    zeroGFFTestCov U (-f) (-f) = zeroGFFTestCov U f f := by
  have h1 : testMeasPos (-f) = testMeasNeg f := rfl
  have h2 : testMeasNeg (-f) = testMeasPos f := by
    unfold testMeasNeg testMeasPos
    simp only [Pi.neg_apply, neg_neg]
  unfold zeroGFFTestCov
  rw [h1, h2]
  ring

theorem zeroGFFTestCov_smul_all (U : Set ℂ) (f : ℂ → ℝ) (t : ℝ) :
    zeroGFFTestCov U (t • f) (t • f) = t ^ 2 * zeroGFFTestCov U f f := by
  have key : ∀ s : ℝ, 0 ≤ s → zeroGFFTestCov U (s • f) (s • f) = s ^ 2 * zeroGFFTestCov U f f := by
    intro s hs
    unfold zeroGFFTestCov
    rw [testMeasPos_smul f hs, testMeasNeg_smul f hs]
    simp only [dualCov_ofReal_smul _ _ _ _ hs]
    ring
  rcases le_total 0 t with ht | ht
  · exact key t ht
  · have e : t • f = -((-t) • f) := by rw [neg_smul, neg_neg]
    rw [e, zeroGFFTestCov_neg_self, key (-t) (neg_nonneg.2 ht), neg_sq]

/-- The energy does not see the domain once the function is supported in it. -/
theorem dualNormSq_le_upper {U : Set ℂ} (hU : U ⊆ H) (μ : Measure ℂ) :
    dualNormSq U (zeroSpace U) μ ≤ dualNormSq H (zeroSpace H) μ := by
  unfold dualNormSq
  refine iSup₂_le fun f hf => ?_
  have hsupp : ∀ D : Set ℂ, tsupport f ⊆ D → dirichletEnergyOn D f = dirichletEnergyOn univ f := by
    intro D hD
    unfold dirichletEnergyOn
    rw [Measure.restrict_univ]
    congr 1
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_
    have h0 : fderiv ℝ f z = 0 := by
      by_contra h
      exact hz (hD (support_fderiv_subset ℝ h))
    rw [h0, norm_zero]
    norm_num
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hf
  have e : dirichletEnergyOn U f = dirichletEnergyOn H f := by
    rw [hsupp U h3, hsupp H (h3.trans hU)]
  rw [e] at h4 ⊢
  exact le_iSup₂ (f := fun g (_ : g ∈ {g ∈ zeroSpace H | 0 < dirichletEnergyOn H g}) =>
    ENNReal.ofReal ((∫ x, g x ∂μ) ^ 2 / dirichletEnergyOn H g)) f ⟨⟨h1, h2, h3.trans hU⟩, h4⟩

/-- The variance on a part of the half plane is bounded by a constant which depends on the test only. -/
theorem exists_zeroGFFTestCov_bound (φ : HTest) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ U : Set ℂ, U ⊆ H → zeroGFFTestCov U φ φ ≤ C := by
  have hadm := IGBlueprint.Lib.N7_1F.hWin_adm
  set N : Measure ℂ → ℝ := fun μ => (dualNormSq H (zeroSpace H) μ).toReal with hN
  set P1 := testMeasPos ⇑φ with hP1
  set Q1 := testMeasNeg ⇑φ with hQ1
  refine ⟨N (P1 + P1) / 2 + N (Q1 + Q1) / 2 + N P1 + N Q1, by positivity, fun U hU => ?_⟩
  have e2 : ⇑((2 : ℝ) • φ) = (2 : ℝ) • ⇑φ := rfl
  have two : ∀ μ : Measure ℂ, ENNReal.ofReal 2 • μ = μ + μ := by
    intro μ
    rw [ENNReal.ofReal_ofNat, two_smul]
  have f1 : dualNormSq H (zeroSpace H) P1 ≠ ⊤ := (hadm φ).1.2.2.ne
  have f2 : dualNormSq H (zeroSpace H) Q1 ≠ ⊤ := (hadm φ).2.2.2.ne
  have f3 : dualNormSq H (zeroSpace H) (P1 + P1) ≠ ⊤ := by
    have h := (hadm ((2 : ℝ) • φ)).1.2.2.ne
    rw [e2, testMeasPos_smul _ (by norm_num : (0 : ℝ) ≤ 2), two] at h
    exact h
  have f4 : dualNormSq H (zeroSpace H) (Q1 + Q1) ≠ ⊤ := by
    have h := (hadm ((2 : ℝ) • φ)).2.2.2.ne
    rw [e2, testMeasNeg_smul _ (by norm_num : (0 : ℝ) ≤ 2), two] at h
    exact h
  have mono : ∀ μ : Measure ℂ, dualNormSq H (zeroSpace H) μ ≠ ⊤ →
      (dualNormSq U (zeroSpace U) μ).toReal ≤ N μ := fun μ h =>
    ENNReal.toReal_mono h (dualNormSq_le_upper hU μ)
  have m1 := mono _ f1
  have m2 := mono _ f2
  have m3 := mono _ f3
  have m4 := mono _ f4
  have hPQ : dualNormSq U (zeroSpace U) (Q1 + P1) = dualNormSq U (zeroSpace U) (P1 + Q1) := by
    rw [add_comm]
  have n0 : ∀ μ : Measure ℂ, 0 ≤ (dualNormSq U (zeroSpace U) μ).toReal := fun _ => ENNReal.toReal_nonneg
  unfold zeroGFFTestCov dualCov
  rw [← hP1, ← hQ1, hPQ]
  linarith [n0 P1, n0 Q1, n0 (P1 + Q1)]

/-! ### The mean is the conditional expectation -/

theorem tendsto_cos_quotient (x : ℝ) :
    Tendsto (fun n : ℕ => 2 * (1 - Real.cos (((n : ℝ) + 1)⁻¹ * x)) / (((n : ℝ) + 1)⁻¹) ^ 2) atTop
      (𝓝 (x ^ 2)) := by
  set t : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with ht
  have ht0 : Tendsto t atTop (𝓝 0) := by
    simpa only [ht, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htx : Tendsto (fun n => |t n * x|) atTop (𝓝 0) := by
    have := (ht0.mul_const x).abs
    rwa [zero_mul, abs_zero] at this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun n => t n ^ 2 * (x ^ 4 * (5 / 48))) atTop (𝓝 0) := by
    have := (ht0.pow 2).mul_const (x ^ 4 * (5 / 48))
    rwa [zero_pow two_ne_zero, zero_mul] at this
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [htx.eventually (eventually_le_nhds (zero_lt_one' ℝ))] with n hn
  have htn : 0 < t n := by positivity
  have htn' : t n ≠ 0 := htn.ne'
  have hb := Real.cos_bound hn
  have e : 2 * (1 - Real.cos (t n * x)) / t n ^ 2 - x ^ 2
      = -(2 / t n ^ 2) * (Real.cos (t n * x) - (1 - (t n * x) ^ 2 / 2)) := by
    field_simp
    ring
  show ‖2 * (1 - Real.cos (t n * x)) / t n ^ 2 - x ^ 2‖ ≤ _
  rw [e, norm_mul, norm_neg, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / t n ^ 2), Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans (le_of_eq ?_)
  have h4 : |t n * x| ^ 4 = (t n * x) ^ 4 := by
    rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [h4]
  field_simp
  ring

/-- **The mean is the conditional expectation.** No assumption on the random domain beyond that it lies in the half
plane. -/
theorem condExp_apply_of_condZero {P : Measure Ω} [IsProbabilityMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {h₀ g : Ω → HField}
    (hh₀ : letI := mΩ; LQGMetric.IsZeroBoundaryGFF upperHalfPlaneOpens h₀ P) (hg : Measurable[G] g)
    (U : Ω → Set ℂ) (hU : ∀ ω, U ω ⊆ H) (hc : letI := mΩ; IsCondZeroBoundaryGFF P G U (fun ω => h₀ ω - g ω)) (φ : HTest) :
    (fun ω => g ω φ) =ᵐ[P] condExp G P (fun ω => h₀ ω φ) := by
  letI : MeasurableSpace Ω := mΩ
  set X : Ω → ℝ := fun ω => h₀ ω φ - g ω φ with hXdef
  have hh0m : Measurable[mΩ] fun ω => h₀ ω φ := (measurable_distOn_apply φ).comp hh₀.measurable
  have hgm : Measurable[G] fun ω => g ω φ := (measurable_distOn_apply φ).comp hg
  have hXm : Measurable[mΩ] X := hh0m.sub (hgm.mono hG le_rfl)
  obtain ⟨C, hC0, hC⟩ := exists_zeroGFFTestCov_bound φ
  set s : Ω → ℝ := fun ω => zeroGFFTestCov (U ω) φ φ with hs
  have hchar : ∀ t : ℝ, P[fun ω => Complex.exp (Complex.I * ((t * X ω : ℝ) : ℂ)) | G]
      =ᵐ[P] fun ω => ((Real.exp (-(1 / 2) * (t ^ 2 * s ω)) : ℝ) : ℂ) := by
    intro t
    have e : (fun ω => Complex.exp (Complex.I * ((t * X ω : ℝ) : ℂ)))
        = fun ω => Complex.exp (Complex.I * (((h₀ ω - g ω) (t • φ) : ℝ) : ℂ)) := by
      funext ω
      simp only [map_smul, ContinuousLinearMap.sub_apply, smul_eq_mul, hXdef]
    rw [e]
    refine (hc (t • φ)).trans (Eventually.of_forall fun ω => ?_)
    all_goals
      have e2 : ⇑(t • φ) = t • ⇑φ := rfl
      show ((Real.exp (-(1 / 2) * zeroGFFTestCov (U ω) ⇑(t • φ) ⇑(t • φ)) : ℝ) : ℂ) = _
      simp only [e2, zeroGFFTestCov_smul_all, hs]
  have hexp : ∀ t : ℝ, Integrable (fun ω => Complex.exp (Complex.I * ((t * X ω : ℝ) : ℂ))) P := by
    intro t
    refine (integrable_const (1 : ℝ)).mono' ?_ (Eventually.of_forall fun ω => ?_)
    · exact (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_const.mul hXm)))).aestronglyMeasurable
    · exact (Complex.norm_exp_I_mul_ofReal _).le
  -- the second moment
  have hE : ∀ t : ℝ, Integrable (fun ω => Real.exp (-(1 / 2) * (t ^ 2 * s ω))) P := by
    intro t
    have h1 : Integrable (fun ω => ((Real.exp (-(1 / 2) * (t ^ 2 * s ω)) : ℝ) : ℂ)) P :=
      integrable_condExp.congr (hchar t)
    exact h1.re
  have hcos : ∀ t : ℝ, Integrable (fun ω => Real.cos (t * X ω)) P := by
    intro t
    refine (hexp t).re.congr (Eventually.of_forall fun ω => ?_)
    show (Complex.exp (Complex.I * ((t * X ω : ℝ) : ℂ))).re = _
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have hcos_int : ∀ t : ℝ, ∫ ω, Real.cos (t * X ω) ∂P = ∫ ω, Real.exp (-(1 / 2) * (t ^ 2 * s ω)) ∂P := by
    intro t
    have h1 : ∫ ω, Complex.exp (Complex.I * ((t * X ω : ℝ) : ℂ)) ∂P
        = ∫ ω, ((Real.exp (-(1 / 2) * (t ^ 2 * s ω)) : ℝ) : ℂ) ∂P := by
      exact (integral_condExp hG).symm.trans (integral_congr_ae (hchar t))
    have h2 := integral_re (hexp t)
    simp only [RCLike.re_to_complex] at h2
    rw [h1, integral_complex_ofReal, Complex.ofReal_re] at h2
    rw [← h2]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    show _ = (Complex.exp (Complex.I * ((t * X ω : ℝ) : ℂ))).re
    rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  set t : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹ with ht
  set f : ℕ → Ω → ℝ := fun n ω => 2 * (1 - Real.cos (t n * X ω)) / t n ^ 2 with hf
  have hf0 : ∀ n ω, 0 ≤ f n ω := fun n ω =>
    div_nonneg (mul_nonneg zero_le_two (sub_nonneg.2 (Real.cos_le_one _))) (sq_nonneg _)
  have hfi : ∀ n, Integrable (f n) P := fun n =>
    (((integrable_const 1).sub (hcos (t n))).const_mul 2).div_const _
  have hfb : ∀ n, ∫ ω, f n ω ∂P ≤ C := by
    intro n
    have htn : 0 < t n := by positivity
    have h1 : 1 - (t n) ^ 2 * C / 2 ≤ ∫ ω, Real.cos (t n * X ω) ∂P := by
      rw [hcos_int]
      have h2 : ∫ _ : Ω, (1 - (t n) ^ 2 * C / 2) ∂P ≤ ∫ ω, Real.exp (-(1 / 2) * ((t n) ^ 2 * s ω)) ∂P := by
        refine integral_mono (integrable_const _) (hE (t n)) fun ω => ?_
        have h3 := Real.add_one_le_exp (-(1 / 2) * ((t n) ^ 2 * s ω))
        have h4 : (t n) ^ 2 * s ω ≤ (t n) ^ 2 * C := mul_le_mul_of_nonneg_left (hC _ (hU ω)) (sq_nonneg _)
        linarith
      rwa [integral_const, probReal_univ, one_smul] at h2
    have e : ∫ ω, f n ω ∂P = 2 * (1 - ∫ ω, Real.cos (t n * X ω) ∂P) / t n ^ 2 := by
      simp only [hf]
      rw [integral_div, integral_const_mul, integral_sub (integrable_const 1) (hcos (t n)), integral_const,
        probReal_univ, one_smul]
    rw [e, div_le_iff₀ (by positivity)]
    nlinarith
  have hX2 : ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P ≤ ENNReal.ofReal C := by
    have hlim : ∀ ω, liminf (fun n => ENNReal.ofReal (f n ω)) atTop = ENNReal.ofReal (X ω ^ 2) := fun ω =>
      (ENNReal.tendsto_ofReal (tendsto_cos_quotient (X ω))).liminf_eq
    calc ∫⁻ ω, ENNReal.ofReal (X ω ^ 2) ∂P
        = ∫⁻ ω, liminf (fun n => ENNReal.ofReal (f n ω)) atTop ∂P := by simp only [hlim]
      _ ≤ liminf (fun n => ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P) atTop := by
          refine lintegral_liminf_le fun n => ENNReal.measurable_ofReal.comp ?_
          exact (((Real.measurable_cos.comp (measurable_const.mul hXm)).const_sub 1).const_mul 2).div_const _
      _ ≤ ENNReal.ofReal C := by
          refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
          rw [← ofReal_integral_eq_lintegral_ofReal (hfi n) (Eventually.of_forall (hf0 n))]
          exact ENNReal.ofReal_le_ofReal (hfb n)
  have hXint : Integrable X P := by
    have h2 : MemLp X 2 P := by
      refine (memLp_two_iff_integrable_sq hXm.aestronglyMeasurable).2
        ⟨(hXm.pow_const 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun ω => sq_nonneg _)]
      exact hX2.trans_lt ENNReal.ofReal_lt_top
    exact h2.integrable one_le_two
  -- the mean of the error vanishes on every event of `G`
  have hzero : ∀ B : Set Ω, MeasurableSet[G] B → ∫ ω in B, X ω ∂P = 0 := by
    intro B hB
    have hlaw : (P.restrict B).map X = (P.restrict B).map (fun ω => -X ω) := by
      refine Measure.ext_of_charFun (funext fun u => ?_)
      have key : ∀ v : ℝ, ∫ ω in B, Complex.exp (Complex.I * ((v * X ω : ℝ) : ℂ)) ∂P
          = ∫ ω in B, ((Real.exp (-(1 / 2) * (v ^ 2 * s ω)) : ℝ) : ℂ) ∂P := by
        intro v
        rw [← setIntegral_condExp hG (hexp v) hB]
        exact integral_congr_ae (ae_restrict_of_ae (hchar v))
      have h1 : ∀ (Y : Ω → ℝ), Measurable Y → ∀ v : ℝ, (∀ ω, u * Y ω = v * X ω) →
          charFun ((P.restrict B).map Y) u = ∫ ω in B, Complex.exp (Complex.I * ((v * X ω : ℝ) : ℂ)) ∂P := by
        intro Y hY v hv
        rw [charFun_apply_real, integral_map hY.aemeasurable (by fun_prop)]
        refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
        show Complex.exp (u * (Y ω : ℂ) * Complex.I) = Complex.exp (Complex.I * ((v * X ω : ℝ) : ℂ))
        rw [← hv ω, mul_comm Complex.I, Complex.ofReal_mul]
      rw [h1 X hXm u fun _ => rfl, h1 (fun ω => -X ω) hXm.neg (-u) fun ω => by
        show u * -X ω = -u * X ω
        ring, key, key, neg_sq]
    have h1 : ∫ x, x ∂((P.restrict B).map X) = ∫ ω in B, X ω ∂P :=
      integral_map hXm.aemeasurable aestronglyMeasurable_id
    have h2 : ∫ x, x ∂((P.restrict B).map (fun ω => -X ω)) = ∫ ω in B, -X ω ∂P :=
      integral_map hXm.neg.aemeasurable aestronglyMeasurable_id
    rw [hlaw, h2, integral_neg] at h1
    linarith
  have hce : (0 : Ω → ℝ) =ᵐ[P] P[X | G] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hG hXint (fun _ _ _ => integrableOn_zero)
      (fun B hB _ => ?_) aestronglyMeasurable_const
    rw [hzero B hB]
    simp
  have hh0i : Integrable (fun ω => h₀ ω φ) P := (hh₀.process.gaussian.hasGaussianLaw_eval φ).integrable
  have hgi : Integrable (fun ω => g ω φ) P := by
    refine (hh0i.sub hXint).congr (Eventually.of_forall fun ω => ?_)
    show h₀ ω φ - X ω = g ω φ
    simp [hXdef]
  have e : (fun ω => h₀ ω φ) = (fun ω => g ω φ) + X := by
    funext ω
    simp [hXdef]
  rw [e]
  refine EventuallyEq.symm ((condExp_add hgi hXint G).trans ?_)
  rw [condExp_of_stronglyMeasurable hG hgm.stronglyMeasurable hgi]
  filter_upwards [hce] with ω hω
  rw [Pi.add_apply, ← hω, Pi.zero_apply, add_zero]

/-! ### Countably many tests -/

/-- There are countably many tests with compact supports in the half plane such that two distributions which agree on
those supported off `E` agree on all tests off `E`, whatever the relatively closed set `E`. -/
theorem exists_countable_tests :
    ∃ (J : Type) (_ : Countable J) (L : J → Set ℂ) (ψ : J → HTest),
      (∀ j, IsCompact (L j)) ∧ (∀ j, L j ⊆ H) ∧ (∀ j, tsupport (ψ j) ⊆ L j) ∧
        ∀ E : Set ℂ, IsOpen (H \ E) → ∀ c c' : HField, (∀ j, Disjoint (L j) E → c (ψ j) = c' (ψ j)) →
          ∀ φ : HTest, Disjoint (tsupport φ) E → c φ = c' φ := by
  set ctr : ℚ × ℚ × ℚ → ℂ := fun b => ⟨(b.1 : ℝ), (b.2.1 : ℝ)⟩ with hctr
  set B : Finset (ℚ × ℚ × ℚ) → Set ℂ := fun s => ⋃ b ∈ s, closedBall (ctr b) (b.2.2 : ℝ) with hB
  have hBc : ∀ s, IsCompact (B s) := fun s => s.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  set K : Finset (ℚ × ℚ × ℚ) → TopologicalSpace.Compacts ℂ := fun s => ⟨B s, hBc s⟩ with hK
  have hd : ∀ s, ∃ d : ℕ → 𝓓^{⊤}_{K s}(ℂ, ℝ), DenseRange d := fun s => TopologicalSpace.exists_dense_seq _
  choose d hd using hd
  refine ⟨{s : Finset (ℚ × ℚ × ℚ) // B s ⊆ H} × ℕ, inferInstance, fun j => B j.1.1,
    fun j => TestFunction.ofSupportedIn (K := K j.1.1) j.1.2 (d j.1.1 j.2), fun j => hBc _, fun j => j.1.2,
    fun j => (d j.1.1 j.2).tsupport_subset, ?_⟩
  intro E hE c c' hcc φ hφ
  set W : Set ℂ := H \ E with hW
  have hφW : tsupport φ ⊆ W := fun z hz => ⟨φ.tsupport_subset hz, fun hzE => hφ.le_bot ⟨hz, hzE⟩⟩
  have hball : ∀ z ∈ W, ∃ b : ℚ × ℚ × ℚ, z ∈ ball (ctr b) (b.2.2 : ℝ) ∧ closedBall (ctr b) (b.2.2 : ℝ) ⊆ W := by
    intro z hz
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hE z hz
    obtain ⟨q1, h1, h1'⟩ := exists_rat_btwn (show z.re - δ / 8 < z.re + δ / 8 by linarith)
    obtain ⟨q2, h2, h2'⟩ := exists_rat_btwn (show z.im - δ / 8 < z.im + δ / 8 by linarith)
    obtain ⟨r, h3, h3'⟩ := exists_rat_btwn (show δ / 4 < δ / 2 by linarith)
    have hdist : dist z (ctr (q1, q2, r)) < δ / 4 := by
      rw [dist_eq_norm]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      have e1 : |(z - ctr (q1, q2, r)).re| < δ / 8 := by
        rw [Complex.sub_re, abs_sub_lt_iff]
        constructor <;> simp only [hctr] <;> linarith
      have e2 : |(z - ctr (q1, q2, r)).im| < δ / 8 := by
        rw [Complex.sub_im, abs_sub_lt_iff]
        constructor <;> simp only [hctr] <;> linarith
      linarith
    refine ⟨(q1, q2, r), mem_ball.2 (hdist.trans h3), fun w hw => hsub (mem_ball.2 ?_)⟩
    have h4 := dist_triangle w (ctr (q1, q2, r)) z
    rw [mem_closedBall] at hw
    rw [dist_comm] at hdist
    linarith
  set T : Set (ℚ × ℚ × ℚ) := {b | closedBall (ctr b) (b.2.2 : ℝ) ⊆ W} with hT
  obtain ⟨t, ht⟩ := φ.hasCompactSupport.isCompact.elim_finite_subcover
    (fun b : T => ball (ctr b.1) (b.1.2.2 : ℝ)) (fun _ => isOpen_ball) (fun z hz => by
      obtain ⟨b, h1, h2⟩ := hball z (hφW hz)
      exact mem_iUnion.2 ⟨⟨b, h2⟩, h1⟩)
  set s : Finset (ℚ × ℚ × ℚ) := t.image Subtype.val with hs
  have hφs : tsupport φ ⊆ B s := by
    intro z hz
    obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.1 (ht hz)
    exact mem_iUnion₂.2 ⟨b.1, Finset.mem_image_of_mem _ hb, ball_subset_closedBall hzb⟩
  have hsW : B s ⊆ W := by
    refine iUnion₂_subset fun b hb => ?_
    obtain ⟨b', -, rfl⟩ := Finset.mem_image.1 hb
    exact b'.2
  have hsH : B s ⊆ H := hsW.trans sdiff_subset
  set Φ : 𝓓^{⊤}_{K s}(ℂ, ℝ) →L[ℝ] HTest :=
    TestFunction.ofSupportedInCLM ℝ (show (K s : Set ℂ) ⊆ upperHalfPlaneOpens from hsH) with hΦ
  set f : 𝓓^{⊤}_{K s}(ℂ, ℝ) :=
    ⟨φ, φ.contDiff, fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hφs h)⟩ with hfdef
  have hfφ : Φ f = φ := by
    ext x
    rfl
  have heq : (fun u => c (Φ u)) = fun u => c' (Φ u) := by
    refine (hd s).equalizer (c.continuous.comp Φ.continuous) (c'.continuous.comp Φ.continuous) (funext fun n => ?_)
    exact hcc (⟨s, hsH⟩, n) (disjoint_left.2 fun z hz hzE => (hsW hz).2 hzE)
  have := congrFun heq f
  simpa only [hfφ] using this

end IGBlueprint.PrintedIV
