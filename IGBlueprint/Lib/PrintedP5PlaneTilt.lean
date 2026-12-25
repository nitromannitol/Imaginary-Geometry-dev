import IGBlueprint.Lib.N21_2PlaneCovVec

/-!
# IG IV 1.7, the whole plane: the Green covariance with a fixed test is a distribution

Outside a generated ray the map `φ ↦ G(ψ, φ)` is defined on all test functions of the plane,
also on those which meet the ray. It is linear and bounded by the supremum norm on each compact
set, hence it is a distribution. This is the shift of the conditional mean under a change of the
field by a fixed function.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal Real RealInnerProductSpace Distributions

namespace IGBlueprint.PrintedP5

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_2
  QuantumZipper QuantumZipper.K3 QuantumZipper.Thm11Asm LQGMetric

/-- A density dominated by a multiple of a positive test has a dominated dual norm. -/
theorem dualNormSq_le_of_dom {U : Set ℂ} {ρ χ : ℂ → ℝ} (hρ : Continuous ρ)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hχ0 : ∀ z, 0 ≤ χ z) {S : ℝ} (hS : 0 ≤ S)
    (hle : ∀ z, |ρ z| ≤ S * χ z)
    (hfin : dualNormSq U (zeroSpace U) (testMeasPos χ) < ⊤)
    (hpos : ∃ g ∈ zeroSpace U, 0 < dirichletEnergyOn U g) :
    dualNormSq U (zeroSpace U) (testMeasPos ρ) ≤
      ENNReal.ofReal (S ^ 2 * (dualNormSq U (zeroSpace U) (testMeasPos χ)).toReal) := by
  set D := (dualNormSq U (zeroSpace U) (testMeasPos χ)).toReal with hD
  have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
  have hχfin : IsFiniteMeasure (testMeasPos χ) := (isGoodMeas_withDensity hχ hχc).1
  have hχsupp : ∃ K, IsCompact K ∧ testMeasPos χ Kᶜ = 0 := by
    refine ⟨tsupport χ, hχc.isCompact, ?_⟩
    rw [testMeasPos, withDensity_apply _ (isClosed_tsupport χ).measurableSet.compl,
      lintegral_congr_ae (ae_restrict_of_forall_mem (isClosed_tsupport χ).measurableSet.compl
        (fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz, ENNReal.ofReal_zero])),
      lintegral_zero]
  have hint : ∀ (σ f : ℂ → ℝ), Continuous σ →
      ∫ z, f z ∂(testMeasPos σ) = ∫ z, max (σ z) 0 * f z := by
    intro σ f hσ
    unfold testMeasPos
    rw [integral_withDensity_eq_integral_toReal_smul (f := fun z => ENNReal.ofReal (σ z))
      (ENNReal.measurable_ofReal.comp hσ.measurable)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal', smul_eq_mul]
  unfold dualNormSq
  refine iSup₂_le fun f hf => ENNReal.ofReal_le_ofReal ?_
  obtain ⟨hfV, hfE⟩ := hf
  rw [div_le_iff₀ hfE]
  have hfc : Continuous f := hfV.1.continuous
  set A := ∫ z, χ z * |f z| with hA
  have hiA : Integrable fun z => χ z * |f z| :=
    (hχ.mul hfc.abs).integrable_of_hasCompactSupport hχc.mul_right
  have hA0 : 0 ≤ A := integral_nonneg fun z => mul_nonneg (hχ0 z) (abs_nonneg _)
  -- the absolute value is approximated inside the test space
  have key : ∀ ε : ℝ, 0 < ε → A - ε * ∫ z, χ z ≤ Real.sqrt (D * dirichletEnergyOn U f) := by
    intro ε hε
    set g : ℂ → ℝ := fun z => Real.sqrt (f z ^ 2 + ε ^ 2) - ε with hg
    have hpo : ∀ z, 0 < f z ^ 2 + ε ^ 2 := fun z => by positivity
    have hg0 : ∀ z, f z = 0 → g z = 0 := by
      intro z hz
      simp only [hg, hz]
      rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hε.le, sub_self]
    have hgs : Function.support g ⊆ Function.support f := fun z hz h => hz (hg0 z h)
    have hgt : tsupport g ⊆ tsupport f := closure_mono hgs
    have hgV : g ∈ zeroSpace U :=
      ⟨(((hfV.1.pow 2).add contDiff_const).sqrt fun z => (hpo z).ne').sub contDiff_const,
        hfV.2.1.mono hgs, hgt.trans hfV.2.2⟩
    have hgc : Continuous g := hgV.1.continuous
    have hfd : ∀ z, ‖fderiv ℝ g z‖ ≤ ‖fderiv ℝ f z‖ := by
      intro z
      have h1 : HasFDerivAt f (fderiv ℝ f z) z :=
        (hfV.1.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h2 := (((h1.pow 2).add_const (ε ^ 2)).sqrt (hpo z).ne').sub_const ε
      rw [h2.fderiv, smul_smul, norm_smul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      have hs : 0 < Real.sqrt (f z ^ 2 + ε ^ 2) := Real.sqrt_pos.2 (hpo z)
      have hab : |f z| ≤ Real.sqrt (f z ^ 2 + ε ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by nlinarith)
      have e1 : 1 / (2 * Real.sqrt (f z ^ 2 + ε ^ 2)) * ((2 : ℕ) * f z ^ (2 - 1))
          = f z / Real.sqrt (f z ^ 2 + ε ^ 2) := by
        rw [pow_one]
        field_simp
        push_cast
        ring
      rw [nsmul_eq_mul, e1, Real.norm_eq_abs, abs_div, abs_of_pos hs, div_le_one hs]
      exact hab
    have hEg : dirichletEnergyOn U g ≤ dirichletEnergyOn U f := by
      unfold dirichletEnergyOn
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact integral_mono ((isDNSpace_zeroSpace U).energy g hgV)
        ((isDNSpace_zeroSpace U).energy f hfV)
        fun z => pow_le_pow_left₀ (norm_nonneg _) (hfd z) 2
    have h1 := sq_integral_le (isDNSpace_zeroSpace U) (μ := testMeasPos χ) hχsupp hfin hpos hgV
    rw [norm_gradFeat_sq ((isDNSpace_zeroSpace U).smooth g hgV)
      ((isDNSpace_zeroSpace U).energy g hgV), ← hD, hint χ g hχ] at h1
    have h2 : (∫ z, max (χ z) 0 * g z) = ∫ z, χ z * g z :=
      integral_congr_ae (ae_of_all _ fun z => by simp only [max_eq_left (hχ0 z)])
    rw [h2] at h1
    have h3 : (∫ z, χ z * g z) ≤ Real.sqrt (D * dirichletEnergyOn U f) := by
      refine Real.le_sqrt_of_sq_le (h1.trans ?_)
      exact mul_le_mul_of_nonneg_left hEg hD0
    refine le_trans ?_ h3
    have hi1 : Integrable fun z => χ z := hχ.integrable_of_hasCompactSupport hχc
    have hi2 : Integrable fun z => χ z * g z :=
      (hχ.mul hgc).integrable_of_hasCompactSupport hχc.mul_right
    rw [hA, ← integral_const_mul, ← integral_sub hiA (hi1.const_mul ε)]
    refine integral_mono (hiA.sub (hi1.const_mul ε)) hi2 fun z => ?_
    have h4 : |f z| ≤ g z + ε := by
      simp only [hg, sub_add_cancel]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by nlinarith)
    have h5 := mul_le_mul_of_nonneg_left h4 (hχ0 z)
    show χ z * |f z| - ε * χ z ≤ χ z * g z
    linarith
  have hAle : A ≤ Real.sqrt (D * dirichletEnergyOn U f) := by
    have ht : Tendsto (fun ε : ℝ => A - ε * ∫ z, χ z) (𝓝[>] 0) (𝓝 A) := by
      have : Tendsto (fun ε : ℝ => A - ε * ∫ z, χ z) (𝓝 0) (𝓝 (A - 0 * ∫ z, χ z)) :=
        (tendsto_id.mul_const _).const_sub _
      rw [zero_mul, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto ht (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)
  have hb : |∫ z, f z ∂(testMeasPos ρ)| ≤ S * A := by
    rw [hint ρ f hρ, ← Real.norm_eq_abs, hA, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hiA.const_mul S) (ae_of_all _ fun z => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    rw [abs_of_nonneg (le_max_right _ _)]
    exact (max_le (le_abs_self _) (abs_nonneg _)).trans (hle z)
  have hE0 : 0 ≤ D * dirichletEnergyOn U f := mul_nonneg hD0 hfE.le
  calc (∫ z, f z ∂(testMeasPos ρ)) ^ 2 = |∫ z, f z ∂(testMeasPos ρ)| ^ 2 := (sq_abs _).symm
    _ ≤ (S * Real.sqrt (D * dirichletEnergyOn U f)) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) (hb.trans (mul_le_mul_of_nonneg_left hAle hS)) 2
    _ = S ^ 2 * D * dirichletEnergyOn U f := by
        rw [mul_pow, Real.sq_sqrt hE0]
        ring

/-- **The covariance vector is bounded by the supremum norm** on each compact set. -/
theorem covVec_le {e : PlaneRay} (he : e.generated) (t : ℝ) (χ : PlaneTest) (hχ0 : ∀ z, 0 ≤ χ z)
    (φ : PlaneTest) {S : ℝ} (hS : 0 ≤ S) (hle : ∀ z, |φ z| ≤ S * χ z) :
    ‖covVec (e.outside t) φ‖ ≤
      2 * S * Real.sqrt (dualNormSq (e.outside t) (zeroSpace (e.outside t)) (testMeasPos χ)).toReal := by
  set U := e.outside t with hUdef
  have hU : IsOpen U := (isClosed_trace e t (he t).1 (he t).2.2.1).isOpen_compl
  set D := (dualNormSq U (zeroSpace U) (testMeasPos χ)).toReal with hD
  by_cases hpos : ∃ g ∈ zeroSpace U, 0 < dirichletEnergyOn U g
  swap
  · have h0 : covVec U φ = 0 :=
      eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace U) hpos (covVec_mem _ _)
    rw [h0, norm_zero]
    positivity
  have fin : ∀ σ : PlaneTest, dualNormSq U (zeroSpace U) (testMeasPos σ) < ⊤ := by
    intro σ
    haveI : IsFiniteMeasure (testMeasPos σ) :=
      (isGoodMeas_withDensity σ.continuous σ.hasCompactSupport).1
    rw [dualNormSq_zeroSpace_restrict hU]
    exact (plane_positive_admissible he t σ).2.2
  have half : ∀ σ : PlaneTest, (∀ z, |σ z| ≤ S * χ z) →
      ‖rieszVec U (zeroSpace U) ((testMeasPos σ).restrict U)‖ ≤ S * Real.sqrt D := by
    intro σ hσ
    have hadm := plane_positive_admissible he t σ
    rw [← hUdef] at hadm
    have := hadm.1
    haveI : IsFiniteMeasure (testMeasPos σ) :=
      (isGoodMeas_withDensity σ.continuous σ.hasCompactSupport).1
    obtain ⟨K, hK, -, hKμ⟩ := hadm.2.1
    have h1 := dualNormSq_eq_norm_rieszVec (isDNSpace_zeroSpace U) ⟨K, hK, hKμ⟩ hadm.2.2
    rw [← dualNormSq_zeroSpace_restrict hU] at h1
    have h2 := dualNormSq_le_of_dom (U := U) σ.continuous χ.continuous χ.hasCompactSupport hχ0 hS
      hσ (fin χ) hpos
    rw [h1, ← hD] at h2
    have hD0 : 0 ≤ D := ENNReal.toReal_nonneg
    have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
    have h4 : S ^ 2 * D = (S * Real.sqrt D) ^ 2 := by rw [mul_pow, Real.sq_sqrt hD0]
    rw [h4] at h3
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h3
  have hp := half φ hle
  have hn := half (-φ) fun z => by
    show |-(φ z)| ≤ S * χ z
    rw [abs_neg]
    exact hle z
  have hsplit : covVec U φ = rieszVec U (zeroSpace U) ((testMeasPos φ).restrict U) -
      rieszVec U (zeroSpace U) ((testMeasPos (-φ : PlaneTest)).restrict U) := rfl
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  linarith

/-- **The shift of the mean.** `φ ↦ G(ψ, φ)` outside the ray is a distribution on the plane. -/
theorem exists_covField {e : PlaneRay} (he : e.generated) (t : ℝ) (ψ : PlaneTest) :
    ∃ T : Fld ⊤, ∀ φ : PlaneTest, T φ = greenCov (e.outside t) ψ φ := by
  set U := e.outside t with hUdef
  have hzero : covVec U (0 : PlaneTest) = 0 := by
    have h := plane_covVec_linear he t (0 : PlaneTest) 0 0 1 fun z => by
      show (0 : ℝ) = 1 * 0 + 0
      ring
    rw [← hUdef, one_smul] at h
    exact left_eq_add.1 h
  let L : PlaneTest → ℝ := fun φ => ⟪covVec U ψ, covVec U φ⟫
  have hadd : ∀ f g : PlaneTest, L (f + g) = L f + L g := by
    intro f g
    have h := plane_covVec_linear he t f g (f + g) 1 fun z => by
      show f z + g z = 1 * f z + g z
      ring
    rw [← hUdef, one_smul] at h
    show ⟪covVec U ψ, covVec U (f + g : PlaneTest)⟫ = _
    rw [h, inner_add_right]
  have hsmul : ∀ (c : ℝ) (f : PlaneTest), L (c • f) = c • L f := by
    intro c f
    have h := plane_covVec_linear he t f 0 (c • f) c fun z => by
      show c * f z = c * f z + 0
      ring
    rw [← hUdef, hzero, add_zero] at h
    show ⟪covVec U ψ, covVec U (c • f : PlaneTest)⟫ = _
    rw [h, real_inner_smul_right]
    rfl
  have hLdef : ∀ φ : PlaneTest, L φ = ⟪covVec U ψ, covVec U φ⟫ := fun _ => rfl
  clear_value L
  have hcont : ∀ (K : TopologicalSpace.Compacts ℂ) (hK : (K : Set ℂ) ⊆ ((⊤ : TopologicalSpace.Opens ℂ) : Set ℂ)),
      Continuous (L ∘ TestFunction.ofSupportedIn (n := ⊤) (F := ℝ) hK) := by
    intro K hK
    obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : ℂ)
    let b : ContDiffBump (0 : ℂ) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
    let χ : PlaneTest := ⟨b, b.contDiff, b.hasCompactSupport, by simp⟩
    have hχ1 : ∀ z ∈ (K : Set ℂ), χ z = 1 := fun z hz =>
      b.one_of_mem_closedBall (closedBall_subset_closedBall (by
        show R ≤ |R| + 1
        linarith [le_abs_self R]) (hR hz))
    have hχ0 : ∀ z, 0 ≤ χ z := fun z => b.nonneg
    set C := ‖covVec U ψ‖ * (2 * Real.sqrt (dualNormSq U (zeroSpace U) (testMeasPos χ)).toReal) with hC
    have hbound : ∀ f : ContDiffMapSupportedIn ℂ ℝ ⊤ K,
        ‖(L ∘ TestFunction.ofSupportedIn (n := ⊤) (F := ℝ) hK) f‖ ≤
          C * ‖ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ f‖ := by
      intro f
      set S := ‖ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ f‖ with hS
      have hle : ∀ z, |(TestFunction.ofSupportedIn (n := ⊤) (F := ℝ) hK f : PlaneTest) z| ≤ S * χ z := by
        intro z
        show |f z| ≤ S * χ z
        by_cases hz : z ∈ (K : Set ℂ)
        · rw [hχ1 z hz, mul_one]
          exact (ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ f).norm_coe_le_norm z
        · rw [f.zero_on_compl hz]
          rw [Pi.zero_apply, abs_zero]
          exact mul_nonneg (norm_nonneg _) (hχ0 z)
      have h := covVec_le he t χ hχ0 _ (norm_nonneg _) hle
      rw [← hUdef] at h
      rw [Function.comp_apply, hLdef]
      refine (norm_inner_le_norm _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans (le_of_eq ?_)
      rw [hC]
      ring
    let M : ContDiffMapSupportedIn ℂ ℝ ⊤ K →ₗ[ℝ] ℝ :=
      { toFun := L ∘ TestFunction.ofSupportedIn (n := ⊤) (F := ℝ) hK
        map_add' := fun f g => by
          have h : (TestFunction.ofSupportedIn (n := ⊤) (F := ℝ) hK (f + g) : PlaneTest) =
              TestFunction.ofSupportedIn (n := ⊤) (F := ℝ) hK f +
                TestFunction.ofSupportedIn (n := ⊤) (F := ℝ) hK g := DFunLike.ext _ _ fun _ => rfl
          rw [Function.comp_apply, h, hadd]
          rfl
        map_smul' := fun c f => by
          have h : (TestFunction.ofSupportedIn (n := ⊤) (F := ℝ) hK (c • f) : PlaneTest) =
              c • TestFunction.ofSupportedIn (n := ⊤) (F := ℝ) hK f := DFunLike.ext _ _ fun _ => rfl
          rw [Function.comp_apply, h, hsmul]
          rfl }
    show Continuous M
    refine continuous_of_continuousAt_zero M ?_
    rw [ContinuousAt, map_zero]
    refine squeeze_zero_norm hbound ?_
    have h := (((ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ
      (E := ℂ) (F := ℝ) (n := ⊤) (K := K)).continuous.norm).tendsto 0).const_mul C
    rwa [map_zero, norm_zero, mul_zero] at h
  refine ⟨TestFunction.mkCLM ℝ L hadd hsmul hcont, fun φ => ?_⟩
  show L φ = greenCov U ψ φ
  rw [hLdef]
  exact (plane_greenCov_inner he t ψ φ).symm

end IGBlueprint.PrintedP5
