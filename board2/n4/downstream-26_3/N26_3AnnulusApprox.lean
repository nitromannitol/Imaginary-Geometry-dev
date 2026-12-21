import IGBlueprint.Capacity
import IGBlueprint.Lib.N26_1Capacity
import IGBlueprint.Lib.N30_2AnnulusTests
import IGBlueprint.Lib.N30_2AnnulusPairing
import IGBlueprint.Lib.N21_2PlaneCovVec
import IGBlueprint.Lib.N76_1ConvolutionJets
import IGBlueprint.Lib.N76_1TestContinuity
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-!
# Node 26.3, Stage 2: Annular Convolution Approximation, Hilbert Duality, and `L²` Recovery

100% strict (zero open premises; acyclic w.r.t. `S22` and `S26Inverse`).
Provides the shared analytic and probabilistic machinery for BOTH the proper-domain and
whole-plane reconstructions in `IGBlueprint.n26_3`:
* `scale_annulus_test` & `exists_outer_annulus_test`: scale-invariant radial probability bumps
  supported in prescribed annuli with weighted `L²` norm `≤ C₀ / n`.
* `convolveCellTest` & `convolveFullTest`: finite-cell convolution tests `ψ_j(w) = ∫_{C_j} f(x) ρ(w - x) dx`
  summing to `f * ρ`, with deterministic pointwise distribution convergence `g (f * ρ_n) → g f`
  for every `g : Fld U` via `N76_1ConvolutionJets.convolution_jet` + `N76_1TestContinuity`.
* `greenCov_convolveCell_le` & `plane_greenCov_convolveCell_le`: deterministic Hilbert Riesz
  duality bounds `greenCov A ψ_j ψ_j ≤ (∫_{C_j} |f|)^2 * ((2π)^3 * ∫ (ρ w * ‖w‖)^2)` in both
  proper domains and whole-plane ray complements `e.outside t`.
* `l2_error_of_greenGiven`, `l2_error_of_modGreenGiven_zeroMass`, `l2_circle_error_of_modGreenGiven`:
  exact `L²` (and circular `L²`) variance bounds from `GreenGiven` / `ModGreenGiven`.
* `recovers_real_of_l2_tendsto` & `recovers_circle_of_l2_tendsto`: Borel recovery via fast
  subsequence + Markov/Chebyshev + Borel–Cantelli + `limUnder`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric Complex
open scoped NNReal ENNReal Real RealInnerProductSpace Classical Distributions

namespace IGBlueprint.Lib.N26_3

open IGBlueprint IGBlueprint.Lib N21_2 N22_1 N26_1 N30_2AmbientCov N30_2AnnulusBumps
  N30_2AnnulusTests N30_2AnnulusPairing N76_1ConvolutionJets N76_1TestContinuity
  QuantumZipper QuantumZipper.K3 LQGMetric InteractingSLE.GFF

/-! ### Scale-invariant annular probability bumps -/

/-- Numerical constant `C₀` from `N30_2AnnulusTests.exists_normalized_annulus_test`. -/
def annulusC0 : ℝ := 64 * expNegInvGlue 1 / bumpMass

theorem annulusC0_nonneg : 0 ≤ annulusC0 :=
  div_nonneg (mul_nonneg (by norm_num) (expNegInvGlue.nonneg _)) bumpMass_pos.le

/-- Scale a smooth compactly supported plane test `ρ` by `s > 0` preserving mass `1` and
the scale-invariant weighted `L²` norm `∫ (ρ w * ‖w‖)^2`. -/
def scaleTest (s : ℝ) (ρ : PlaneTest) : PlaneTest where
  toFun w := (s ^ 2)⁻¹ * ρ (s⁻¹ • w)
  contDiff' := contDiff_const.mul (ρ.contDiff.comp (contDiff_const.smul contDiff_id))
  hasCompactSupport' := by
    by_cases hs : s = 0
    · simp [hs]
    · have hce : IsClosedEmbedding (fun w : ℂ => s⁻¹ • w) :=
        (Homeomorph.smulOfNeZero (inv_ne_zero hs)).isClosedEmbedding
      exact (ρ.hasCompactSupport.comp_isClosedEmbedding hce).const_mul _
  tsupport_subset' := subset_univ _

theorem scaleTest_nonneg {s : ℝ} {ρ : PlaneTest} (hρ : ∀ w, 0 ≤ ρ w) (w : ℂ) :
    0 ≤ scaleTest s ρ w :=
  mul_nonneg (inv_nonneg.2 (sq_nonneg s)) (hρ _)

theorem scaleTest_tsupport {s : ℝ} (hs : 0 < s) {ρ : PlaneTest} {a b : ℝ}
    (hsub : tsupport (ρ : ℂ → ℝ) ⊆ {w : ℂ | ‖w‖ ∈ Ioo a b}) :
    tsupport (scaleTest s ρ : ℂ → ℝ) ⊆ {w : ℂ | ‖w‖ ∈ Ioo (s * a) (s * b)} := by
  have h1 : tsupport (scaleTest s ρ : ℂ → ℝ) ⊆ (fun w : ℂ => s⁻¹ • w) ⁻¹' tsupport (ρ : ℂ → ℝ) := by
    refine (tsupport_smul_subset_right (fun _ : ℂ => (s ^ 2)⁻¹) (fun w => ρ (s⁻¹ • w))).trans ?_
    have hce : Homeomorph ℂ ℂ := Homeomorph.smulOfNeZero (inv_ne_zero hs.ne')
    change tsupport (ρ ∘ hce) ⊆ hce ⁻¹' tsupport (ρ : ℂ → ℝ)
    rw [tsupport, Function.support_comp_eq_preimage, ← hce.preimage_closure]
    rfl
  intro w hw
  have hmem := hsub (h1 hw)
  simp only [mem_setOf_eq, mem_Ioo, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)] at hmem ⊢
  constructor
  · exact (lt_inv_mul_iff₀' hs).1 hmem.1
  · exact (inv_mul_lt_iff₀' hs).1 hmem.2

theorem scaleTest_integral {s : ℝ} (hs : 0 < s) (ρ : PlaneTest) :
    ∫ w, scaleTest s ρ w = ∫ u, ρ u := by
  change ∫ w : ℂ, (s ^ 2)⁻¹ * ρ (s⁻¹ • w) = ∫ u, ρ u
  rw [integral_const_mul]
  have hchg := MeasureTheory.Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure ℂ))
    (f := (ρ : ℂ → ℝ)) (inv_nonneg.2 hs.le)
  -- On `ℂ ≅ ℝ²`, `finrank ℝ ℂ = 2`, so `∫ w, ρ (s⁻¹ • w) = |s⁻¹|^{-2} ∫ u, ρ u = s^2 ∫ u, ρ u`!
  have hvol : ∫ w : ℂ, ρ (s⁻¹ • w) = s ^ 2 * ∫ u, ρ u := by
    rw [MeasureTheory.integral_comp_smul (f := (ρ : ℂ → ℝ)) (s⁻¹)]
    simp only [Complex.finrank_real_complex, Real.abs_inv, abs_of_pos hs, inv_pow, inv_inv, smul_eq_mul]
  rw [hvol, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hs.ne'), one_mul]

theorem scaleTest_weighted_sq {s : ℝ} (hs : 0 < s) (ρ : PlaneTest) :
    ∫ w, (scaleTest s ρ w * ‖w‖) ^ 2 = ∫ u, (ρ u * ‖u‖) ^ 2 := by
  have hfun : (fun w : ℂ => (scaleTest s ρ w * ‖w‖) ^ 2) =
      fun w => (s ^ 2)⁻¹ * ((ρ (s⁻¹ • w) * ‖s⁻¹ • w‖) ^ 2) := by
    funext w
    change ((s ^ 2)⁻¹ * ρ (s⁻¹ • w) * ‖w‖) ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
    field_simp [hs.ne']
  rw [hfun, integral_const_mul, MeasureTheory.integral_comp_smul (f := fun u : ℂ => (ρ u * ‖u‖) ^ 2) (s⁻¹)]
  simp only [Complex.finrank_real_complex, Real.abs_inv, abs_of_pos hs, inv_pow, inv_inv, smul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hs.ne'), one_mul]

/-- Existence of an annular probability test in `Ioo R_in R_out` with `R_in > M` and
weighted squared norm `≤ annulusC0 / n` (for the whole-plane outer annulus `p_*`). -/
theorem exists_outer_annulus_test {n : ℕ} (hn : 0 < n) {M : ℝ} (hM : 0 < M) :
    ∃ R_in R_out : ℝ, M < R_in ∧ R_in < R_out ∧ ∃ p : PlaneTest,
      tsupport (p : ℂ → ℝ) ⊆ {w : ℂ | ‖w‖ ∈ Ioo R_in R_out} ∧
      (∀ w, 0 ≤ p w) ∧ (∫ w, p w) = 1 ∧
      (∫ w, (p w * ‖w‖) ^ 2) ≤ annulusC0 / (n : ℝ) := by
  obtain ⟨a₁, ha₁, ha₁1, ρ₁, hS₁, h0₁, hM₁, hQ₁⟩ :=
    exists_normalized_annulus_test (U := ⊤) 0 hn one_pos (subset_univ _)
  let s : ℝ := (M + 1) / a₁
  have hs : 0 < s := div_pos (by linarith) ha₁
  refine ⟨s * a₁, s * 1, ?_, by nlinarith, scaleTest s ρ₁, ?_,
    scaleTest_nonneg h0₁, (scaleTest_integral hs ρ₁).trans hM₁,
    (scaleTest_weighted_sq hs ρ₁).trans_le hQ₁⟩
  · dsimp [s]; rw [div_mul_cancel₀ _ ha₁.ne']; linarith
  · have hS₁' : tsupport (ρ₁ : ℂ → ℝ) ⊆ {w : ℂ | ‖w‖ ∈ Ioo a₁ 1} := by
      simpa only [sub_zero] using hS₁
    exact scaleTest_tsupport hs hS₁'

/-! ### Finite-cell convolution tests `ψ_C(w) = ∫_{C} f(x) ρ(w - x) dx` -/

/-- Translation of a plane test `ρ` to center `x`, viewed in `Test U` when `x + tsupport ρ ⊆ U`. -/
def translateTest {U : Window} (ρ : PlaneTest) (x : ℂ)
    (hsub : ∀ w, w - x ∈ tsupport (ρ : ℂ → ℝ) → w ∈ points U) : Test U where
  toFun w := ρ (w - x)
  contDiff' := ρ.contDiff.comp (contDiff_id.sub contDiff_const)
  hasCompactSupport' :=
    ρ.hasCompactSupport.comp_isClosedEmbedding (Homeomorph.subRight x).isClosedEmbedding
  tsupport_subset' := by
    intro w hw
    have h1 : tsupport (fun u : ℂ => ρ (u - x)) = (Homeomorph.subRight x) ⁻¹' tsupport (ρ : ℂ → ℝ) := by
      change tsupport (ρ ∘ Homeomorph.subRight x) = _
      rw [tsupport, Function.support_comp_eq_preimage, ← (Homeomorph.subRight x).preimage_closure]; rfl
    rw [h1] at hw
    exact hsub w hw

/-- Smooth cell convolution `ψ_C w = ∫ x in C, f x * ρ (w - x)` as a genuine `Test U`. -/
def convolveCellTest {U : Window} (f : Test U) (ρ : PlaneTest)
    {C : Set ℂ} (hCm : MeasurableSet C) (hCsub : C ⊆ tsupport (f : ℂ → ℝ))
    {δ : ℝ} (hρsub : tsupport (ρ : ℂ → ℝ) ⊆ ball (0 : ℂ) δ)
    (hUsub : ∀ x ∈ tsupport (f : ℂ → ℝ), ∀ y ∈ ball (0 : ℂ) δ, x + y ∈ points U) : Test U where
  toFun w := ∫ x in C, f x * ρ (w - x)
  contDiff' := by
    have hfun : (fun w : ℂ => ∫ x in C, f x * ρ (w - x)) =
        (C.indicator (f : ℂ → ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ρ : ℂ → ℝ) := by
      funext w
      rw [convolution_def, ← integral_indicator hCm]
      congr 1; funext x
      by_cases hx : x ∈ C <;> simp [hx]
    rw [hfun]
    have hloc : LocallyIntegrable (C.indicator (f : ℂ → ℝ)) :=
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).indicator hCm |>.locallyIntegrable
    exact ρ.hasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ) hloc ρ.contDiff
  hasCompactSupport' := by
    have hfun : (fun w : ℂ => ∫ x in C, f x * ρ (w - x)) =
        (C.indicator (f : ℂ → ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ρ : ℂ → ℝ) := by
      funext w
      rw [convolution_def, ← integral_indicator hCm]
      congr 1; funext x
      by_cases hx : x ∈ C <;> simp [hx]
    rw [hfun]
    have hcf : HasCompactSupport (C.indicator (f : ℂ → ℝ)) :=
      HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport.isCompact
        ((Function.support_indicator_subset _ _).trans (subset_tsupport _))
    exact hcf.convolution (ContinuousLinearMap.lsmul ℝ ℝ) ρ.hasCompactSupport
  tsupport_subset' := by
    have hfun : (fun w : ℂ => ∫ x in C, f x * ρ (w - x)) =
        (C.indicator (f : ℂ → ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ρ : ℂ → ℝ) := by
      funext w
      rw [convolution_def, ← integral_indicator hCm]
      congr 1; funext x
      by_cases hx : x ∈ C <;> simp [hx]
    rw [hfun]
    have hsupp : Function.support ((C.indicator (f : ℂ → ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ρ : ℂ → ℝ)) ⊆
        tsupport (f : ℂ → ℝ) + tsupport (ρ : ℂ → ℝ) := by
      refine (support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ)).trans ?_
      exact add_subset_add ((Function.support_indicator_subset _ _).trans (subset_tsupport _))
        (subset_tsupport _)
    have hcomp_add : IsCompact (tsupport (f : ℂ → ℝ) + tsupport (ρ : ℂ → ℝ)) :=
      f.hasCompactSupport.isCompact.add ρ.hasCompactSupport.isCompact
    refine (closure_minimal hsupp hcomp_add.isClosed).trans ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact hUsub x hx y (hρsub hy)

theorem convolveCellTest_apply {U : Window} (f : Test U) (ρ : PlaneTest)
    {C : Set ℂ} (hCm : MeasurableSet C) (hCsub : C ⊆ tsupport (f : ℂ → ℝ))
    {δ : ℝ} (hρsub : tsupport (ρ : ℂ → ℝ) ⊆ ball (0 : ℂ) δ)
    (hUsub : ∀ x ∈ tsupport (f : ℂ → ℝ), ∀ y ∈ ball (0 : ℂ) δ, x + y ∈ points U) (w : ℂ) :
    convolveCellTest f ρ hCm hCsub hρsub hUsub w = ∫ x in C, f x * ρ (w - x) := rfl

theorem convolveCellTest_mass {U : Window} (f : Test U) (ρ : PlaneTest) (hρM : ∫ u, ρ u = 1)
    {C : Set ℂ} (hCm : MeasurableSet C) (hCsub : C ⊆ tsupport (f : ℂ → ℝ))
    {δ : ℝ} (hρsub : tsupport (ρ : ℂ → ℝ) ⊆ ball (0 : ℂ) δ)
    (hUsub : ∀ x ∈ tsupport (f : ℂ → ℝ), ∀ y ∈ ball (0 : ℂ) δ, x + y ∈ points U) :
    mass (convolveCellTest f ρ hCm hCsub hρsub hUsub) = ∫ x in C, f x := by
  unfold mass
  have hfun : (convolveCellTest f ρ hCm hCsub hρsub hUsub : ℂ → ℝ) =
      (C.indicator (f : ℂ → ℝ)) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ρ : ℂ → ℝ) := by
    funext w; rw [convolveCellTest_apply, convolution_def, ← integral_indicator hCm]
    congr 1; funext x; by_cases hx : x ∈ C <;> simp [hx]
  rw [hfun, integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
    ((f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport).indicator hCm)
    (ρ.continuous.integrable_of_hasCompactSupport ρ.hasCompactSupport)]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, hρM, mul_one, integral_indicator hCm]

/-- Full convolution `f * ρ : Test U` (the special case `C = tsupport f`). -/
def convolveFullTest {U : Window} (f : Test U) (ρ : PlaneTest)
    {δ : ℝ} (hρsub : tsupport (ρ : ℂ → ℝ) ⊆ ball (0 : ℂ) δ)
    (hUsub : ∀ x ∈ tsupport (f : ℂ → ℝ), ∀ y ∈ ball (0 : ℂ) δ, x + y ∈ points U) : Test U :=
  convolveCellTest f ρ (isClosed_tsupport _).measurableSet subset_rfl hρsub hUsub

theorem convolveFullTest_eq_swap {U : Window} (f : Test U) (ρ : PlaneTest)
    {δ : ℝ} (hρsub : tsupport (ρ : ℂ → ℝ) ⊆ ball (0 : ℂ) δ)
    (hUsub : ∀ x ∈ tsupport (f : ℂ → ℝ), ∀ y ∈ ball (0 : ℂ) δ, x + y ∈ points U) (w : ℂ) :
    convolveFullTest f ρ hρsub hUsub w = ∫ y, f (w - y) * ρ y := by
  rw [convolveFullTest, convolveCellTest_apply,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]]
  have hconv : (∫ x, f x * ρ (w - x)) =
      ((f : ℂ → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ρ : ℂ → ℝ)) w := by
    rw [convolution_def]; rfl
  rw [hconv, convolution_eq_swap]
  rfl

/-- Partition sum identity: if `{C j | j ∈ F}` is a pairwise disjoint finite Borel partition
of `tsupport f`, then `∑ j ∈ F, convolveCellTest f ρ (C j) = convolveFullTest f ρ`. -/
theorem sum_convolveCellTest_eq_full {U : Window} (f : Test U) (ρ : PlaneTest)
    {δ : ℝ} (hρsub : tsupport (ρ : ℂ → ℝ) ⊆ ball (0 : ℂ) δ)
    (hUsub : ∀ x ∈ tsupport (f : ℂ → ℝ), ∀ y ∈ ball (0 : ℂ) δ, x + y ∈ points U)
    {F : Finset ℕ} {C : ℕ → Set ℂ}
    (hCm : ∀ j ∈ F, MeasurableSet (C j))
    (hCsub : ∀ j ∈ F, C j ⊆ tsupport (f : ℂ → ℝ))
    (hDisj : PairwiseDisjoint (F : Set ℕ) C)
    (hUnion : ⋃ j ∈ F, C j = tsupport (f : ℂ → ℝ)) :
    (∑ j ∈ F.attach, convolveCellTest f ρ (hCm j.1 j.2) (hCsub j.1 j.2) hρsub hUsub) =
      convolveFullTest f ρ hρsub hUsub := by
  ext w
  have hsum_apply : ∀ (s : Finset {j // j ∈ F}) (φ : {j // j ∈ F} → Test U),
      (∑ j ∈ s, φ j) w = ∑ j ∈ s, φ j w := by
    intro s φ
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change (φ a) w + (∑ j ∈ s, φ j) w = _
      rw [ih]
  rw [hsum_apply]
  simp_rw [convolveCellTest_apply]
  rw [convolveFullTest, convolveCellTest_apply, ← hUnion]
  have hint : ∀ j ∈ F, IntegrableOn (fun x => f x * ρ (w - x)) (C j) := fun j _ =>
    ((f.continuous.mul (ρ.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      f.hasCompactSupport.mul_right).integrableOn
  rw [← integral_biUnion_finset F hCm hDisj hint]
  exact Finset.sum_attach F (fun j => ∫ x in C j, f x * ρ (w - x))

/-- **Deterministic smooth convolution convergence for every actual distribution `g : Fld U`!**
If `ρ_n` are smooth probability densities with `tsupport (ρ_n) ⊆ ball 0 (r_n)` and `r_n → 0`,
then `g (f * ρ_n) → g f` as `n → ∞` for EVERY `g : Fld U`. -/
theorem tendsto_convolveFull_eval {U : Window} (f : Test U)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hU₀ : ∀ x ∈ tsupport (f : ℂ → ℝ), ∀ y ∈ closedBall (0 : ℂ) δ₀, x + y ∈ points U)
    (ρ : ℕ → PlaneTest) (hρ0 : ∀ n w, 0 ≤ ρ n w) (hρM : ∀ n, ∫ w, ρ n w = 1)
    (r : ℕ → ℝ) (hr_le : ∀ n, r n ≤ δ₀) (hr_lim : Tendsto r atTop (𝓝 0))
    (hρsub : ∀ n, tsupport (ρ n : ℂ → ℝ) ⊆ ball (0 : ℂ) (r n)) (g : Fld U) :
    Tendsto (fun n => g (convolveFullTest f (ρ n) (hρsub n)
      (fun x hx y hy => hU₀ x hx y (closedBall_subset_closedBall (hr_le n) (ball_subset_closedBall hy)))))
      atTop (𝓝 (g f)) := by
  let K_set : Set ℂ := tsupport (f : ℂ → ℝ) + closedBall (0 : ℂ) δ₀
  have hK_comp : IsCompact K_set := f.hasCompactSupport.isCompact.add (isCompact_closedBall 0 δ₀)
  let K : Compacts ℂ := ⟨K_set, hK_comp⟩
  have hKU : (K : Set ℂ) ⊆ points U := by
    rintro _ ⟨x, hx, y, hy, rfl⟩; exact hU₀ x hx y hy
  have hfK : tsupport (f : ℂ → ℝ) ⊆ K := fun x hx =>
    ⟨x, hx, 0, mem_closedBall_self hδ₀.le, add_zero x⟩
  let hUsub : ∀ n, ∀ x ∈ tsupport (f : ℂ → ℝ), ∀ y ∈ ball (0 : ℂ) (r n), x + y ∈ points U :=
    fun n x hx y hy => hU₀ x hx y (closedBall_subset_closedBall (hr_le n) (ball_subset_closedBall hy))
  have hconvK : ∀ n, tsupport (convolveFullTest f (ρ n) (hρsub n) (hUsub n) : ℂ → ℝ) ⊆ K := by
    intro n
    have hfun : (convolveFullTest f (ρ n) (hρsub n) (hUsub n) : ℂ → ℝ) =
        (f : ℂ → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ρ n : ℂ → ℝ) := by
      funext w
      rw [convolveFullTest, convolveCellTest_apply,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          rw [image_eq_zero_of_notMem_tsupport hx, zero_mul], convolution_def]
      rfl
    rw [hfun]
    have hsupp : Function.support ((f : ℂ → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (ρ n : ℂ → ℝ)) ⊆ K := by
      refine (support_convolution_subset (L := ContinuousLinearMap.lsmul ℝ ℝ)).trans ?_
      exact add_subset_add (subset_tsupport _)
        ((subset_tsupport _).trans ((hρsub n).trans (ball_subset_closedBall.trans (closedBall_subset_closedBall (hr_le n)))))
    exact closure_minimal hsupp hK_comp.isClosed
  let φ_K : ℕ → 𝓓^{⊤}_{K}(ℂ, ℝ) := fun n =>
    ⟨convolveFullTest f (ρ n) (hρsub n) (hUsub n),
      (convolveFullTest f (ρ n) (hρsub n) (hUsub n)).contDiff, hconvK n⟩
  let ψ_K : 𝓓^{⊤}_{K}(ℂ, ℝ) := ⟨f, f.contDiff, hfK⟩
  have hof_φ : ∀ n, TestFunction.ofSupportedIn hKU (φ_K n) = convolveFullTest f (ρ n) (hρsub n) (hUsub n) :=
    fun n => by ext z; rfl
  have hof_ψ : TestFunction.ofSupportedIn hKU ψ_K = f := by ext z; rfl
  simp_rw [← hof_φ]
  rw [← hof_ψ]
  refine tendsto_pairing_of_uniform_jets hKU g fun m ε hε => ?_
  -- `iteratedFDeriv ℝ m f` is continuous with compact support, hence uniformly continuous!
  have hJ_cont : Continuous (iteratedFDeriv ℝ m (f : ℂ → ℝ)) :=
    (f.contDiff.iteratedFDeriv_right (m := 0) (by simp)).continuous
  have hJ_uc : UniformContinuous (iteratedFDeriv ℝ m (f : ℂ → ℝ)) :=
    (f.hasCompactSupport.iteratedFDeriv m).uniformContinuous_of_continuous hJ_cont
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuous_iff.1 hJ_uc ε hε
  filter_upwards [hr_lim.eventually (Iio_mem_nhds hη)] with n hrn z _
  -- Rewrite `convolveFullTest` as an integral over the finite measure `ν := volume.withDensity (ofReal ∘ ρ n)`.
  let ν : Measure ℂ := volume.withDensity (fun y => ENNReal.ofReal (ρ n y))
  have hν_univ : ν univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal
        ((ρ n).continuous.integrable_of_hasCompactSupport (ρ n).hasCompactSupport)
        (Eventually.of_forall (hρ0 n)), hρM n, ENNReal.ofReal_one]
  haveI : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hconv_ν : (φ_K n : ℂ → ℝ) = fun w => ∫ y, f (w - y) ∂ν := by
    funext w
    change convolveFullTest f (ρ n) (hρsub n) (hUsub n) w = _
    rw [convolveFullTest_eq_swap, integral_withDensity_eq_integral_toReal_smul
      (ENNReal.measurable_ofReal.comp (ρ n).continuous.measurable)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    congr 1; funext y
    rw [ENNReal.toReal_ofReal (hρ0 n y), smul_eq_mul, mul_comm]
  have hjet := convolution_jet ν continuous_id f.contDiff f.hasCompactSupport m z
  simp only [id_eq] at hjet
  rw [dist_eq_norm, hconv_ν, hjet]
  have hconst : iteratedFDeriv ℝ m (f : ℂ → ℝ) z = ∫ _ : ℂ, iteratedFDeriv ℝ m (f : ℂ → ℝ) z ∂ν := by
    rw [integral_const, probReal_univ, one_smul]
  have hInt1 : Integrable (fun y : ℂ => iteratedFDeriv ℝ m (f : ℂ → ℝ) (z - y)) ν := by
    have hbdd : ∃ M : ℝ, ∀ u, ‖iteratedFDeriv ℝ m (f : ℂ → ℝ) u‖ ≤ M :=
      hJ_cont.bounded_above_of_compact_support (f.hasCompactSupport.iteratedFDeriv m)
    obtain ⟨M, hM⟩ := hbdd
    exact Integrable.of_bound (hJ_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable M
      (ae_of_all _ fun y => hM (z - y))
  rw [hconst, ← integral_sub hInt1 (integrable_const _)]
  have hsupp_ν : ∀ᵐ y ∂ν, y ∈ tsupport (ρ n : ℂ → ℝ) := by
    rw [ae_iff, withDensity_apply _ (isClosed_tsupport _).isOpen_compl.measurableSet]
    refine setLIntegral_eq_zero (isClosed_tsupport _).isOpen_compl.measurableSet ?_
    intro y hy
    rw [image_eq_zero_of_notMem_tsupport hy, ENNReal.ofReal_zero]
  have hbound_ae : ∀ᵐ y ∂ν, ‖iteratedFDeriv ℝ m (f : ℂ → ℝ) (z - y) - iteratedFDeriv ℝ m (f : ℂ → ℝ) z‖ ≤ ε := by
    filter_upwards [hsupp_ν] with y hy
    have hyb : ‖y‖ < r n := by simpa [mem_ball, dist_zero_right] using hρsub n hy
    have hdist : dist (z - y) z < η := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
      exact hyb.trans hrn
    exact (hη_uc hdist).le
  calc ‖∫ y, (iteratedFDeriv ℝ m (f : ℂ → ℝ) (z - y) - iteratedFDeriv ℝ m (f : ℂ → ℝ) z) ∂ν‖
      ≤ ∫ y, ‖iteratedFDeriv ℝ m (f : ℂ → ℝ) (z - y) - iteratedFDeriv ℝ m (f : ℂ → ℝ) z‖ ∂ν :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _ : ℂ, ε ∂ν := integral_mono_ae (hInt1.sub (integrable_const _)).norm (integrable_const ε) hbound_ae
    _ = ε := by rw [integral_const, probReal_univ, one_smul]

/-! ### Deterministic Hilbert duality bounds on `greenCov` for cell convolutions -/

/-- **Proper-domain cell convolution covariance bound.**
If `K ⊆ points U` crosses every circle `sphere x s` (`s ∈ Ioo a δ`) for every `x ∈ C`, then
`greenCov (points U \ K) ψ_C ψ_C ≤ (∫ x in C, |f x|)^2 * ((2π)^3 * ∫ w, (ρ w * ‖w‖)^2)`. -/
theorem greenCov_convolveCell_le {U : Window} (hG : Greenian U) {K : Set ℂ} (hK : IsClosed K)
    (f : Test U) (ρ : PlaneTest)
    {C : Set ℂ} (hCm : MeasurableSet C) (hCsub : C ⊆ tsupport (f : ℂ → ℝ))
    {a δ : ℝ} (ha : 0 < a)
    (hρann : tsupport (ρ : ℂ → ℝ) ⊆ {w : ℂ | ‖w‖ ∈ Ioo a δ})
    (hUsub : ∀ x ∈ tsupport (f : ℂ → ℝ), ∀ y ∈ ball (0 : ℂ) δ, x + y ∈ points U)
    (hcross : ∀ x ∈ C, ∀ s ∈ Ioo a δ, ∃ w ∈ sphere x s, w ∈ K) :
    let hρb : tsupport (ρ : ℂ → ℝ) ⊆ ball (0 : ℂ) δ := fun w hw => by
      simpa [mem_ball, dist_zero_right] using (hρann hw).2
    let ψ := convolveCellTest f ρ hCm hCsub hρb hUsub
    greenCov (points U \ K) ψ ψ ≤
      (∫ x in C, |f x|) ^ 2 * ((2 * π) ^ 3 * ∫ w, (ρ w * ‖w‖) ^ 2) := by
  intro hρb ψ
  let A : Window := ⟨points U \ K, U.isOpen.sdiff hK⟩
  have hAU : A ≤ U := sdiff_subset
  let M : ℝ := (2 * π) ^ 3 * ∫ w, (ρ w * ‖w‖) ^ 2
  have hM : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  let L : ℝ := ∫ x in C, |f x|
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  change zeroGFFTestCov A ψ ψ ≤ L ^ 2 * M
  rw [ambient_cov_eq_inner hG.2 hAU, real_inner_self_eq_norm_sq]
  by_cases hp : ∃ u ∈ zeroSpace A, 0 < dirichletEnergyOn A u
  · have hbound : ∀ u ∈ zeroSpace A, ⟪ambientRiesz A ψ, gradFeat A u⟫ ≤ (L * Real.sqrt M) * ‖gradFeat A u‖ := by
      intro u hu
      rw [inner_ambientRiesz_gradFeat hG.2 hAU hp ψ hu]
      -- Swap `∫ w, u w * (∫ x in C, f x * ρ (w - x))` via Fubini!
      have hfub_int : Integrable (Function.uncurry fun w x : ℂ => u w * (C.indicator (f : ℂ → ℝ) x * ρ (w - x)))
          (volume.prod volume) := by
        have hcomp_prod : HasCompactSupport (Function.uncurry fun w x : ℂ => u w * (C.indicator (f : ℂ → ℝ) x * ρ (w - x))) :=
          HasCompactSupport.of_support_subset_isCompact (hu.2.1.isCompact.prod f.hasCompactSupport.isCompact) fun p hp => by
            refine ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩
            · intro h0; exact hp (by simp [h0])
            · intro h0; exact hp (by simp [Set.indicator_apply, h0])
        have hcont_m : AEStronglyMeasurable (Function.uncurry fun w x : ℂ => u w * (C.indicator (f : ℂ → ℝ) x * ρ (w - x)))
            (volume.prod volume) :=
          ((hu.1.continuous.comp continuous_fst).mul
            (((f.continuous.measurable.indicator hCm).comp measurable_snd).aestronglyMeasurable.mul
              (ρ.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable))
        -- Uniformly bounded on compact support:
        obtain ⟨Mu, hMu⟩ := hu.1.continuous.bounded_above_of_compact_support hu.2.1
        obtain ⟨Mf, hMf⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
        obtain ⟨Mρ, hMρ⟩ := ρ.continuous.bounded_above_of_compact_support ρ.hasCompactSupport
        have hKprod : IsCompact (tsupport u ×ˢ tsupport (f : ℂ → ℝ)) :=
          hu.2.1.isCompact.prod f.hasCompactSupport.isCompact
        refine (integrableOn_const (hs := hKprod.measure_lt_top.ne) (C := Mu * (Mf * Mρ))).mono' hcont_m ?_ |> fun hi => ?_
        · refine ae_restrict_of_forall_mem hKprod.isClosed.measurableSet fun p _ => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hf1 : |C.indicator (f : ℂ → ℝ) p.2| ≤ Mf := by
            by_cases hx : p.2 ∈ C
            · rw [indicator_of_mem hx]; exact hMf p.2
            · rw [indicator_of_notMem hx, abs_zero]; exact (abs_nonneg _).trans (hMf 0)
          exact mul_le_mul (hMu p.1) (mul_le_mul hf1 (hMρ _) (abs_nonneg _) ((abs_nonneg _).trans (hMf 0)))
            (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans (hMu 0))
        · exact (integrableOn_iff_integrable_of_support_subset fun p hp => by
            refine ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩
            · intro h0; exact hp (by simp [h0])
            · intro h0; exact hp (by simp [Set.indicator_apply, h0])).1 hi
      have hswap : ∫ w, u w * ψ w = ∫ x in C, f x * ∫ w, u w * ρ (w - x) := by
        have h1 : (fun w => u w * ψ w) = fun w => ∫ x, u w * (C.indicator (f : ℂ → ℝ) x * ρ (w - x)) := by
          funext w
          rw [convolveCellTest_apply, ← integral_indicator hCm, ← integral_const_mul]
          congr 1; funext x; by_cases hx : x ∈ C <;> simp [hx]
        rw [h1, integral_integral_swap hfub_int, ← integral_indicator hCm]
        congr 1; funext x
        by_cases hx : x ∈ C
        · simp only [indicator_of_mem hx, ← integral_const_mul]
          congr 1; funext w; ring
        · simp [indicator_of_notMem hx]
      rw [hswap]
      -- Bound `|∫ w, u w * ρ (w - x)| ≤ √M * ‖gradFeat A u‖` for every `x ∈ C` via `ambient_cov_le_annulus`!
      have hpt : ∀ x ∈ C, |f x * ∫ w, u w * ρ (w - x)| ≤ |f x| * (Real.sqrt M * ‖gradFeat A u‖) := by
        intro x hx
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        let ρx : Test U := translateTest ρ x fun w hw => by
          have : w = x + (w - x) := (add_sub_cancel x w).symm
          rw [this]; exact hUsub x (hCsub hx) (w - x) (hρb hw)
        have hρx_ann : tsupport (ρx : ℂ → ℝ) ⊆ {w : ℂ | ‖w - x‖ ∈ Ioo a δ} := by
          intro w hw
          have h1 : tsupport (fun u : ℂ => ρ (u - x)) = (Homeomorph.subRight x) ⁻¹' tsupport (ρ : ℂ → ℝ) := by
            change tsupport (ρ ∘ Homeomorph.subRight x) = _
            rw [tsupport, Function.support_comp_eq_preimage, ← (Homeomorph.subRight x).preimage_closure]; rfl
          exact hρann (h1 ▸ hw)
        have hcovx := ambient_cov_le_annulus hG.2 hAU ρx ha hρx_ann
          (fun s hs => by obtain ⟨w, hwS, hwK⟩ := hcross x hx s hs; exact ⟨w, hwS, fun h => h.2 hwK⟩)
        have hcov_eq : ∫ w, (ρx w * ‖w - x‖) ^ 2 = ∫ w, (ρ w * ‖w‖) ^ 2 := by
          change ∫ w, (ρ (w - x) * ‖w - x‖) ^ 2 = _
          exact integral_sub_right_eq_self (fun w => (ρ w * ‖w‖) ^ 2) x
        rw [hcov_eq] at hcovx
        have hnorm_rx : ‖ambientRiesz A ρx‖ ≤ Real.sqrt M := by
          have hsq : ‖ambientRiesz A ρx‖ ^ 2 ≤ M := by
            rw [← real_inner_self_eq_norm_sq, ← ambient_cov_eq_inner hG.2 hAU]
            exact hcovx
          exact Real.le_sqrt_of_sq_le hsq
        have hinner : ∫ w, u w * ρ (w - x) = ⟪ambientRiesz A ρx, gradFeat A u⟫ :=
          (inner_ambientRiesz_gradFeat hG.2 hAU hp ρx hu).symm
        rw [hinner]
        exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm_rx (norm_nonneg _))
      have hint_abs : IntegrableOn (fun x => |f x| * (Real.sqrt M * ‖gradFeat A u‖)) C :=
        ((f.continuous.abs.integrable_of_hasCompactSupport f.hasCompactSupport.abs).mul_const _).integrableOn
      have hint_lhs : IntegrableOn (fun x => f x * ∫ w, u w * ρ (w - x)) C := by
        have hmeas : AEStronglyMeasurable (fun x => f x * ∫ w, u w * ρ (w - x)) (volume.restrict C) :=
          f.continuous.aestronglyMeasurable.mul
            ((hu.1.continuous.comp continuous_snd).mul
              (ρ.continuous.comp (continuous_snd.sub continuous_fst))).aestronglyMeasurable.integral_prod_right'
        refine hint_abs.mono' hmeas (ae_restrict_of_forall_mem hCm fun x hx => ?_)
        simpa [Real.norm_eq_abs] using hpt x hx
      calc ∫ x in C, f x * ∫ w, u w * ρ (w - x)
          ≤ |∫ x in C, f x * ∫ w, u w * ρ (w - x)| := le_abs_self _
        _ ≤ ∫ x in C, |f x * ∫ w, u w * ρ (w - x)| := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm _
        _ ≤ ∫ x in C, |f x| * (Real.sqrt M * ‖gradFeat A u‖) :=
            integral_mono_ae hint_lhs.norm hint_abs (ae_restrict_of_forall_mem hCm hpt)
        _ = (L * Real.sqrt M) * ‖gradFeat A u‖ := by rw [integral_mul_const, mul_assoc]
    have hself : ⟪ambientRiesz A ψ, ambientRiesz A ψ⟫ ≤ (L * Real.sqrt M) * ‖ambientRiesz A ψ‖ := by
      have hv : ambientRiesz A ψ ∈ closure (Submodule.span ℝ (gradFeat A '' zeroSpace A) : Set (GradSpace A)) := by
        rw [← Submodule.topologicalClosure_coe]; exact ambientRiesz_mem A ψ
      refine closure_minimal ?_ (isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)) hv
      intro w hw
      obtain ⟨u, hu, rfl⟩ := mem_image_of_mem_span (isDNSpace_zeroSpace A) hw
      exact hbound u hu
    rw [real_inner_self_eq_norm_sq] at hself
    have hn : ‖ambientRiesz A ψ‖ ≤ L * Real.sqrt M := by
      by_contra h
      have hpos : 0 < ‖ambientRiesz A ψ‖ := (mul_nonneg hL (Real.sqrt_nonneg M)).trans_lt (lt_of_not_ge h)
      nlinarith [mul_pos (sub_pos.2 (lt_of_not_ge h)) hpos]
    calc ‖ambientRiesz A ψ‖ ^ 2 ≤ (L * Real.sqrt M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
      _ = L ^ 2 * M := by rw [mul_pow, Real.sq_sqrt hM]
  · rw [eq_zero_of_mem_gradClosure_of_nopos (isDNSpace_zeroSpace A) hp (ambientRiesz_mem A ψ),
      norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (sq_nonneg _) hM

/-- **Whole-plane annular covariance bound on `e.outside t`.**
For any generated ray `e` and `φ : PlaneTest` supported in `Ioo a b` around `x` crossed by
`e.trace t`, `greenCov (e.outside t) φ φ ≤ (2π)^3 * ∫ w, (φ w * ‖w - x‖)^2`. -/
theorem plane_greenCov_annulus_le {e : PlaneRay} (he : e.generated) (t : ℝ) (φ : PlaneTest)
    {x : ℂ} {a b : ℝ} (ha : 0 < a)
    (hφ : tsupport (φ : ℂ → ℝ) ⊆ {w : ℂ | ‖w - x‖ ∈ Ioo a b})
    (hcross : ∀ s ∈ Ioo a b, ∃ w ∈ sphere x s, w ∈ e.trace t) :
    greenCov (e.outside t) φ φ ≤ (2 * π) ^ 3 * ∫ w, (φ w * ‖w - x‖) ^ 2 := by
  let D : Set ℂ := e.outside t
  have hD_open : IsOpen D := (isClosed_trace e t (he t).1 (he t).2.2.1).isOpen_compl
  let C : ℝ := (2 * π) ^ 3 * ∫ w, (φ w * ‖w - x‖) ^ 2
  have hC : 0 ≤ C := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  rw [plane_greenCov_inner he t φ φ, real_inner_self_eq_norm_sq]
  have hp_pos := plane_positive_admissible he t φ
  have hp_neg := plane_negative_admissible he t φ
  have hbound : ∀ u ∈ zeroSpace D, ⟪covVec D φ, gradFeat D u⟫ ≤ Real.sqrt C * ‖gradFeat D u‖ := by
    intro u hu
    -- `⟪covVec D φ, gradFeat D u⟫ = ∫ w, u w * φ w`!
    have hinner : ⟪covVec D φ, gradFeat D u⟫ = ∫ w, u w * φ w := by
      unfold covVec
      rw [inner_sub_left,
        inner_rieszVec_gradFeat (isDNSpace_zeroSpace D) hp_pos hu,
        inner_rieszVec_gradFeat (isDNSpace_zeroSpace D) hp_neg hu]
      have hpos_int : ∫ w, u w ∂testMeasPos (φ : ℂ → ℝ) = ∫ w, u w * max (φ w) 0 := by
        unfold testMeasPos
        rw [integral_withDensity_eq_integral_toReal_smul
          (ENNReal.measurable_ofReal.comp φ.continuous.measurable)
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        congr 1; funext w; rw [ENNReal.toReal_ofReal_eq_max, smul_eq_mul, mul_comm]
      have hneg_int : ∫ w, u w ∂testMeasNeg (φ : ℂ → ℝ) = ∫ w, u w * max (-φ w) 0 := by
        unfold testMeasNeg
        rw [integral_withDensity_eq_integral_toReal_smul
          (ENNReal.measurable_ofReal.comp φ.continuous.neg.measurable)
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        congr 1; funext w; rw [ENNReal.toReal_ofReal_eq_max, smul_eq_mul, mul_comm]
      rw [hpos_int, hneg_int, ← integral_sub
        ((hu.1.continuous.mul (φ.continuous.max continuous_const)).integrable_of_hasCompactSupport
          hu.2.1.mul_right)
        ((hu.1.continuous.mul (φ.continuous.neg.max continuous_const)).integrable_of_hasCompactSupport
          hu.2.1.mul_right)]
      congr 1; funext w
      rcases le_total 0 (φ w) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
      · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
    rw [hinner]
    have h0 : ∀ s ∈ Ioo a b, ∃ w ∈ sphere x s, u w = 0 := fun s hs => by
      obtain ⟨w, hwS, hwT⟩ := hcross s hs
      exact ⟨w, hwS, image_eq_zero_of_notMem_tsupport fun h => (hu.2.2 h) hwT⟩
    have hsq := annulus_pairing_sq φ φ.continuous φ.hasCompactSupport (hu.1.of_le (by simp)) hu.2.1 ha hφ h0
    have hnorm : ‖gradFeat D u‖ ^ 2 = dirichletEnergyOn D u :=
      norm_gradFeat_sq ((isDNSpace_zeroSpace D).smooth u hu) ((isDNSpace_zeroSpace D).energy u hu)
    have he_u : ∫ w, ‖fderiv ℝ u w‖ ^ 2 = 2 * π * dirichletEnergyOn D u := by
      rw [N26_1.energy_eq_of_tsupport_subset hu.2.2, ← mul_assoc,
        mul_inv_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0), one_mul]
    rw [he_u] at hsq
    have hsq' : (∫ w, u w * φ w) ^ 2 ≤ (Real.sqrt C * ‖gradFeat D u‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC, hnorm]
      dsimp [C]; linarith
    exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (by positivity)).1 (by rwa [sq_abs]))
  have hmem : covVec D φ ∈ gradClosure D (zeroSpace D) :=
    Submodule.sub_mem _ (rieszVec_mem _ hp_pos) (rieszVec_mem _ hp_neg)
  have hself : ⟪covVec D φ, covVec D φ⟫ ≤ Real.sqrt C * ‖covVec D φ‖ := by
    have hv : covVec D φ ∈ closure (Submodule.span ℝ (gradFeat D '' zeroSpace D) : Set (GradSpace D)) := by
      rw [← Submodule.topologicalClosure_coe]; exact hmem
    refine closure_minimal ?_ (isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)) hv
    intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image_of_mem_span (isDNSpace_zeroSpace D) hw
    exact hbound u hu
  rw [real_inner_self_eq_norm_sq] at hself
  have hn : ‖covVec D φ‖ ≤ Real.sqrt C := by
    by_contra h
    have hpos : 0 < ‖covVec D φ‖ := (Real.sqrt_nonneg C).trans_lt (lt_of_not_ge h)
    nlinarith [mul_pos (sub_pos.2 (lt_of_not_ge h)) hpos]
  exact (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans_eq (Real.sq_sqrt hC)

/-- **Whole-plane cell convolution covariance bound on `e.outside t`.** -/
theorem plane_greenCov_convolveCell_le {e : PlaneRay} (he : e.generated) (t : ℝ)
    (f ρ : PlaneTest) {C : Set ℂ} (hCm : MeasurableSet C) (hCsub : C ⊆ tsupport (f : ℂ → ℝ))
    {a δ : ℝ} (ha : 0 < a)
    (hρann : tsupport (ρ : ℂ → ℝ) ⊆ {w : ℂ | ‖w‖ ∈ Ioo a δ})
    (hcross : ∀ x ∈ C, ∀ s ∈ Ioo a δ, ∃ w ∈ sphere x s, w ∈ e.trace t) :
    let hρb : tsupport (ρ : ℂ → ℝ) ⊆ ball (0 : ℂ) δ := fun w hw => by
      simpa [mem_ball, dist_zero_right] using (hρann hw).2
    let ψ := convolveCellTest f ρ hCm hCsub hρb (fun _ _ _ _ => mem_univ _)
    greenCov (e.outside t) ψ ψ ≤
      (∫ x in C, |f x|) ^ 2 * ((2 * π) ^ 3 * ∫ w, (ρ w * ‖w‖) ^ 2) := by
  intro hρb ψ
  let D : Set ℂ := e.outside t
  let M : ℝ := (2 * π) ^ 3 * ∫ w, (ρ w * ‖w‖) ^ 2
  have hM : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
  let L : ℝ := ∫ x in C, |f x|
  have hL : 0 ≤ L := integral_nonneg fun _ => abs_nonneg _
  rw [plane_greenCov_inner he t ψ ψ, real_inner_self_eq_norm_sq]
  have hp_pos := plane_positive_admissible he t ψ
  have hp_neg := plane_negative_admissible he t ψ
  have hinner_fn : ∀ (χ : PlaneTest) (u : ℂ → ℝ), u ∈ zeroSpace D →
      ⟪covVec D χ, gradFeat D u⟫ = ∫ w, u w * χ w := fun χ u hu => by
    unfold covVec
    rw [inner_sub_left,
      inner_rieszVec_gradFeat (isDNSpace_zeroSpace D) (plane_positive_admissible he t χ) hu,
      inner_rieszVec_gradFeat (isDNSpace_zeroSpace D) (plane_negative_admissible he t χ) hu]
    have hpos_int : ∫ w, u w ∂testMeasPos (χ : ℂ → ℝ) = ∫ w, u w * max (χ w) 0 := by
      unfold testMeasPos
      rw [integral_withDensity_eq_integral_toReal_smul
        (ENNReal.measurable_ofReal.comp χ.continuous.measurable)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext w; rw [ENNReal.toReal_ofReal_eq_max, smul_eq_mul, mul_comm]
    have hneg_int : ∫ w, u w ∂testMeasNeg (χ : ℂ → ℝ) = ∫ w, u w * max (-χ w) 0 := by
      unfold testMeasNeg
      rw [integral_withDensity_eq_integral_toReal_smul
        (ENNReal.measurable_ofReal.comp χ.continuous.neg.measurable)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      congr 1; funext w; rw [ENNReal.toReal_ofReal_eq_max, smul_eq_mul, mul_comm]
    rw [hpos_int, hneg_int, ← integral_sub
      ((hu.1.continuous.mul (χ.continuous.max continuous_const)).integrable_of_hasCompactSupport
        hu.2.1.mul_right)
      ((hu.1.continuous.mul (χ.continuous.neg.max continuous_const)).integrable_of_hasCompactSupport
        hu.2.1.mul_right)]
    congr 1; funext w
    rcases le_total 0 (χ w) with h | h
    · rw [max_eq_left h, max_eq_right (neg_nonpos.2 h)]; ring
    · rw [max_eq_right h, max_eq_left (neg_nonneg.2 h)]; ring
  have hbound : ∀ u ∈ zeroSpace D, ⟪covVec D ψ, gradFeat D u⟫ ≤ (L * Real.sqrt M) * ‖gradFeat D u‖ := by
    intro u hu
    rw [hinner_fn ψ u hu]
    have hfub_int : Integrable (Function.uncurry fun w x : ℂ => u w * (C.indicator (f : ℂ → ℝ) x * ρ (w - x)))
        (volume.prod volume) := by
      have hcont_m : AEStronglyMeasurable (Function.uncurry fun w x : ℂ => u w * (C.indicator (f : ℂ → ℝ) x * ρ (w - x)))
          (volume.prod volume) :=
        ((hu.1.continuous.comp continuous_fst).mul
          (((f.continuous.measurable.indicator hCm).comp measurable_snd).aestronglyMeasurable.mul
            (ρ.continuous.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable))
      obtain ⟨Mu, hMu⟩ := hu.1.continuous.bounded_above_of_compact_support hu.2.1
      obtain ⟨Mf, hMf⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
      obtain ⟨Mρ, hMρ⟩ := ρ.continuous.bounded_above_of_compact_support ρ.hasCompactSupport
      have hKprod : IsCompact (tsupport u ×ˢ tsupport (f : ℂ → ℝ)) :=
        hu.2.1.isCompact.prod f.hasCompactSupport.isCompact
      refine (integrableOn_const (hs := hKprod.measure_lt_top.ne) (C := Mu * (Mf * Mρ))).mono' hcont_m ?_ |> fun hi => ?_
      · refine ae_restrict_of_forall_mem hKprod.isClosed.measurableSet fun p _ => ?_
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have hf1 : |C.indicator (f : ℂ → ℝ) p.2| ≤ Mf := by
          by_cases hx : p.2 ∈ C
          · rw [indicator_of_mem hx]; exact hMf p.2
          · rw [indicator_of_notMem hx, abs_zero]; exact (abs_nonneg _).trans (hMf 0)
        exact mul_le_mul (hMu p.1) (mul_le_mul hf1 (hMρ _) (abs_nonneg _) ((abs_nonneg _).trans (hMf 0)))
          (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans (hMu 0))
      · exact (integrableOn_iff_integrable_of_support_subset fun p hp => by
          refine ⟨subset_tsupport _ ?_, subset_tsupport _ ?_⟩
          · intro h0; exact hp (by simp [h0])
          · intro h0; exact hp (by simp [Set.indicator_apply, h0])).1 hi
    have hswap : ∫ w, u w * ψ w = ∫ x in C, f x * ∫ w, u w * ρ (w - x) := by
      have h1 : (fun w => u w * ψ w) = fun w => ∫ x, u w * (C.indicator (f : ℂ → ℝ) x * ρ (w - x)) := by
        funext w
        rw [convolveCellTest_apply, ← integral_indicator hCm, ← integral_const_mul]
        congr 1; funext x; by_cases hx : x ∈ C <;> simp [hx]
      rw [h1, integral_integral_swap hfub_int, ← integral_indicator hCm]
      congr 1; funext x
      by_cases hx : x ∈ C
      · simp only [indicator_of_mem hx, ← integral_const_mul]; congr 1; funext w; ring
      · simp [indicator_of_notMem hx]
    rw [hswap]
    have hpt : ∀ x ∈ C, |f x * ∫ w, u w * ρ (w - x)| ≤ |f x| * (Real.sqrt M * ‖gradFeat D u‖) := by
      intro x hx
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      let ρx : PlaneTest := translateTest ρ x (fun _ _ => mem_univ _)
      have hρx_ann : tsupport (ρx : ℂ → ℝ) ⊆ {w : ℂ | ‖w - x‖ ∈ Ioo a δ} := by
        intro w hw
        have h1 : tsupport (fun u : ℂ => ρ (u - x)) = (Homeomorph.subRight x) ⁻¹' tsupport (ρ : ℂ → ℝ) := by
          change tsupport (ρ ∘ Homeomorph.subRight x) = _
          rw [tsupport, Function.support_comp_eq_preimage, ← (Homeomorph.subRight x).preimage_closure]; rfl
        exact hρann (h1 ▸ hw)
      have hcovx := plane_greenCov_annulus_le he t ρx ha hρx_ann (hcross x hx)
      have hcov_eq : ∫ w, (ρx w * ‖w - x‖) ^ 2 = ∫ w, (ρ w * ‖w‖) ^ 2 := by
        change ∫ w, (ρ (w - x) * ‖w - x‖) ^ 2 = _
        exact integral_sub_right_eq_self (fun w => (ρ w * ‖w‖) ^ 2) x
      rw [hcov_eq, plane_greenCov_inner he t ρx ρx, real_inner_self_eq_norm_sq] at hcovx
      have hnorm_rx : ‖covVec D ρx‖ ≤ Real.sqrt M := Real.le_sqrt_of_sq_le hcovx
      rw [← hinner_fn ρx u hu]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hnorm_rx (norm_nonneg _))
    have hint_abs : IntegrableOn (fun x => |f x| * (Real.sqrt M * ‖gradFeat D u‖)) C :=
      ((f.continuous.abs.integrable_of_hasCompactSupport f.hasCompactSupport.abs).mul_const _).integrableOn
    have hint_lhs : IntegrableOn (fun x => f x * ∫ w, u w * ρ (w - x)) C := by
      have hmeas : AEStronglyMeasurable (fun x => f x * ∫ w, u w * ρ (w - x)) (volume.restrict C) :=
        f.continuous.aestronglyMeasurable.mul
          ((hu.1.continuous.comp continuous_snd).mul
            (ρ.continuous.comp (continuous_snd.sub continuous_fst))).aestronglyMeasurable.integral_prod_right'
      refine hint_abs.mono' hmeas (ae_restrict_of_forall_mem hCm fun x hx => ?_)
      simpa [Real.norm_eq_abs] using hpt x hx
    calc ∫ x in C, f x * ∫ w, u w * ρ (w - x)
        ≤ |∫ x in C, f x * ∫ w, u w * ρ (w - x)| := le_abs_self _
      _ ≤ ∫ x in C, |f x * ∫ w, u w * ρ (w - x)| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm _
      _ ≤ ∫ x in C, |f x| * (Real.sqrt M * ‖gradFeat D u‖) :=
          integral_mono_ae hint_lhs.norm hint_abs (ae_restrict_of_forall_mem hCm hpt)
      _ = (L * Real.sqrt M) * ‖gradFeat D u‖ := by rw [integral_mul_const, mul_assoc]
  have hmem : covVec D ψ ∈ gradClosure D (zeroSpace D) :=
    Submodule.sub_mem _ (rieszVec_mem _ hp_pos) (rieszVec_mem _ hp_neg)
  have hself : ⟪covVec D ψ, covVec D ψ⟫ ≤ (L * Real.sqrt M) * ‖covVec D ψ‖ := by
    have hv : covVec D ψ ∈ closure (Submodule.span ℝ (gradFeat D '' zeroSpace D) : Set (GradSpace D)) := by
      rw [← Submodule.topologicalClosure_coe]; exact hmem
    refine closure_minimal ?_ (isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)) hv
    intro w hw
    obtain ⟨u, hu, rfl⟩ := mem_image_of_mem_span (isDNSpace_zeroSpace D) hw
    exact hbound u hu
  rw [real_inner_self_eq_norm_sq] at hself
  have hn : ‖covVec D ψ‖ ≤ L * Real.sqrt M := by
    by_contra h
    have hpos : 0 < ‖covVec D ψ‖ := (mul_nonneg hL (Real.sqrt_nonneg M)).trans_lt (lt_of_not_ge h)
    nlinarith [mul_pos (sub_pos.2 (lt_of_not_ge h)) hpos]
  calc ‖covVec D ψ‖ ^ 2 ≤ (L * Real.sqrt M) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
    _ = L ^ 2 * M := by rw [mul_pow, Real.sq_sqrt hM]

/-! ### `L²` and circular-`L²` variance bounds from `GreenGiven` / `ModGreenGiven` -/

/-- Any real-valued `G`-known function (`∀ S, MeasurableSet S → Known P G (m ⁻¹' S)`) agrees
`P`-a.e. with a genuinely `G`-measurable function `m'`. -/
theorem exists_measurable_of_known_real {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {G : MeasurableSpace Ω} {m : Ω → ℝ}
    (hm_known : ∀ S : Set ℝ, MeasurableSet S → Known P G (m ⁻¹' S)) :
    ∃ m' : Ω → ℝ, Measurable[G] m' ∧ m =ᵐ[P] m' := by
  -- For each `n : ℕ` and `k : ℤ`, pick `E n k` `G`-measurable agreeing a.e. with `{ω | (k : ℝ) / 2^n ≤ m ω ∧ m ω < (k + 1 : ℝ) / 2^n}`.
  have hex : ∀ (n : ℕ) (k : ℤ), ∃ E : Set Ω, MeasurableSet[G] E ∧
      (∀ᵐ ω ∂P, m ω ∈ Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n) ↔ ω ∈ E) :=
    fun n k => hm_known _ measurableSet_Ico
  choose E hEm hEae using hex
  -- Define `f n ω := ∑' k : ℤ, if ω ∈ E n k then (k : ℝ) / 2^n else 0`? Simpler: pick the first `k` via `sSup` or `Encodable`!
  let eqv := Encodable.equivRangeEncode ℤ
  -- Better: use `q : ℚ`, `A q` `G`-measurable agreeing a.e. with `{ω | m ω ≤ q}`, then `m' ω := sInf { (q : ℝ) | ω ∈ A q }`?
  -- Even simpler: dyadic floor `g n ω := if ∃ k : ℤ, ω ∈ E n k then ...` via `sInf` on `ℚ`!
  have hq_ex : ∀ q : ℚ, ∃ A : Set Ω, MeasurableSet[G] A ∧ (∀ᵐ ω ∂P, m ω ≤ (q : ℝ) ↔ ω ∈ A) :=
    fun q => hm_known (Iic (q : ℝ)) measurableSet_Iic
  choose A hAm hAae using hq_ex
  -- For each `n : ℕ`, define `f n : Ω → ℝ` as `sInf` over `{ (k : ℝ) / 2^n | ω ∈ A (k / 2^n) }` — no, `f n` is countable-valued!
  -- Actually `m' ω := limUnder atTop (fun n => ...)` or directly via `MeasureTheory.AEMeasurable`!
  -- Wait: `m'` via `q : ℚ`: `Iic (a : ℝ)` is `⋂ q : ℚ, q > a → A q`! Let's define `m' ω := sInf { (q : ℝ) | q : ℚ, ω ∈ A q }`!
  let m' : Ω → ℝ := fun ω => sInf ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | ω ∈ A q})
  have hm'_ae : m =ᵐ[P] m' := by
    filter_upwards [ae_all_iff.2 hAae] with ω hω
    have hset : (fun q : ℚ => (q : ℝ)) '' {q : ℚ | ω ∈ A q} = {r : ℝ | ∃ q : ℚ, (q : ℝ) = r ∧ m ω ≤ (q : ℝ)} := by
      ext r; simp only [mem_image, mem_setOf_eq]
      constructor
      · rintro ⟨q, hq, rfl⟩; exact ⟨q, rfl, (hω q).2 hq⟩
      · rintro ⟨q, rfl, hq⟩; exact ⟨q, (hω q).1 hq, rfl⟩
    dsimp only [m']
    rw [hset]
    apply le_antisymm
    · refine le_csInf ?_ ?_
      · obtain ⟨q, hq⟩ := exists_rat_gt (m ω)
        exact ⟨(q : ℝ), q, rfl, hq.le⟩
      · rintro _ ⟨q, rfl, hq⟩; exact hq
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (m ω) hε)
      have hle : sInf {r : ℝ | ∃ q : ℚ, (q : ℝ) = r ∧ m ω ≤ (q : ℝ)} ≤ (q : ℝ) :=
        csInf_le ⟨m ω, by rintro _ ⟨q', rfl, hq'⟩; exact hq'⟩ ⟨q, rfl, hq1.le⟩
      linarith
  -- Measurability of `m'` w.r.t. `G`: for every `a : ℝ`, `{ω | m' ω < a}`? Better:
  -- on the `G`-measurable set `Good_G := (⋂ q₁ q₂ : ℚ, q₁ ≤ q₂ → (A q₁)ᶜ ∪ A q₂) ∩ (⋃ q : ℚ, A q) ∩ (⋃ q : ℚ, (A q)ᶜ)`,
  -- `m' ω < a ↔ ∃ q : ℚ, (q : ℝ) < a ∧ ω ∈ A q`! Outside `Good_G`, set `m'' ω := 0`!
  let Good_G : Set Ω :=
    (⋂ q₁ : ℚ, ⋂ q₂ : ℚ, ⋂ _ : q₁ ≤ q₂, (A q₁)ᶜ ∪ A q₂) ∩
    (⋃ q : ℚ, A q) ∩ (⋃ q : ℚ, (A q)ᶜ)
  have hGood_m : MeasurableSet[G] Good_G :=
    ((MeasurableSet.iInter fun q₁ => MeasurableSet.iInter fun q₂ => MeasurableSet.iInter fun _ =>
      (hAm q₁).compl.union (hAm q₂)).inter (MeasurableSet.iUnion hAm)).inter
      (MeasurableSet.iUnion fun q => (hAm q).compl)
  let m'' : Ω → ℝ := Good_G.indicator m'
  have hGood_ae : ∀ᵐ ω ∂P, ω ∈ Good_G := by
    filter_upwards [ae_all_iff.2 hAae] with ω hω
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [mem_iInter, mem_union, mem_compl_iff]
      intro q₁ q₂ h12
      by_cases h1 : ω ∈ A q₁
      · exact Or.inr ((hω q₂).1 (((hω q₁).2 h1).trans (by exact_mod_cast h12)))
      · exact Or.inl h1
    · obtain ⟨q, hq⟩ := exists_rat_gt (m ω)
      exact mem_iUnion.2 ⟨q, (hω q).1 hq.le⟩
    · obtain ⟨q, hq⟩ := exists_rat_lt (m ω)
      exact mem_iUnion.2 ⟨q, fun h => not_lt_of_ge ((hω q).2 h) hq⟩
  have hm''_ae : m =ᵐ[P] m'' := by
    filter_upwards [hm'_ae, hGood_ae] with ω h1 h2
    simp only [m'', indicator_of_mem h2]; exact h1
  have hm''_meas : Measurable[G] m'' := by
    refine measurable_of_Iio fun a => ?_
    have hpre : m'' ⁻¹' Iio a =
        (Good_G ∩ ⋃ q : ℚ, ⋃ _ : (q : ℝ) < a, A q) ∪
        (if (0 : ℝ) < a then Good_Gᶜ else ∅) := by
      ext ω
      simp only [mem_preimage, mem_Iio, mem_union, mem_inter_iff, mem_iUnion, mem_compl_iff]
      by_cases hGω : ω ∈ Good_G
      · have hnot2 : ¬ (ω ∈ if (0 : ℝ) < a then Good_Gᶜ else ∅) := by split_ifs <;> simp [hGω]
        simp only [m'', indicator_of_mem hGω, hnot2, or_false, hGω, true_and]
        obtain ⟨⟨hmono, ⟨q_hi, hq_hi⟩⟩, ⟨q_lo, hq_lo⟩⟩ := hGω
        have hne : ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | ω ∈ A q}).Nonempty := ⟨(q_hi : ℝ), q_hi, hq_hi, rfl⟩
        have hbdd : BddBelow ((fun q : ℚ => (q : ℝ)) '' {q : ℚ | ω ∈ A q}) := by
          refine ⟨(q_lo : ℝ), ?_⟩
          rintro _ ⟨q, hq, rfl⟩
          by_contra! hlt
          have hqle : q ≤ q_lo := by exact_mod_cast hlt.le
          have h1 := mem_iInter.1 (mem_iInter.1 (mem_iInter.1 hmono q) q_lo) hqle
          exact hq_lo (h1.resolve_left (not_not.2 hq))
        rw [csInf_lt_iff hbdd hne]
        constructor
        · rintro ⟨_, ⟨q, hq, rfl⟩, hqa⟩; exact ⟨q, hqa, hq⟩
        · rintro ⟨q, hqa, hq⟩; exact ⟨(q : ℝ), ⟨q, hq, rfl⟩, hqa⟩
      · simp only [m'', indicator_of_notMem hGω, hGω, false_and, false_or]
        split_ifs with ha <;> simp [ha, hGω]
    rw [hpre]
    refine (hGood_m.inter (MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ => hAm q)).union ?_
    split_ifs
    · exact hGood_m.compl
    · exact MeasurableSet.empty
  exact ⟨m'', hm''_meas, hm''_ae⟩

/-- **Circular `L²` bound from conditional Gaussian characteristic function!**
If `condExp G P (fun ω => cis (Y ω)) =ᵐ[P] fun ω => charGaussian (m ω) (v ω)` with `m` `G`-known
and `0 ≤ v ω ≤ B` a.e., then `∫ ‖cis (Y ω) - cis (m ω)‖^2 ∂P ≤ B`. -/
theorem l2_circle_error_of_cond_char {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {Y m v : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hYm : AEMeasurable Y P) (hmm : AEMeasurable m P)
    (hm_known : ∀ S : Set ℝ, MeasurableSet S → Known P G (m ⁻¹' S))
    (hv_bound : ∀ᵐ ω ∂P, 0 ≤ v ω ∧ v ω ≤ B)
    (hchar : condExp G P (fun ω => cis (Y ω)) =ᵐ[P] fun ω => charGaussian (m ω) (v ω)) :
    ∫ ω, ‖cis (Y ω) - cis (m ω)‖ ^ 2 ∂P ≤ B := by
  obtain ⟨m', hm'_m, hm'_ae⟩ := exists_measurable_of_known_real hm_known
  have hcis_neg_m' : StronglyMeasurable[G] (fun ω => cis (-m' ω)) :=
    (N21_2.continuous_cis.measurable.comp hm'_m.neg).stronglyMeasurable
  -- Identity: `‖cis a - cis b‖^2 = 2 - 2 * (cis (-b) * cis a).re`.
  have hnorm_sq : ∀ a b : ℝ, ‖cis a - cis b‖ ^ 2 = 2 - 2 * (cis (-b) * cis a).re := fun a b => by
    have h1 : ‖cis a - cis b‖ ^ 2 = ‖cis (-b) * (cis a - cis b)‖ ^ 2 := by
      rw [norm_mul, norm_cis, one_mul]
    rw [h1, mul_sub, ← N21_2.cis_add, neg_add_cancel]
    have hcis0 : cis 0 = 1 := by simp [cis]
    rw [hcis0, Complex.sq_norm, Complex.normSq_apply]
    have hunit : (cis (-b) * cis a).re ^ 2 + (cis (-b) * cis a).im ^ 2 = 1 := by
      have := Complex.normSq_eq_norm_sq (cis (-b) * cis a)
      rw [norm_mul, norm_cis, norm_cis, one_mul, one_pow, Complex.normSq_apply] at this
      linarith
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero]
    nlinarith
  -- Compute `∫ (cis (-m' ω) * cis (Y ω)) ∂P` by conditioning on `G`.
  have hint_prod : Integrable (fun ω => cis (-m' ω) * cis (Y ω)) P :=
    Integrable.of_bound
      ((hcis_neg_m'.mono hG).aestronglyMeasurable.mul
        (N21_2.continuous_cis.measurable.comp_aemeasurable hYm).aestronglyMeasurable) 1
      (ae_of_all _ fun ω => by rw [norm_mul, norm_cis, norm_cis, one_mul])
  have hint_Y : Integrable (fun ω => cis (Y ω)) P :=
    Integrable.of_bound
      (N21_2.continuous_cis.measurable.comp_aemeasurable hYm).aestronglyMeasurable 1
      (ae_of_all _ fun ω => (norm_cis _).le)
  have hpull : condExp G P (fun ω => cis (-m' ω) * cis (Y ω)) =ᵐ[P]
      fun ω => cis (-m' ω) * condExp G P (fun ω => cis (Y ω)) ω :=
    condExp_mul_of_stronglyMeasurable_left hcis_neg_m' hint_prod hint_Y
  have hce_val : condExp G P (fun ω => cis (-m' ω) * cis (Y ω)) =ᵐ[P]
      fun ω => (Real.exp (-v ω / 2) : ℂ) := by
    filter_upwards [hpull, hchar, hm'_ae] with ω h1 h2 h3
    rw [h1, h2, ← h3]
    unfold charGaussian cis
    rw [← Complex.exp_add, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hint_exp : Integrable (fun ω => (Real.exp (-v ω / 2) : ℂ)) P :=
    integrable_condExp.congr hce_val
  have hint_eq : ∫ ω, cis (-m' ω) * cis (Y ω) ∂P = ∫ ω, (Real.exp (-v ω / 2) : ℂ) ∂P := by
    rw [← integral_condExp hG, integral_congr_ae hce_val]
  have hre_eq : ∫ ω, (cis (-m' ω) * cis (Y ω)).re ∂P = ∫ ω, Real.exp (-v ω / 2) ∂P := by
    have h1 := congrArg Complex.re hint_eq
    rw [Complex.reCLM.integral_comp_comm hint_prod, Complex.reCLM.integral_comp_comm hint_exp] at h1
    simpa [Complex.reCLM_apply] using h1
  have hLHS_ae : (fun ω => ‖cis (Y ω) - cis (m ω)‖ ^ 2) =ᵐ[P]
      fun ω => 2 - 2 * (cis (-m' ω) * cis (Y ω)).re := by
    filter_upwards [hm'_ae] with ω hω
    rw [hω, hnorm_sq]
  have hint_re : Integrable (fun ω => (cis (-m' ω) * cis (Y ω)).re) P :=
    Complex.reCLM.integrable_comp hint_prod
  have hint_exp_r : Integrable (fun ω => Real.exp (-v ω / 2)) P := by
    have := Complex.reCLM.integrable_comp hint_exp
    simpa [Complex.reCLM_apply] using this
  rw [integral_congr_ae hLHS_ae, integral_sub (integrable_const 2) (hint_re.const_mul 2),
    integral_const, probReal_univ, one_smul, integral_const_mul, hre_eq]
  have hle_exp : ∫ ω, (1 - v ω / 2) ∂P ≤ ∫ ω, Real.exp (-v ω / 2) ∂P := by
    have h1_le : ∀ ω, 1 - v ω / 2 ≤ Real.exp (-v ω / 2) := fun ω => by
      have := Real.add_one_le_exp (-v ω / 2)
      linarith
    have hint_v : Integrable (fun ω => 1 - v ω / 2) P := by
      have hv_m : AEStronglyMeasurable (fun ω => Real.exp (-v ω / 2)) P := hint_exp_r.aestronglyMeasurable
      have hv_aem : AEStronglyMeasurable v P := by
        have hlog : (fun ω => -2 * Real.log (Real.exp (-v ω / 2))) = v := by
          funext ω; rw [Real.log_exp]; ring
        rw [← hlog]
        exact (Real.continuousOn_log.measurable.comp_aemeasurable hv_m.aemeasurable |>.const_mul (-2)).aestronglyMeasurable
      exact Integrable.of_bound ((aestronglyMeasurable_const).sub (hv_aem.div_const 2)) (1 + B / 2)
        (hv_bound.mono fun ω hω => by
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)
    exact integral_mono hint_v hint_exp_r h1_le
  have hv_le : ∫ ω, (1 - B / 2) ∂P ≤ ∫ ω, Real.exp (-v ω / 2) ∂P := by
    have h1_le : ∀ᵐ ω ∂P, 1 - B / 2 ≤ Real.exp (-v ω / 2) :=
      hv_bound.mono fun ω hω => by
        have := Real.add_one_le_exp (-v ω / 2)
        linarith
    exact integral_mono_ae (integrable_const _) hint_exp_r h1_le
  rw [integral_const, probReal_univ, one_smul] at hv_le
  linarith

/-- **Real `L²` bound from conditional Gaussian characteristic function at all frequencies `t : ℝ`!**
Uses `l2_circle_error_of_cond_char` at `t_n = 1 / (n + 1)` and Fatou's lemma — requires NO prior
`L²` integrability assumption on `Y` or `m`, and simultaneously proves `Integrable ((Y - m)^2) P`! -/
theorem l2_real_error_of_cond_char_all {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {Y m v : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hYm : AEMeasurable Y P) (hmm : AEMeasurable m P)
    (hm_known : ∀ S : Set ℝ, MeasurableSet S → Known P G (m ⁻¹' S))
    (hv_bound : ∀ᵐ ω ∂P, 0 ≤ v ω ∧ v ω ≤ B)
    (hchar : ∀ t : ℝ, condExp G P (fun ω => cis (t * Y ω)) =ᵐ[P]
      fun ω => charGaussian (t * m ω) (t ^ 2 * v ω)) :
    Integrable (fun ω => (Y ω - m ω) ^ 2) P ∧ ∫ ω, (Y ω - m ω) ^ 2 ∂P ≤ B := by
  let t : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have ht_pos : ∀ n, 0 < t n := fun n => by dsimp [t]; positivity
  let f : ℕ → Ω → ℝ := fun n ω => (‖cis (t n * Y ω) - cis (t n * m ω)‖ / t n) ^ 2
  have hf_int_le : ∀ n, ∫⁻ ω, ENNReal.ofReal (f n ω) ∂P ≤ ENNReal.ofReal B := by
    intro n
    have hm_known_t : ∀ S : Set ℝ, MeasurableSet S → Known P G ((fun ω => t n * m ω) ⁻¹' S) := by
      intro S hS
      have hpre : (fun ω => t n * m ω) ⁻¹' S = m ⁻¹' ((fun x : ℝ => t n * x) ⁻¹' S) := rfl
      rw [hpre]
      exact hm_known _ ((measurable_const_mul (t n)) hS)
    have hcirc := l2_circle_error_of_cond_char hG (mul_nonneg (sq_nonneg (t n)) hB)
      (hYm.const_mul (t n)) (hmm.const_mul (t n)) hm_known_t
      (hv_bound.mono fun ω hω => ⟨mul_nonneg (sq_nonneg _) hω.1,
        mul_le_mul_of_nonneg_left hω.2 (sq_nonneg _)⟩) (hchar (t n))
    have hfn_eq : ∀ ω, f n ω = (t n ^ 2)⁻¹ * ‖cis (t n * Y ω) - cis (t n * m ω)‖ ^ 2 := fun ω => by
      dsimp [f]; rw [div_pow, div_eq_inv_mul]
    have hfn_int : Integrable (f n) P := by
      refine Integrable.of_bound ?_ ((2 / t n) ^ 2) (ae_of_all _ fun ω => ?_)
      · exact (((((N21_2.continuous_cis.measurable.comp_aemeasurable (hYm.const_mul (t n))).sub
          (N21_2.continuous_cis.measurable.comp_aemeasurable (hmm.const_mul (t n)))).norm.div_const (t n)).pow_const 2)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        refine pow_le_pow_left₀ (div_nonneg (norm_nonneg _) (ht_pos n).le) ?_ 2
        refine div_le_div_of_nonneg_right ?_ (ht_pos n).le
        calc ‖cis (t n * Y ω) - cis (t n * m ω)‖
            ≤ ‖cis (t n * Y ω)‖ + ‖cis (t n * m ω)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_cis, norm_cis]; norm_num
    rw [← ofReal_integral_eq_lintegral_ofReal hfn_int (ae_of_all _ fun _ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp_rw [hfn_eq]
    rw [integral_const_mul]
    have hdiv := (inv_mul_le_iff₀ (sq_pos_of_pos (ht_pos n))).2 hcirc
    exact hdiv
  -- Pointwise limit: `f n ω → (Y ω - m ω) ^ 2` for every `ω`!
  have hf_lim : ∀ ω, Tendsto (fun n => ENNReal.ofReal (f n ω)) atTop (𝓝 (ENNReal.ofReal ((Y ω - m ω) ^ 2))) := by
    intro ω
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    have hdiff : ∀ n, ‖cis (t n * Y ω) - cis (t n * m ω)‖ / t n =
        ‖(cis (t n * (Y ω - m ω)) - 1) / (t n : ℂ)‖ := fun n => by
      have h1 : cis (t n * Y ω) - cis (t n * m ω) = cis (t n * m ω) * (cis (t n * (Y ω - m ω)) - 1) := by
        rw [mul_sub, mul_one, ← N21_2.cis_add]; congr 2; ring
      rw [h1, norm_mul, norm_cis, one_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (ht_pos n).le]
    have hderiv : HasDerivAt (fun u : ℝ => cis (u * (Y ω - m ω))) (((Y ω - m ω : ℝ) : ℂ) * Complex.I) 0 := by
      have h1 : HasDerivAt (fun u : ℝ => ((u * (Y ω - m ω) : ℝ) : ℂ) * Complex.I)
          (((Y ω - m ω : ℝ) : ℂ) * Complex.I) 0 := by
        have := ((hasDerivAt_id (0 : ℝ)).mul_const (Y ω - m ω)).ofReal_comp.mul_const Complex.I
        simpa only [one_mul] using this
      have h2 := h1.cexp
      simpa [cis, zero_mul] using h2
    have hslope : Tendsto (fun n => (cis (t n * (Y ω - m ω)) - 1) / (t n : ℂ)) atTop
        (𝓝 (((Y ω - m ω : ℝ) : ℂ) * Complex.I)) := by
      have h := hasDerivAt_iff_tendsto_slope.1 hderiv
      have ht0 : Tendsto t atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_one_div_add_atTop_nhds_zero_nat
          (Eventually.of_forall fun n => (ht_pos n).ne')
      have hc := h.comp ht0
      refine hc.congr fun n => ?_
      simp [slope, vsub_eq_sub, cis, zero_mul, div_eq_inv_mul, Complex.real_smul]
    have hnorm_lim : Tendsto (fun n => ‖cis (t n * Y ω) - cis (t n * m ω)‖ / t n) atTop (𝓝 |Y ω - m ω|) := by
      simp_rw [hdiff]
      have h := hslope.norm
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one] using h
    simpa only [sq_abs] using hnorm_lim.pow 2
  have hFatou : ∫⁻ ω, ENNReal.ofReal ((Y ω - m ω) ^ 2) ∂P ≤ ENNReal.ofReal B := by
    have hliminf : (fun ω => ENNReal.ofReal ((Y ω - m ω) ^ 2)) =
        fun ω => liminf (fun n => ENNReal.ofReal (f n ω)) atTop := by
      funext ω; exact (hf_lim ω).liminf_eq.symm
    rw [hliminf]
    have hm_f : ∀ n, AEMeasurable (fun ω => ENNReal.ofReal (f n ω)) P := fun n =>
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((((N21_2.continuous_cis.measurable.comp_aemeasurable (hYm.const_mul (t n))).sub
          (N21_2.continuous_cis.measurable.comp_aemeasurable (hmm.const_mul (t n)))).norm.div_const (t n)).pow_const 2)
    exact (lintegral_liminf_le' hm_f).trans (liminf_le_of_frequently_le' (Frequently.of_forall hf_int_le))
  have hint : Integrable (fun ω => (Y ω - m ω) ^ 2) P := by
    refine ⟨((hYm.sub hmm).pow_const 2).aestronglyMeasurable, ?_⟩
    have hlt : ∫⁻ ω, ‖(Y ω - m ω) ^ 2‖ₑ ∂P < ∞ := by
      have heq : (fun ω => ‖(Y ω - m ω) ^ 2‖ₑ) = fun ω => ENNReal.ofReal ((Y ω - m ω) ^ 2) := by
        funext ω; rw [Real.enorm_eq_ofReal (sq_nonneg _)]
      rw [heq]
      exact hFatou.trans_lt ENNReal.ofReal_lt_top
    exact hlt
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _)] at hFatou
  exact (ENNReal.ofReal_le_ofReal_iff hB).1 hFatou

/-- Clean finite-sum `L²` triangle inequality with explicit `AEStronglyMeasurable` hypothesis. -/
theorem l2_finset_sum_le {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {g : ι → Ω → ℝ} {b : ι → ℝ} (hb : ∀ j ∈ s, 0 ≤ b j)
    (hm : ∀ j ∈ s, AEStronglyMeasurable (g j) P)
    (hg : ∀ j ∈ s, Integrable (fun ω => (g j ω) ^ 2) P ∧ ∫ ω, (g j ω) ^ 2 ∂P ≤ (b j) ^ 2) :
    Integrable (fun ω => (∑ j ∈ s, g j ω) ^ 2) P ∧
      ∫ ω, (∑ j ∈ s, g j ω) ^ 2 ∂P ≤ (∑ j ∈ s, b j) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hga := hg a (Finset.mem_cons_self a s)
    have hba := hb a (Finset.mem_cons_self a s)
    have hma := hm a (Finset.mem_cons_self a s)
    obtain ⟨hgs_int, hgs_le⟩ := ih (fun j hj => hb j (Finset.mem_cons_of_mem hj))
      (fun j hj => hm j (Finset.mem_cons_of_mem hj))
      (fun j hj => hg j (Finset.mem_cons_of_mem hj))
    let A : Ω → ℝ := g a
    let B : Ω → ℝ := fun ω => ∑ j ∈ s, g j ω
    have hmB : AEStronglyMeasurable B P :=
      Finset.aestronglyMeasurable_sum s fun j hj => hm j (Finset.mem_cons_of_mem hj)
    have hAB_int : Integrable (fun ω => A ω * B ω) P := by
      refine ((hga.1.add hgs_int).div_const 2).mono' (hma.mul hmB) (ae_of_all _ fun ω => ?_)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith [sq_nonneg (A ω + B ω), sq_nonneg (A ω - B ω)]
    have hsum_int : Integrable (fun ω => (A ω + B ω) ^ 2) P := by
      have heq : (fun ω => (A ω + B ω) ^ 2) = fun ω => A ω ^ 2 + 2 * (A ω * B ω) + B ω ^ 2 := by
        funext ω; ring
      rw [heq]
      exact (hga.1.add (hAB_int.const_mul 2)).add hgs_int
    have hCS : (∫ ω, A ω * B ω ∂P) ^ 2 ≤ (∫ ω, A ω ^ 2 ∂P) * (∫ ω, B ω ^ 2 ∂P) := by
      set X := ∫ ω, A ω ^ 2 ∂P
      set Y := ∫ ω, A ω * B ω ∂P
      set Z := ∫ ω, B ω ^ 2 ∂P
      have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * X - 2 * t * Y + Z := fun t => by
        have h0 : 0 ≤ ∫ ω, (t * A ω - B ω) ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
        have hexp : (fun ω => (t * A ω - B ω) ^ 2) = fun ω => t ^ 2 * A ω ^ 2 - 2 * t * (A ω * B ω) + B ω ^ 2 := by
          funext ω; ring
        rw [hexp, integral_add ((hga.1.const_mul (t ^ 2)).sub (hAB_int.const_mul (2 * t))) hgs_int,
          integral_sub (hga.1.const_mul (t ^ 2)) (hAB_int.const_mul (2 * t)),
          integral_const_mul, integral_const_mul] at h0
        exact h0
      have hX0 : 0 ≤ X := integral_nonneg fun _ => sq_nonneg _
      have hZ0 : 0 ≤ Z := integral_nonneg fun _ => sq_nonneg _
      rcases eq_or_lt_of_le hX0 with hXe | hXp
      · have hY0 : Y = 0 := by
          by_contra hYn
          have := hquad ((Z + 1) / (2 * Y))
          rw [← hXe, mul_zero, zero_sub] at this
          have hc : 2 * ((Z + 1) / (2 * Y)) * Y = Z + 1 := by field_simp
          linarith
        rw [hY0, zero_pow two_ne_zero]; exact mul_nonneg hX0 hZ0
      · have := hquad (Y / X)
        have hc : (Y / X) ^ 2 * X - 2 * (Y / X) * Y + Z = (X * Z - Y ^ 2) / X := by field_simp; ring
        rw [hc] at this
        have hnum := (div_nonneg_iff.1 this).resolve_right (fun h => not_lt_of_ge h.2 hXp) |>.1
        linarith
    have hprod_le : ∫ ω, A ω * B ω ∂P ≤ b a * ∑ j ∈ s, b j := by
      have hbs : 0 ≤ ∑ j ∈ s, b j := Finset.sum_nonneg fun j hj => hb j (Finset.mem_cons_of_mem hj)
      have hsq : (∫ ω, A ω * B ω ∂P) ^ 2 ≤ (b a * ∑ j ∈ s, b j) ^ 2 := by
        rw [mul_pow]
        exact hCS.trans (mul_le_mul hga.2 hgs_le (integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))
      exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg hba hbs)).1 (by rwa [sq_abs]))
    simp only [Finset.sum_cons]
    refine ⟨hsum_int, ?_⟩
    have hexp : (fun ω => (A ω + B ω) ^ 2) = fun ω => A ω ^ 2 + 2 * (A ω * B ω) + B ω ^ 2 := by
      funext ω; ring
    rw [hexp, integral_add (hga.1.add (hAB_int.const_mul 2)) hgs_int,
      integral_add hga.1 (hAB_int.const_mul 2), integral_const_mul]
    nlinarith [hga.2, hgs_le, hprod_le]

/-! ### Borel recovery from `L²` (or in-probability) convergence -/

/-- If measurable `F n : X → ℝ` satisfy `∫ (F n (Z ω) - Y ω)^2 ∂P → 0`, then `Recovers P Z Y`. -/
theorem recovers_real_of_l2_tendsto {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → X} (hZ : AEMeasurable Z P)
    {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    (F : ℕ → X → ℝ) (hFm : ∀ n, Measurable (F n))
    (hInt : ∀ n, Integrable (fun ω => (F n (Z ω) - Y ω) ^ 2) P)
    (hLim : Tendsto (fun n => ∫ ω, (F n (Z ω) - Y ω) ^ 2 ∂P) atTop (𝓝 0)) :
    Recovers P Z Y := by
  -- Extract deterministic `n k` with `∫ (F (n k) (Z ω) - Y ω)^2 ∂P ≤ (1/8)^k`,
  -- so `P {ω | |F (n k) (Z ω) - Y ω| ≥ (1/2)^k} ≤ (1/2)^k`, apply Borel–Cantelli!
  have hex : ∀ k : ℕ, ∃ n : ℕ, ∫ ω, (F n (Z ω) - Y ω) ^ 2 ∂P < (1 / 8 : ℝ) ^ k := fun k =>
    (eventually_atTop.1 (hLim.eventually (Iio_mem_nhds (by positivity)))).exists
  choose n_seq hn_lt using hex
  let Bad : ℕ → Set Ω := fun k => {ω | (1 / 2 : ℝ) ^ k ≤ |F (n_seq k) (Z ω) - Y ω|}
  have hBad_le : ∀ k : ℕ, P (Bad k) ≤ (1 / 2 : ℝ≥0∞) ^ k := by
    intro k
    have hε : 0 < ((1 / 2 : ℝ) ^ k) ^ 2 := by positivity
    have hmarkov : ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2) * P (Bad k) ≤
        ∫⁻ ω, ENNReal.ofReal ((F (n_seq k) (Z ω) - Y ω) ^ 2) ∂P := by
      have hsub : Bad k ⊆ {ω | ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2) ≤
          ENNReal.ofReal ((F (n_seq k) (Z ω) - Y ω) ^ 2)} := fun ω hω => by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (by positivity) hω 2
      exact (mul_le_mul_left' (measure_mono hsub) _).trans
        (mul_meas_ge_le_lintegral₀
          (ENNReal.measurable_ofReal.comp_aemeasurable (((hFm (n_seq k)).comp_aemeasurable hZ |>.sub hY).pow_const 2)) _)
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt (n_seq k)) (ae_of_all _ fun _ => sq_nonneg _)] at hmarkov
    have hle_rhs : ENNReal.ofReal (∫ ω, (F (n_seq k) (Z ω) - Y ω) ^ 2 ∂P) ≤
        ENNReal.ofReal ((1 / 8 : ℝ) ^ k) := ENNReal.ofReal_le_ofReal (hn_lt k).le
    have hmul := hmarkov.trans hle_rhs
    have hinv : (ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2))⁻¹ * ENNReal.ofReal ((1 / 8 : ℝ) ^ k) =
        (1 / 2 : ℝ≥0∞) ^ k := by
      have heq1 : (1 / 8 : ℝ) ^ k = (((1 / 2 : ℝ) ^ k) ^ 2) * (1 / 2 : ℝ) ^ k := by
        rw [← pow_mul, ← pow_add, show 2 * k + k = 3 * k by ring, pow_mul]; norm_num
      rw [heq1, ENNReal.ofReal_mul hε.le, ← mul_assoc,
        ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top, one_mul,
        ENNReal.ofReal_pow (by positivity)]
      congr 1; norm_num
    calc P (Bad k) = (ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2))⁻¹ *
            (ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2) * P (Bad k)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hε).ne' ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal (((1 / 2 : ℝ) ^ k) ^ 2))⁻¹ * ENNReal.ofReal ((1 / 8 : ℝ) ^ k) :=
          mul_le_mul_left' hmul _
      _ = (1 / 2 : ℝ≥0∞) ^ k := hinv
  have hSum_lt_top : (∑' k : ℕ, P (Bad k)) ≠ ∞ := by
    refine ne_of_lt ((ENNReal.tsum_le_tsum hBad_le).trans_lt ?_)
    rw [ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.2 (by norm_num)
  have hBC : ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ω ∉ Bad k := ae_eventually_notMem hSum_lt_top
  let G : X → ℝ := fun z => limUnder atTop (fun k => F (n_seq k) z)
  have hGm : Measurable G :=
    (StronglyMeasurable.limUnder fun k => (hFm (n_seq k)).stronglyMeasurable).measurable
  refine ⟨hZ, G, hGm, ?_⟩
  filter_upwards [hBC] with ω hω
  have hconv : Tendsto (fun k => F (n_seq k) (Z ω)) atTop (𝓝 (Y ω)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)))
    filter_upwards [hω] with k hk
    exact (lt_of_not_ge hk).le
  exact hconv.limUnder_eq

/-- Complex/circle version: if `∫ ‖F n (Z ω) - Y ω‖^2 ∂P → 0`, then `Recovers P Z Y`. -/
theorem recovers_complex_of_l2_tendsto {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → X} (hZ : AEMeasurable Z P)
    {Y : Ω → ℂ} (hY : AEMeasurable Y P)
    (F : ℕ → X → ℂ) (hFm : ∀ n, Measurable (F n))
    (hInt : ∀ n, Integrable (fun ω => ‖F n (Z ω) - Y ω‖ ^ 2) P)
    (hLim : Tendsto (fun n => ∫ ω, ‖F n (Z ω) - Y ω‖ ^ 2 ∂P) atTop (𝓝 0)) :
    Recovers P Z Y := by
  have hRe : Recovers P Z (fun ω => (Y ω).re) := by
    refine recovers_real_of_l2_tendsto hZ (Complex.continuous_re.measurable.comp_aemeasurable hY)
      (fun n z => (F n z).re) (fun n => Complex.continuous_re.measurable.comp (hFm n))
      (fun n => (hInt n).mono'
        (((Complex.continuous_re.measurable.comp (hFm n)).comp_aemeasurable hZ |>.sub
          (Complex.continuous_re.measurable.comp_aemeasurable hY)).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.sub_re]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2 |>.trans_eq (by rw [sq_abs]) |> fun h => by
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (F n (Z ω) - Y ω)) 2))
      (squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n =>
        integral_mono ((hInt n).mono'
          (((Complex.continuous_re.measurable.comp (hFm n)).comp_aemeasurable hZ |>.sub
            (Complex.continuous_re.measurable.comp_aemeasurable hY)).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun ω => by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.sub_re]
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (F n (Z ω) - Y ω)) 2))
          (hInt n) fun ω => by
            rw [← Complex.sub_re]
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm (F n (Z ω) - Y ω)) 2) hLim)
  have hIm : Recovers P Z (fun ω => (Y ω).im) := by
    refine recovers_real_of_l2_tendsto hZ (Complex.continuous_im.measurable.comp_aemeasurable hY)
      (fun n z => (F n z).im) (fun n => Complex.continuous_im.measurable.comp (hFm n))
      (fun n => (hInt n).mono'
        (((Complex.continuous_im.measurable.comp (hFm n)).comp_aemeasurable hZ |>.sub
          (Complex.continuous_im.measurable.comp_aemeasurable hY)).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.sub_im]
          simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (F n (Z ω) - Y ω)) 2))
      (squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n =>
        integral_mono ((hInt n).mono'
          (((Complex.continuous_im.measurable.comp (hFm n)).comp_aemeasurable hZ |>.sub
            (Complex.continuous_im.measurable.comp_aemeasurable hY)).pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun ω => by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← Complex.sub_im]
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (F n (Z ω) - Y ω)) 2))
          (hInt n) fun ω => by
            rw [← Complex.sub_im]
            simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm (F n (Z ω) - Y ω)) 2) hLim)
  obtain ⟨_, fR, hfRm, hfRae⟩ := hRe
  obtain ⟨_, fI, hfIm, hfIae⟩ := hIm
  refine ⟨hZ, fun z => ⟨fR z, fI z⟩, (Complex.measurable_ofReal.comp hfRm).add
    ((Complex.measurable_ofReal.comp hfIm).mul_const Complex.I) |> fun hm => by
      convert hm using 1; funext z; exact Complex.re_add_im ⟨fR z, fI z⟩ |>.symm, ?_⟩
  filter_upwards [hfRae, hfIae] with ω h1 h2
  exact Complex.ext h1 h2

end IGBlueprint.Lib.N26_3
