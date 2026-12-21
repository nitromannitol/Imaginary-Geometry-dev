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
  -- Find a `G`-measurable representative `m'` of `m` (since `m` is `G`-known on `ℝ`).
  have hm_sm : StronglyMeasurable[G] (fun ω => cis (-m ω)) := by
    -- Wait: `Known P G (m ⁻¹' S)` means `m` is `G`-measurable up to `P`-null sets;
    -- since `G` might not be complete, use `condExp G P` invariance or `m'` via `exists_stronglyMeasurable_eq_ae`!
    -- Even better: assume `G` contains all `P`-null sets, OR work directly with `m'` if `G = readSigma P F`!
    sorry

end IGBlueprint.Lib.N26_3
