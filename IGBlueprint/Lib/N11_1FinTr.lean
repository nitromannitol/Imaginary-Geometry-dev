import IGBlueprint.Lib.N4_1FieldCov
import LQGMetric.Field.HarmLocA
import LQGMetric.Field.MarkovWeyl3
import InteractingSLE.GFF.LocalSets.MarkedAvoidance
import InteractingSLE.GFF.LocalSets.SubdomainCov

/-! # Node 11.1: the covariance which a larger domain adds

`D` is an open part of the half-plane and `V` an open part of `D`. The vectors of the energy
space of `D` which are orthogonal to the functions supported in `V` form `Perp D V`.

* `trace_abs`: the trace of an operator which factors through a function space.
* `resid`: the part of the vector of a test in `Perp D V`. Its norm is `cov D - cov V`.
* `exists_harm`: every vector of `Perp D V` is represented on `V` by a harmonic function. -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Topology Set TopologicalSpace Function
open LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm QuantumZipper QuantumZipper.K3
open InteractingSLE (upperHalfPlaneOpens)
open InteractingSLE.GFF (testIncl coe_testIncl)
open QuantumZipper.Thm11Asm (covVec covVec_mem inner_covVec_gradFeat)
open InteractingSLE.LocalSets
open scoped RealInnerProductSpace ENNReal

namespace IGBlueprint.Lib.N11_1FinCov

/-! ### An abstract trace bound -/

theorem trace_abs {M X : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]
    [MeasurableSpace X] {μ : Measure X} {r : ℕ} (w : Fin r → M) (h : M →ₗ[ℝ] X → ℝ)
    {ω m : X → ℝ} (hω : ∀ x, 0 ≤ ω x) (hm : ∀ x, 0 ≤ m x) (hi : ∀ e, Integrable (fun x => ω x * h e x ^ 2) μ)
    (him : Integrable (fun x => ω x * m x) μ)
    (hb : ∀ e, ∑ i, ⟪e, w i⟫ ^ 2 ≤ ∫ x, ω x * h e x ^ 2 ∂μ)
    (hc : ∀ e x, ω x ≠ 0 → h e x ^ 2 ≤ m x * ‖e‖ ^ 2) :
    ∑ i, ‖w i‖ ^ 2 ≤ ∫ x, ω x * m x ∂μ := by
  set U := Submodule.span ℝ (range w) with hU
  have : FiniteDimensional ℝ U := FiniteDimensional.span_of_finite ℝ (finite_range w)
  set b := stdOrthonormalBasis ℝ U
  have hw : ∀ i, w i ∈ U := fun i => Submodule.subset_span ⟨i, rfl⟩
  have h1 : ∀ i, ‖w i‖ ^ 2 = ∑ l, ⟪((b l : U) : M), w i⟫ ^ 2 := fun i => by
    have := b.sum_sq_norm_inner_right (⟨w i, hw i⟩ : U)
    rw [show ‖w i‖ = ‖(⟨w i, hw i⟩ : U)‖ from rfl, ← this]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun l _ => hb (b l)).trans ?_
  rw [← integral_finsetSum _ fun l _ => hi (b l)]
  refine integral_mono (integrable_finsetSum _ fun l _ => hi (b l)) him fun x => ?_
  simp only
  rw [← Finset.mul_sum]
  by_cases h0 : ω x = 0
  · simp [h0]
  refine mul_le_mul_of_nonneg_left ?_ (hω x)
  set s := ∑ l, h (b l) x ^ 2 with hs
  set e : U := ∑ l, h (b l) x • b l with he
  have h2 : h (e : M) x = s := by
    rw [he, Submodule.coe_sum, map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Submodule.coe_smul, map_smul, Pi.smul_apply, smul_eq_mul, sq]
  have h3 : ‖(e : M)‖ ^ 2 = s := by
    rw [show ‖(e : M)‖ = ‖e‖ from rfl, ← b.sum_sq_norm_inner_right e]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [he, inner_sum]
    simp [inner_smul_right, b.inner_eq_ite]
  have h4 := hc e x h0
  rw [h2, h3] at h4
  have h5 : 0 ≤ s := Finset.sum_nonneg fun l _ => sq_nonneg _
  rcases h5.eq_or_lt with h6 | h6
  · rw [← h6]; exact hm x
  · nlinarith

/-! ### The vectors orthogonal to a smaller domain -/

/-- The vectors of the energy space of `D` orthogonal to the functions supported in `V`. -/
def Perp (D V : Set ℂ) : Submodule ℝ (GradSpace D) :=
  gradClosure D (zeroSpace D) ⊓ (gradClosure D (zeroSpace V))ᗮ

/-- The part of the vector of a test which is orthogonal to the functions supported in `V`. -/
def resid (D V : Set ℂ) (φ : ℂ → ℝ) : GradSpace D :=
  covVec D φ - (gradClosure D (zeroSpace V)).starProjection (covVec D φ)

variable {D V : Set ℂ}

theorem zeroSpace_mono (hVD : V ⊆ D) : zeroSpace V ⊆ zeroSpace D :=
  fun _ hf => ⟨hf.1, hf.2.1, hf.2.2.trans hVD⟩

theorem gradClosure_mono (hVD : V ⊆ D) :
    gradClosure D (zeroSpace V) ≤ gradClosure D (zeroSpace D) :=
  Submodule.topologicalClosure_mono (Submodule.span_mono (image_mono (zeroSpace_mono hVD)))

theorem resid_mem (hVD : V ⊆ D) (φ : ℂ → ℝ) : resid D V φ ∈ Perp D V :=
  ⟨sub_mem (covVec_mem D φ) (gradClosure_mono hVD (Submodule.starProjection_apply_mem _ _)),
    Submodule.sub_starProjection_mem_orthogonal (K := gradClosure D (zeroSpace V)) (covVec D φ)⟩

theorem inner_resid {e : GradSpace D} (he : e ∈ Perp D V) (φ : ℂ → ℝ) :
    ⟪e, resid D V φ⟫ = ⟪e, covVec D φ⟫ := by
  rw [resid, inner_sub_right,
    Submodule.inner_left_of_mem_orthogonal
      (Submodule.starProjection_apply_mem (gradClosure D (zeroSpace V)) (covVec D φ)) he.2, sub_zero]

theorem inner_grad {f : ℂ → ℝ} (hf : f ∈ zeroSpace V) {e : GradSpace D} (he : e ∈ Perp D V) :
    ⟪e, gradFeat D f⟫ = 0 :=
  Submodule.inner_left_of_mem_orthogonal
    (Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_image_of_mem (gradFeat D) hf))) he.2

/-- The projection of the vector of a test is the image of its vector in the smaller domain. -/
theorem exists_proj (hD : IsOpen D) (hDH : D ⊆ H) (hV : IsOpen V) (hVD : V ⊆ D)
    (φ : TestOn upperHalfPlaneOpens) : ∃ f : ℕ → zsSub V,
      Tendsto (fun n => gradFeat V (f n).1) atTop (𝓝 (covVec V φ)) ∧
      Tendsto (fun n => gradFeat D (f n).1) atTop
        (𝓝 ((gradClosure D (zeroSpace V)).starProjection (covVec D φ))) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → zsSub V,
      Tendsto (fun n => gradFeat V (f n).1) atTop (𝓝 (covVec V φ)) :=
    exists_tendsto_gradFeat_covVec ⟨V, hV⟩ φ
  refine ⟨f, hf, ?_⟩
  have hc : CauchySeq fun n => gradFeat D (f n).1 := by
    have h1 := hf.cauchySeq
    rw [Metric.cauchySeq_iff] at h1 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h1 ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have h2 := hN m hm n hn
    rw [dist_eq_norm] at h2 ⊢
    rwa [← gradFeat_sub_of_mem (zeroSpace_mono hVD (f m).2) (zeroSpace_mono hVD (f n).2),
      norm_gradFeat_eq hVD ((zsSub V).sub_mem (f m).2 (f n).2),
      gradFeat_sub_of_mem (f m).2 (f n).2]
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
  have hpm : p ∈ gradClosure D (zeroSpace V) :=
    (Submodule.isClosed_topologicalClosure _).mem_of_tendsto hp (Eventually.of_forall fun n =>
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, (f n).2, rfl⟩))
  have hperp : covVec D φ - p ∈ (gradClosure D (zeroSpace V))ᗮ := by
    have h0 : ∀ g ∈ zeroSpace V, ⟪covVec D φ - p, gradFeat D g⟫ = 0 := fun g hg => by
      have h1 : Tendsto (fun n => ⟪gradFeat D (f n).1, gradFeat D g⟫) atTop
          (𝓝 ⟪p, gradFeat D g⟫) := hp.inner tendsto_const_nhds
      have h2 : Tendsto (fun n => ⟪gradFeat V (f n).1, gradFeat V g⟫) atTop
          (𝓝 ⟪covVec V φ, gradFeat V g⟫) := hf.inner tendsto_const_nhds
      have h3 : ∀ n, ⟪gradFeat D (f n).1, gradFeat D g⟫ = ⟪gradFeat V (f n).1, gradFeat V g⟫ :=
        fun n => by
          have a1 := real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two
            (gradFeat D (f n).1) (gradFeat D g)
          have a2 := real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two
            (gradFeat V (f n).1) (gradFeat V g)
          rw [← gradFeat_sub_of_mem (zeroSpace_mono hVD (f n).2) (zeroSpace_mono hVD hg),
            norm_gradFeat_eq hVD ((zsSub V).sub_mem (f n).2 hg), norm_gradFeat_eq hVD hg,
            norm_gradFeat_eq hVD (f n).2, gradFeat_sub_of_mem (f n).2 hg] at a1
          rw [a1, a2]
      simp_rw [h3] at h1
      have h4 := tendsto_nhds_unique h1 h2
      have h5 := inner_gradFeat_covVec_eq hV hD hDH hVD hg φ
      rw [inner_sub_left, h4, real_inner_comm, h5, real_inner_comm, sub_self]
    rw [gradClosure, Submodule.orthogonal_closure, Submodule.mem_orthogonal']
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; exact h0 g hg
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
    | smul a x _ hx => rw [inner_smul_right, hx, mul_zero]
  rwa [Submodule.eq_starProjection_of_mem_orthogonal hpm hperp]

/-- The projections of the vectors of the tests form the covariance of the smaller domain. -/
theorem inner_proj (hD : IsOpen D) (hDH : D ⊆ H) (hV : IsOpen V) (hVD : V ⊆ D)
    (φ ψ : TestOn upperHalfPlaneOpens) :
    ⟪(gradClosure D (zeroSpace V)).starProjection (covVec D φ),
      (gradClosure D (zeroSpace V)).starProjection (covVec D ψ)⟫ = zeroGFFTestCov V φ ψ := by
  obtain ⟨f, hf1, hf2⟩ := exists_proj hD hDH hV hVD φ
  rw [zeroGFFTestCov_eq_inner_covVec hV (hVD.trans hDH)]
  have h1 : ∀ n, ⟪gradFeat D (f n).1, (gradClosure D (zeroSpace V)).starProjection (covVec D ψ)⟫ =
      ⟪gradFeat V (f n).1, covVec V ψ⟫ := fun n => by
    rw [← inner_gradFeat_covVec_eq hV hD hDH hVD (f n).2 ψ]
    have hm : gradFeat D (f n).1 ∈ gradClosure D (zeroSpace V) :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, (f n).2, rfl⟩)
    have h2 := Submodule.inner_right_of_mem_orthogonal hm
      (Submodule.sub_starProjection_mem_orthogonal (K := gradClosure D (zeroSpace V)) (covVec D ψ))
    rw [inner_sub_right, sub_eq_zero] at h2
    exact h2.symm
  have h2 := hf2.inner (𝕜 := ℝ) (tendsto_const_nhds
    (x := (gradClosure D (zeroSpace V)).starProjection (covVec D ψ)))
  have h3 := hf1.inner (𝕜 := ℝ) (tendsto_const_nhds (x := covVec V ψ))
  simp_rw [h1] at h2
  exact tendsto_nhds_unique h2 h3

theorem resid_sq (hD : IsOpen D) (hDH : D ⊆ H) (hV : IsOpen V) (hVD : V ⊆ D)
    (φ : TestOn upperHalfPlaneOpens) :
    ‖resid D V φ‖ ^ 2 = zeroGFFTestCov D φ φ - zeroGFFTestCov V φ φ := by
  rw [zeroGFFTestCov_eq_inner_covVec hD hDH, ← inner_proj hD hDH hV hVD, resid,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  set p := (gradClosure D (zeroSpace V)).starProjection (covVec D φ) with hp
  have h1 : ⟪p, covVec D φ - p⟫ = 0 := by
    refine Submodule.inner_right_of_mem_orthogonal (K := gradClosure D (zeroSpace V)) ?_ ?_
    · rw [hp]; exact Submodule.starProjection_apply_mem _ _
    · rw [hp]; exact Submodule.sub_starProjection_mem_orthogonal _
  have h2 := norm_add_sq_real (F := GradSpace D) (covVec D φ - p) p
  rw [sub_add_cancel, real_inner_comm, h1] at h2
  linarith

/-! ### The harmonic representative -/

theorem abs_inner_le (hD : IsOpen D) (hDH : D ⊆ H) (e : GradSpace D)
    (φ : TestOn upperHalfPlaneOpens) :
    |⟪e, covVec D φ⟫| ≤ ‖e‖ * √(zeroGFFTestCov D φ φ) := by
  refine (abs_real_inner_le_norm _ _).trans_eq ?_
  rw [zeroGFFTestCov_eq_inner_covVec hD hDH, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]

/-- A linear functional which is bounded by the maximum on bounded sets is a distribution. -/
theorem exists_dist_of_bound {U : Opens ℂ} (L : TestOn U → ℝ)
    (hadd : ∀ φ ψ, L (φ + ψ) = L φ + L ψ) (hsmul : ∀ (c : ℝ) φ, L (c • φ) = c • L φ)
    (hb : ∀ r : ℝ, ∃ A : ℝ, ∀ φ : TestOn U, support φ ⊆ Metric.ball 0 r → ∀ M : ℝ,
      (∀ z, |φ z| ≤ M) → |L φ| ≤ A * M) : ∃ T : DistOn U, ∀ φ, T φ = L φ := by
  refine ⟨TestFunction.mkCLM ℝ L hadd hsmul fun K hK => ?_, fun φ => rfl⟩
  obtain ⟨r, hr⟩ := K.isCompact.isBounded.subset_ball 0
  obtain ⟨A, hA⟩ := hb r
  let Λ : ContDiffMapSupportedIn ℂ ℝ ⊤ K →+ ℝ :=
    { toFun := fun f => L (TestFunction.ofSupportedIn hK f)
      map_zero' := by
        have := hsmul 0 0
        rw [zero_smul, zero_smul] at this
        exact this
      map_add' := fun f g => hadd (TestFunction.ofSupportedIn hK f) (TestFunction.ofSupportedIn hK g) }
  change Continuous Λ
  refine continuous_of_continuousAt_zero Λ ?_
  rw [ContinuousAt, map_zero]
  have h1 := (ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM (E := ℂ) (F := ℝ) (n := ⊤)
    (K := K) ℝ).continuous.norm.tendsto 0
  rw [map_zero, norm_zero] at h1
  have h2 := h1.const_mul A
  rw [mul_zero] at h2
  refine squeeze_zero_norm (fun f => ?_) h2
  refine hA _ ?_ _ fun z => ?_
  · intro z hz
    by_contra h
    exact hz (f.zero_on_compl fun h' => h (hr h'))
  · exact (ContDiffMapSupportedIn.toBoundedContinuousFunctionCLM ℝ f).norm_coe_le_norm z

theorem cov_bound (hD : IsOpen D) (hDH : D ⊆ H) (r : ℝ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ φ : TestOn upperHalfPlaneOpens, support φ ⊆ Metric.ball 0 r → ∀ M : ℝ, (∀ z, |φ z| ≤ M) →
      zeroGFFTestCov D φ φ ≤ A * M ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := N4_1Field.cov_le_sq r
  refine ⟨C * (volume (Metric.ball (0 : ℂ) r)).toReal, by positivity, fun φ hs M hM => ?_⟩
  refine (hC D hD hDH φ hs).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  have e1 : ∫ z in D, φ z ^ 2 ≤ ∫ z in Metric.ball (0 : ℂ) r, M ^ 2 := by
    rw [← integral_indicator hD.measurableSet, ← integral_indicator Metric.isOpen_ball.measurableSet]
    refine integral_mono_of_nonneg (Eventually.of_forall fun z =>
      indicator_nonneg (fun _ _ => sq_nonneg _) _) ?_ (Eventually.of_forall fun z => ?_)
    · exact (integrableOn_const (measure_ball_lt_top.ne)).integrable_indicator
        Metric.isOpen_ball.measurableSet
    · by_cases hz : z ∈ Metric.ball (0 : ℂ) r
      · rw [indicator_of_mem hz]
        refine indicator_apply_le' (fun _ => ?_) fun _ => sq_nonneg _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM z) 2
      · rw [indicator_of_notMem hz]
        refine indicator_apply_le' (fun _ => ?_) fun _ => le_rfl
        rw [notMem_support.1 fun h => hz (hs h)]
        simp
  refine e1.trans_eq ?_
  rw [setIntegral_const, smul_eq_mul]
  rfl

/-- Every vector of the energy space gives a distribution on `V`. -/
theorem exists_dist (hD : IsOpen D) (hDH : D ⊆ H) (hV : IsOpen V) (hVD : V ⊆ D)
    (e : GradSpace D) : ∃ T : DistOn ⟨V, hV⟩, ∀ φ : TestOn ⟨V, hV⟩,
      T φ = ⟪e, covVec D (testIncl ⟨V, hV⟩ upperHalfPlaneOpens φ)⟫ := by
  have hVH : (⟨V, hV⟩ : Opens ℂ) ≤ upperHalfPlaneOpens := hVD.trans hDH
  refine exists_dist_of_bound (U := ⟨V, hV⟩)
    (fun φ => ⟪e, covVec D (testIncl ⟨V, hV⟩ upperHalfPlaneOpens φ)⟫) (fun φ ψ => ?_)
    (fun c φ => ?_) fun r => ?_
  · rw [map_add, covVec_add hD hDH, inner_add_right]
  · rw [map_smul, covVec_smul hD hDH, inner_smul_right, smul_eq_mul]
  obtain ⟨A, hA0, hA⟩ := cov_bound hD hDH r
  refine ⟨‖e‖ * √A, fun φ hs M hM => ?_⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  refine (abs_inner_le hD hDH e _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← Real.sqrt_sq hM0, ← Real.sqrt_mul hA0]
  have hc := coe_testIncl hVH φ
  refine Real.sqrt_le_sqrt (hA _ ?_ M fun z => ?_)
  · rwa [hc]
  · rw [hc]; exact hM z

/-- The function which represents a vector orthogonal to the functions supported in `V`. -/
def Rep (D V : Set ℂ) (e : GradSpace D) (g : ℂ → ℝ) : Prop :=
  InnerProductSpace.HarmonicOnNhd g V ∧ ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ V →
    ⟪e, covVec D φ⟫ = ∫ x, g x * φ x

theorem exists_harm (hD : IsOpen D) (hDH : D ⊆ H) (hV : IsOpen V) (hVD : V ⊆ D)
    {e : GradSpace D} (he : e ∈ Perp D V) : ∃ g, Rep D V e g := by
  obtain ⟨T, hT⟩ := exists_dist hD hDH hV hVD e
  have hVH : (⟨V, hV⟩ : Opens ℂ) ≤ upperHalfPlaneOpens := hVD.trans hDH
  obtain ⟨g, hg, hTg⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero T fun f => by
    rw [hT]
    change ⟪e, covVec D (lapTest ⟨V, hV⟩ f)⟫ = 0
    rw [covVec_lapTest hVH hD hDH hVD]
    exact inner_grad f.2 he
  refine ⟨g, hg, fun φ hφ => ?_⟩
  have h1 := hT ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩
  rw [hTg] at h1
  have h2 : ⇑(testIncl ⟨V, hV⟩ upperHalfPlaneOpens
      (⟨φ, φ.contDiff, φ.hasCompactSupport, hφ⟩ : TestOn ⟨V, hV⟩)) = ⇑φ := coe_testIncl hVH _
  rw [h2] at h1
  exact h1.symm

end IGBlueprint.Lib.N11_1FinCov
