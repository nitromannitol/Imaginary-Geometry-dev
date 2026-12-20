import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N30_2WeightedLocal

/-! The complete cutoff identity, including the weak harmonicity term,
extends by continuity to every vector in the Dirichlet completion. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2CutoffPolarization

open N30_2CompletedMultiplier N30_2LocalEnergySpace N30_2CutoffIdentity N30_2WeightedLocal N30_2PlanarSquare

/-- Product-rule energy identity on actual smooth tests before the
weak harmonicity term is set to zero. -/
theorem smooth_cutoff_energy_identity {U : Set ℂ} {f ψ : ℂ → ℝ}
    (hf : f ∈ zeroSpace U) (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) :
    dirichletEnergyOn U (fun z => ψ z*f z) =
      (2*Real.pi)⁻¹*(∫ z in U, f z^2*‖fderiv ℝ ψ z‖^2) +
        ⟪gradFeat U f,gradFeat U (fun z => ψ z^2*f z)⟫ := by
  let g (z : ℂ) := ψ z^2*f z
  have hψ2 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun z => ψ z^2) := hψ.pow 2
  have hg : g ∈ zeroSpace U := N30_2TwiceCutoff.mul_zeroSpace hf hψ2
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  have hg1 : ContDiff ℝ 1 g := hg.1.of_le (by simp)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hfM := memLp_gradVal hf1 ((isDNSpace_zeroSpace U).energy _ hf)
  have hgM := memLp_gradVal hg1 ((isDNSpace_zeroSpace U).energy _ hg)
  have hfsqK : HasCompactSupport (fun z => f z^2) := hf.2.1.comp_left (g := fun x : ℝ => x^2) (by norm_num)
  have h1 : IntegrableOn (fun z => f z^2*‖fderiv ℝ ψ z‖^2) U :=
    ((hf1.continuous.pow 2).mul ((hψ1.continuous_fderiv one_ne_zero).norm.pow 2)).integrable_of_hasCompactSupport
      hfsqK.mul_right |>.integrableOn
  have hfD : Continuous (fderiv ℝ f) := hf1.continuous_fderiv one_ne_zero
  have hgD : Continuous (fderiv ℝ g) := hg1.continuous_fderiv one_ne_zero
  have hfDK (w : ℂ) : HasCompactSupport (fun z => fderiv ℝ f z w) :=
    (hf.2.1.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℂ →L[ℝ] ℝ => L w) (by simp)
  have h2 : IntegrableOn (gradInner f g) U := by
    unfold gradInner
    exact (((hfD.clm_apply continuous_const).mul (hgD.clm_apply continuous_const)).add
      ((hfD.clm_apply continuous_const).mul (hgD.clm_apply continuous_const))).integrable_of_hasCompactSupport
      (((hfDK 1).mul_right).add ((hfDK Complex.I).mul_right)) |>.integrableOn
  change _ = _ + ⟪gradFeat U f,gradFeat U g⟫
  rw [LQGMetric.HeatSq.inner_gradFeat_eq hfM hgM,dirichletEnergyOn]
  simp_rw [pointwise_cutoff_identity (hψ1.differentiable one_ne_zero) (hf1.differentiable one_ne_zero)]
  change (2*Real.pi)⁻¹*(∫ z in U, f z^2*‖fderiv ℝ ψ z‖^2+gradInner f g z) = _
  rw [integral_add h1 h2,mul_add]

/-- Squaring a bounded smooth cutoff preserves compact gradient
support and gives the derivative bound `2 P L`. -/
theorem squared_cutoff_bounds {ψ : ℂ → ℝ} (hψ : Differentiable ℝ ψ)
    {P L : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) (hval : ∀ z, |ψ z| ≤ P)
    (hgrad : ∀ z, ‖fderiv ℝ ψ z‖ ≤ L) {K : Set ℂ} (hsupp : ∀ z ∉ K, fderiv ℝ ψ z = 0) :
    (∀ z, |ψ z^2| ≤ P^2) ∧ (∀ z, ‖fderiv ℝ (fun w => ψ w^2) z‖ ≤ 2*P*L) ∧
      ∀ z ∉ K, fderiv ℝ (fun w => ψ w^2) z = 0 := by
  constructor
  · intro z
    rw [abs_pow]
    exact (sq_le_sq₀ (abs_nonneg _) hP).2 (hval z)
  constructor
  · intro z
    rw [fderiv_fun_pow 2 (hψ z),norm_smul,Real.norm_eq_abs]
    norm_num only [Nat.cast_ofNat,pow_one,nsmul_eq_mul,smul_eq_mul,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hval z) (by norm_num : (0 : ℝ) ≤ 2)) (hgrad z) (norm_nonneg _) (mul_nonneg (by norm_num) hP)
  · intro z hz
    rw [fderiv_fun_pow 2 (hψ z),hsupp z hz,smul_zero]

/-- Exact product-rule identity in the actual completed Greenian
Dirichlet space. This is obtained by continuous extension of the full
identity rather than by approximating with smooth harmonic vectors. -/
theorem completed_cutoff_energy_identity {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {a c l : ℝ} (hl : 0 < l) (φ : TestOn U) (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l)
    (hφone : ∫ z, φ z = 1) {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ)
    {P L : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L) (hval : ∀ z, |ψ z| ≤ P)
    (hgrad : ∀ z, ‖fderiv ℝ ψ z‖ ≤ L) (hsupp : ∀ z ∉ meshSquare a c l, fderiv ℝ ψ z = 0)
    (v : gradClosure U (zeroSpace U)) :
    let w (z : ℂ) := ‖fderiv ℝ ψ z‖
    let hw : Continuous w := (hψ.continuous_fderiv (by simp)).norm
    let ψ₂ (z : ℂ) := ψ z^2
    let hψ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₂ := hψ.pow 2
    ‖mulGrad U ψ hψ v‖^2 = (2*Real.pi)⁻¹*‖weightedLocal U a c l w hw v‖^2 +
      ⟪v,mulGrad U ψ₂ hψ₂ v⟫ := by
  let w (z : ℂ) := ‖fderiv ℝ ψ z‖
  have hw : Continuous w := (hψ.continuous_fderiv (by simp)).norm
  let ψ₂ (z : ℂ) := ψ z^2
  have hψ₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₂ := hψ.pow 2
  obtain ⟨hv₂,hg₂,hs₂⟩ := squared_cutoff_bounds (hψ.differentiable (by simp)) hP hL hval hgrad hsupp
  change ‖mulGrad U ψ hψ v‖^2 = (2*Real.pi)⁻¹*‖weightedLocal U a c l w hw v‖^2 +
    ⟪v,mulGrad U ψ₂ hψ₂ v⟫
  refine (denseRange_gradLin U).induction_on v ?_ (fun f => ?_)
  · exact isClosed_eq (((mulGrad U ψ hψ).continuous.norm).pow 2)
      ((continuous_const.mul (((weightedLocal U a c l w hw).continuous.norm).pow 2)).add
        (continuous_id.inner (mulGrad U ψ₂ hψ₂).continuous))
  · rw [mulGrad_gradLin hU hl φ hφK hφone hψ hP hL hval hgrad hsupp,
      mulGrad_gradLin hU hl φ hφK hφone hψ₂ (sq_nonneg P) (by positivity) hv₂ hg₂ hs₂,
      weightedLocal_gradLin hU hl φ hφK hφone hw hL (fun z => by simpa only [w,abs_of_nonneg (norm_nonneg _)] using hgrad z),
      norm_gradLin_sq,norm_testWeightedLin_sq]
    change dirichletEnergyOn U (fun z => ψ z*f.1 z) =
      (2*Real.pi)⁻¹*(∫ z in meshSquare a c l, (w z*f.1 z)^2) +
        ⟪gradFeat U f.1,gradFeat U (fun z => ψ₂ z*f.1 z)⟫
    rw [smooth_cutoff_energy_identity f.2 hψ]
    have hInt : (∫ z in (U : Set ℂ), f.1 z^2*‖fderiv ℝ ψ z‖^2) =
        ∫ z in meshSquare a c l, (w z*f.1 z)^2 := by
      have hu : ∫ z in (U : Set ℂ), f.1 z^2*‖fderiv ℝ ψ z‖^2 = ∫ z, f.1 z^2*‖fderiv ℝ ψ z‖^2 := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        have h0 : f.1 z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (f.2.2.2 h))
        rw [h0,zero_pow two_ne_zero,zero_mul]
      have hk : ∫ z in meshSquare a c l, f.1 z^2*‖fderiv ℝ ψ z‖^2 = ∫ z, f.1 z^2*‖fderiv ℝ ψ z‖^2 := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        rw [hsupp z hz,norm_zero,zero_pow two_ne_zero,mul_zero]
      rw [hu,← hk]
      apply integral_congr_ae
      filter_upwards with z
      dsimp [w]
      ring
    rw [hInt]

end IGBlueprint.Lib.N30_2CutoffPolarization
