import QuantumZipper.Proofs.GFF.K3.DualNorm
import LQGMetric.Field.HeatKernelSquareGreen6

/-! The cutoff energy identity in the original-boundary paragraph of
30.2, first on genuine smooth Dirichlet tests. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3

namespace IGBlueprint.Lib.N30_2CutoffIdentity

/-- The differential product rule cancels the mixed gradient terms
when testing harmonicity with the squared cutoff. -/
theorem pointwise_cutoff_identity {ψ v : ℂ → ℝ} (hψ : Differentiable ℝ ψ)
    (hv : Differentiable ℝ v) (z : ℂ) :
    ‖fderiv ℝ (fun w => ψ w * v w) z‖ ^ 2 =
      v z ^ 2 * ‖fderiv ℝ ψ z‖ ^ 2 + gradInner v (fun w => ψ w ^ 2 * v w) z := by
  rw [norm_sq_clm_complex,norm_sq_clm_complex]
  unfold gradInner
  have hψ2 : DifferentiableAt ℝ (fun w => ψ w ^ 2) z := (hψ z).pow 2
  rw [fderiv_fun_mul (hψ z) (hv z),fderiv_fun_mul hψ2 (hv z),fderiv_fun_pow 2 (hψ z)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,Nat.cast_ofNat,pow_one]
  ring

/-- The squared cutoff times a zero-boundary test is a zero-boundary
test supported where the cutoff is supported. -/
theorem squared_cutoff_test {U B : Set ℂ} {ψ v : ℂ → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hsupp : tsupport ψ ⊆ B)
    (hv : v ∈ zeroSpace U) : (fun z => (ψ z * ψ z) * v z) ∈ zeroSpace (U ∩ B) := by
  refine ⟨(hψ.mul hψ).mul hv.1,hv.2.1.mul_left,?_⟩
  exact subset_inter (tsupport_mul_subset_right.trans hv.2.2)
    (tsupport_mul_subset_left.trans (tsupport_mul_subset_left.trans hsupp))

/-- The cutoff identity on actual smooth tests, for an arbitrary
Greenian or non-Greenian open domain, using the weak harmonicity
pairing in the indicated open neighborhood. -/
theorem energy_cutoff_identity {U B : Set ℂ} {ψ v : ℂ → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hsupp : tsupport ψ ⊆ B)
    (hv : v ∈ zeroSpace U)
    (horth : ∀ φ ∈ zeroSpace (U ∩ B), ∫ z in U, gradInner v φ z = 0) :
    dirichletEnergyOn U (fun z => ψ z * v z) =
      (2*Real.pi)⁻¹ * ∫ z in U, v z ^ 2 * ‖fderiv ℝ ψ z‖ ^ 2 := by
  let φ : ℂ → ℝ := fun z => ψ z ^ 2 * v z
  have hφ : φ ∈ zeroSpace (U ∩ B) := by
    simpa only [φ,pow_two] using squared_cutoff_test hψ hsupp hv
  have hweak := horth φ hφ
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hv1 : ContDiff ℝ 1 v := hv.1.of_le (by simp)
  have hφ1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have hvc : Continuous v := hv1.continuous
  have hvcK : HasCompactSupport (fun z => v z ^ 2) := hv.2.1.comp_left (g := fun z : ℝ => z^2) (by norm_num)
  have h1 : IntegrableOn (fun z => v z ^ 2 * ‖fderiv ℝ ψ z‖ ^ 2) U :=
    ((hvc.pow 2).mul ((hψ1.continuous_fderiv one_ne_zero).norm.pow 2)).integrable_of_hasCompactSupport
      hvcK.mul_right |>.integrableOn
  have hvD : Continuous (fderiv ℝ v) := hv1.continuous_fderiv one_ne_zero
  have hφD : Continuous (fderiv ℝ φ) := hφ1.continuous_fderiv one_ne_zero
  have hvK : HasCompactSupport (fderiv ℝ v) := hv.2.1.fderiv (𝕜 := ℝ)
  have hvK' (a : ℂ) : HasCompactSupport (fun z => fderiv ℝ v z a) :=
    hvK.comp_left (g := fun f : ℂ →L[ℝ] ℝ => f a) (by simp)
  have h2 : IntegrableOn (gradInner v φ) U := by
    unfold gradInner
    exact (((hvD.clm_apply continuous_const).mul (hφD.clm_apply continuous_const)).add
      ((hvD.clm_apply continuous_const).mul (hφD.clm_apply continuous_const))).integrable_of_hasCompactSupport
      (((hvK' 1).mul_right).add ((hvK' Complex.I).mul_right)) |>.integrableOn
  unfold dirichletEnergyOn
  simp_rw [pointwise_cutoff_identity (hψ1.differentiable one_ne_zero) (hv1.differentiable one_ne_zero)]
  change (2*Real.pi)⁻¹ * (∫ z in U, v z^2*‖fderiv ℝ ψ z‖^2 + gradInner v φ z) = _
  rw [integral_add h1 h2,hweak,add_zero]

/-- The same cutoff identity follows from orthogonality in the actual
Dirichlet gradient space, with the frozen normalization of energy. -/
theorem energy_cutoff_identity_of_grad_orthogonal {U B : Set ℂ} {ψ v : ℂ → ℝ}
    (hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ) (hsupp : tsupport ψ ⊆ B)
    (hv : v ∈ zeroSpace U)
    (horth : ∀ φ ∈ zeroSpace (U ∩ B), ⟪gradFeat U v,gradFeat U φ⟫ = 0) :
    dirichletEnergyOn U (fun z => ψ z * v z) =
      (2*Real.pi)⁻¹ * ∫ z in U, v z ^ 2 * ‖fderiv ℝ ψ z‖ ^ 2 := by
  apply energy_cutoff_identity hψ hsupp hv
  intro φ hφ
  have hφU : φ ∈ zeroSpace U := ⟨hφ.1,hφ.2.1,hφ.2.2.trans inter_subset_left⟩
  have h := horth φ hφ
  have hv1 : ContDiff ℝ 1 v := hv.1.of_le (by simp)
  have hφ1 : ContDiff ℝ 1 φ := hφU.1.of_le (by simp)
  have hmv := memLp_gradVal (D := U) hv1
    ((isDNSpace_zeroSpace U).energy _ hv)
  have hmφ := memLp_gradVal (D := U) hφ1
    ((isDNSpace_zeroSpace U).energy _ hφU)
  rw [LQGMetric.HeatSq.inner_gradFeat_eq hmv hmφ] at h
  exact (mul_eq_zero.mp h).resolve_left (by positivity)

end IGBlueprint.Lib.N30_2CutoffIdentity
