import IGBlueprint.Lib.N30_2CompletedMultiplier

/-! Smooth scalar truncation fixing zero preserves actual zero-boundary
support and contracts the Dirichlet energy by its Lipschitz constant. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2SmoothTruncation

open N30_2LocalEnergySpace

variable {η : ℝ → ℝ} {L : ℝ≥0}

/-- Composition with a smooth scalar function fixing zero preserves
compact support in any open set, including arbitrary holes. -/
theorem zeroSpace_comp {U : Set ℂ} {f : ℂ → ℝ} (hf : f ∈ zeroSpace U)
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hη0 : η 0 = 0) : η ∘ f ∈ zeroSpace U :=
  ⟨hη.comp hf.1,hf.2.1.comp_left hη0,(tsupport_comp_subset hη0 f).trans hf.2.2⟩

/-- Actual smooth scalar truncation in the original zero-boundary tests. -/
def truncTest {U : TopologicalSpace.Opens ℂ} (f : zsSub U)
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hη0 : η 0 = 0) : zsSub U :=
  ⟨η ∘ f.1,zeroSpace_comp f.2 hη hη0⟩

/-- Scalar Lipschitz composition contracts smooth Dirichlet energy. -/
theorem energy_comp_bound {U : Set ℂ} {f : ℂ → ℝ} (hf : f ∈ zeroSpace U)
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hη0 : η 0 = 0) (hL : LipschitzWith L η) :
    dirichletEnergyOn U (η ∘ f) ≤ (L : ℝ)^2*dirichletEnergyOn U f := by
  let g := η ∘ f
  have hg : g ∈ zeroSpace U := zeroSpace_comp hf hη hη0
  have hf1 : ContDiff ℝ 1 f := hf.1.of_le (by simp)
  have hfD : IntegrableOn (fun z => ‖fderiv ℝ f z‖^2) U := (isDNSpace_zeroSpace U).energy f hf
  have hgD : IntegrableOn (fun z => ‖fderiv ℝ g z‖^2) U := (isDNSpace_zeroSpace U).energy g hg
  have hnorm (z : ℂ) : ‖fderiv ℝ g z‖ ≤ (L : ℝ)*‖fderiv ℝ f z‖ := by
    dsimp only [g]
    have hηd : DifferentiableAt ℝ η (f z) := hη.differentiable (by simp) _
    have hfd : DifferentiableAt ℝ f z := hf1.differentiable one_ne_zero z
    rw [fderiv_comp z hηd hfd]
    have hderiv : ‖fderiv ℝ η (f z)‖ ≤ (L : ℝ) := norm_fderiv_le_of_lipschitz ℝ hL
    exact (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ η (f z)) (fderiv ℝ f z)).trans
      (mul_le_mul_of_nonneg_right hderiv (norm_nonneg _))
  have hbound : ∫ z in U, ‖fderiv ℝ g z‖^2 ≤ (L : ℝ)^2 * ∫ z in U, ‖fderiv ℝ f z‖^2 := by
    rw [← integral_const_mul]
    refine integral_mono hgD (hfD.const_mul _) fun z => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hnorm z) _
  change (2*Real.pi)⁻¹*(∫ z in U, ‖fderiv ℝ g z‖^2) ≤ (L : ℝ)^2*((2*Real.pi)⁻¹*(∫ z in U, ‖fderiv ℝ f z‖^2))
  calc
    _ ≤ (2*Real.pi)⁻¹*((L : ℝ)^2 * ∫ z in U, ‖fderiv ℝ f z‖^2) := mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = _ := by ring

/-- The same bound in the original smooth gradient features. -/
theorem norm_gradLin_truncTest {U : TopologicalSpace.Opens ℂ} (f : zsSub U)
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hη0 : η 0 = 0) (hL : LipschitzWith L η) :
    ‖gradLin U (truncTest f hη hη0)‖ ≤ (L : ℝ)*‖gradLin U f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
  rw [norm_gradLin_sq,mul_pow,norm_gradLin_sq]
  exact energy_comp_bound f.2 hη hη0 hL

/-- Smooth composition commutes with the actual local square L² map
on test functions. -/
theorem testSquareLin_truncTest {U : TopologicalSpace.Opens ℂ} (f : zsSub U)
    (hη : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) η) (hη0 : η 0 = 0) (hL : LipschitzWith L η)
    (a c l : ℝ) :
    testSquareLin U a c l (truncTest f hη hη0) = hL.compLp hη0 (testSquareLin U a c l f) := by
  apply Lp.ext
  filter_upwards [(test_memLp_square (truncTest f hη hη0) a c l).coeFn_toLp,
    (test_memLp_square f a c l).coeFn_toLp,hL.coeFn_compLp hη0 (testSquareLin U a c l f)] with z hz hw ht
  change testSquareLin U a c l (truncTest f hη hη0) z = _
  rw [ht]
  exact hz.trans (congrArg η hw).symm

end IGBlueprint.Lib.N30_2SmoothTruncation
