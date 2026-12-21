import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Capacity
import IGBlueprint.Lib.N2_2PTest
import IGBlueprint.Lib.N25_2Markov

/-! The frozen proper-domain plate projection is the actual ambient
covariance distribution of the compact plateau's Laplacian test. Its
small-annulus pairing is bounded by the square root of the surviving
Green variance times a fixed full-domain energy constant. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
open IGBlueprint QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm

namespace IGBlueprint.Lib.N30_2PlateProjection

open N30_2EnergyDistribution N30_2AmbientCov

/-- The actual smooth Laplacian test is the frozen normalized negative
Laplacian of a compact smooth function. -/
theorem cmTestOn_eq_negLap {U : Window} (f : zsSub U) (z : ℂ) : cmTestOn f z = negLap f.1 z := by
  rw [cmTestOn_apply,cmTest_apply,N2_2Integrand.negLap_eq (f.2.1.of_le (by simp))]
  rfl

/-- The frozen choice of plate projection has a genuine distribution
witness, even for ambient tests crossing a compact hole. -/
theorem plateProj_apply {U : Window} (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U)
    {K : Set ℂ} (hK : IsClosed K) (g : zsSub U) (φ : Test U) :
    plateProj U K g.1 φ = greenCov (points U \ K) (negLap g.1) φ := by
  let A : Window := ⟨(U : Set ℂ) \ K,U.isOpen.sdiff hK⟩
  let ψ : Test U := cmTestOn g
  have hψ : (ψ : ℂ → ℝ) = negLap g.1 := funext (cmTestOn_eq_negLap g)
  have hAU : A ≤ U := sdiff_subset
  have hspec : ∀ φ : Test U, ambientCovDist hUne hU (A := A) hAU ψ φ = greenCov (points U \ K) (negLap g.1) φ := by
    intro χ
    rw [ambientCovDist_apply hUne hU hAU]
    change greenCov (points U \ K) (ψ : ℂ → ℝ) χ = _
    rw [hψ]
  exact Classical.epsilon_spec (p := fun v : Fld U => ∀ φ : Test U, v φ = greenCov (points U \ K) (negLap g.1) φ)
    ⟨_,hspec⟩ φ

/-- The plate projection pairing is small whenever the surviving
ambient test variance is small. -/
theorem abs_plateProj_le {U : Window} (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U)
    {K : Set ℂ} (hK : IsClosed K) (g : zsSub U) (φ : Test U) :
    |plateProj U K g.1 φ| ≤ Real.sqrt (greenCov (points U \ K) φ φ) * ‖N30_2MultiplierRiesz.testVector (cmTestOn g)‖ := by
  let A : Window := ⟨(U : Set ℂ) \ K,U.isOpen.sdiff hK⟩
  let ψ := cmTestOn g
  have hψ : (ψ : ℂ → ℝ) = negLap g.1 := funext (cmTestOn_eq_negLap g)
  rw [plateProj_apply hUne hU hK g φ,← hψ]
  change |zeroGFFTestCov A ψ φ| ≤ Real.sqrt (zeroGFFTestCov A φ φ)*‖N30_2MultiplierRiesz.testVector ψ‖
  rw [ambient_cov_eq_inner hU sdiff_subset ψ φ,ambient_cov_eq_inner hU sdiff_subset φ φ,real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg _)]
  have hvar := (ambient_cov_bounds hU (show (A : Set ℂ) ⊆ U from sdiff_subset) ψ).2
  rw [ambient_cov_eq_inner hU sdiff_subset ψ ψ,zeroGFFTestCov_eq_inner hU,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hvar
  have hn : ‖ambientRiesz A ψ‖ ≤ ‖N30_2MultiplierRiesz.testVector ψ‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hvar
  exact (abs_real_inner_le_norm _ _).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hn (norm_nonneg _))

/-- The frozen plateau increment pairs to nearly one on any mass-one
compact test supported in the region where the original plateau is
one. The error is controlled by the surviving variance. -/
theorem abs_plateU_eval_sub_one_le {U : Window} (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U)
    {K : Set ℂ} (hK : IsClosed K) (g : zsSub U) (φ : Test U)
    (hφ : ∫ z, φ z = 1) (hplateau : EqOn g.1 (fun _ => 1) (tsupport φ)) :
    |plateU U K g.1 φ-1| ≤ Real.sqrt (greenCov (points U \ K) φ φ) * ‖N30_2MultiplierRiesz.testVector (cmTestOn g)‖ := by
  have hloc : LocallyIntegrableOn g.1 (points U) := g.2.1.continuous.continuousOn.locallyIntegrableOn U.isOpen.measurableSet
  have hr : regular U g.1 φ = 1 := by
    rw [N25_2.regular_apply hloc,← hφ]
    congr 1
    funext z
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · rw [hplateau hz,one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]
  change |regular U g.1 φ-plateProj U K g.1 φ-1| ≤ _
  rw [hr,show 1-plateProj U K g.1 φ-1 = -(plateProj U K g.1 φ) by ring,abs_neg]
  exact abs_plateProj_le hUne hU hK g φ

end IGBlueprint.Lib.N30_2PlateProjection
