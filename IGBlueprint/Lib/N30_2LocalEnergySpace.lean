import IGBlueprint.Lib.N30_2GreenLocalL2
import LQGMetric.Field.MarkovZB

/-! Extend ordinary square restrictions to the actual completed
Dirichlet energy space using the anchor estimate. The construction
uses the existing gradient completion and dense smooth test map. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2LocalEnergySpace

open N30_2PlanarSquare N30_2MeanAnchor

/-- Smooth zero-boundary tests are locally square integrable on a
finite mesh square, including their zero extensions over holes. -/
theorem test_memLp_square {U : TopologicalSpace.Opens ℂ} (f : zsSub U) (a c l : ℝ) :
    MemLp (fun z => f.1 z) 2 (volume.restrict (meshSquare a c l)) := by
  have hf : f.1 ∈ zeroSpace (U : Set ℂ) := f.2
  apply (memLp_two_iff_integrable_sq hf.1.continuous.aestronglyMeasurable).2
  exact integrableOn_meshSquare (hf.1.continuous.pow 2) a c l

/-- The square restriction map on smooth zero-boundary tests. -/
def testSquareLin (U : TopologicalSpace.Opens ℂ) (a c l : ℝ) :
    zsSub U →ₗ[ℝ] Lp ℝ 2 (volume.restrict (meshSquare a c l)) where
  toFun f := (test_memLp_square f a c l).toLp _
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ => rfl)
  map_smul' t f := by
    rw [RingHom.id_apply,← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (Eventually.of_forall fun _ => rfl)

/-- The norm of the actual smooth restriction is its square integral. -/
theorem norm_testSquareLin_sq {U : TopologicalSpace.Opens ℂ} (f : zsSub U) (a c l : ℝ) :
    ‖testSquareLin U a c l f‖^2 = ∫ z in meshSquare a c l, (f.1 z)^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(test_memLp_square f a c l).coeFn_toLp] with z hz
  change ⟪(test_memLp_square f a c l).toLp _ z,(test_memLp_square f a c l).toLp _ z⟫ = _
  rw [hz,RCLike.inner_apply,conj_trivial,pow_two]

/-- The norm of the existing gradient representative is precisely the
normalized Dirichlet energy. -/
theorem norm_gradLin_sq {U : TopologicalSpace.Opens ℂ} (f : zsSub U) :
    ‖gradLin U f‖^2 = dirichletEnergyOn U f.1 := by
  have hf : f.1 ∈ zeroSpace (U : Set ℂ) := f.2
  exact norm_gradFeat_sq ((isDNSpace_zeroSpace U).smooth _ hf) ((isDNSpace_zeroSpace U).energy _ hf)

/-- The unique continuous extension of the local square restriction
from the existing dense gradient features. -/
def localSquareL2 (U : TopologicalSpace.Opens ℂ) (a c l : ℝ) :
    gradClosure U (zeroSpace U) →L[ℝ] Lp ℝ 2 (volume.restrict (meshSquare a c l)) :=
  (testSquareLin U a c l).extendOfNorm (gradLin U)

/-- Under the actual Greenian anchor bound, restriction is bounded in
the Dirichlet norm and agrees with every smooth test. -/
theorem localSquareL2_gradLin {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {a c l : ℝ} (hl : 0 < l) (φ : TestOn U)
    (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l) (hφone : ∫ z, φ z = 1) (f : zsSub U) :
    localSquareL2 U a c l (gradLin U f) = testSquareLin U a c l f := by
  obtain ⟨C,hC,hbound⟩ := N30_2GreenLocalL2.exists_local_L2_energy_bound hU hl φ hφK hφone
  have hnorm (g : zsSub U) : ‖testSquareLin U a c l g‖ ≤ Real.sqrt C * ‖gradLin U g‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [norm_testSquareLin_sq,mul_pow,Real.sq_sqrt hC,norm_gradLin_sq]
    exact hbound g.1 g.2
  exact LinearMap.extendOfNorm_eq (denseRange_gradLin U) ⟨Real.sqrt C,hnorm⟩ f

/-- The completed local square restriction is an actual L²-valued
continuous linear map with the same pointwise smooth approximation
property, uniformly for any other test on the same domain. -/
theorem localSquareL2_exists_bound {U : TopologicalSpace.Opens ℂ} (hU : ZBAdmissible U)
    {a c l : ℝ} (hl : 0 < l) (φ : TestOn U)
    (hφK : tsupport (φ : ℂ → ℝ) ⊆ meshSquare a c l) (hφone : ∫ z, φ z = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : gradClosure U (zeroSpace U), ‖localSquareL2 U a c l v‖ ≤ C*‖v‖ := by
  obtain ⟨C,hC,hbound⟩ := N30_2GreenLocalL2.exists_local_L2_energy_bound hU hl φ hφK hφone
  have hnorm (g : zsSub U) : ‖testSquareLin U a c l g‖ ≤ Real.sqrt C * ‖gradLin U g‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).1
    rw [norm_testSquareLin_sq,mul_pow,Real.sq_sqrt hC,norm_gradLin_sq]
    exact hbound g.1 g.2
  exact ⟨Real.sqrt C,Real.sqrt_nonneg _,LinearMap.norm_extendOfNorm_apply_le (denseRange_gradLin U) _ hnorm⟩

end IGBlueprint.Lib.N30_2LocalEnergySpace
