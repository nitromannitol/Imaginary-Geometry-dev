import IGBlueprint.Lib.N30_2LocalEnergySpace
import IGBlueprint.Lib.N30_2GridEnergy

/-! Restrict the existing completed Dirichlet gradient to a planar
measurable set, with its actual normalized energy and zero extension.
The restriction is defined even on sets intersecting arbitrary holes. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

namespace IGBlueprint.Lib.N30_2LocalGradient

open N30_2LocalEnergySpace N30_2GridEnergy

/-- The original smooth zero-boundary tests have finite gradient
energy on every measurable subset of the plane. -/
theorem isDNSpace_on (U K : Set ℂ) : IsDNSpace K (zeroSpace U) where
  smooth := (isDNSpace_zeroSpace U).smooth
  energy f hf := ((isDNSpace_zeroSpace univ).energy f ⟨hf.1,hf.2.1,subset_univ _⟩).mono_set (subset_univ _)
  zero_mem := (isDNSpace_zeroSpace U).zero_mem
  add_mem := (isDNSpace_zeroSpace U).add_mem
  smul_mem := (isDNSpace_zeroSpace U).smul_mem

/-- Restrict a smooth gradient feature to the indicated physical set. -/
def testGradOn (U : TopologicalSpace.Opens ℂ) (K : Set ℂ) : zsSub U →ₗ[ℝ] GradSpace K where
  toFun f := gradFeat K f.1
  map_add' f g := gradFeat_add (isDNSpace_on U K) f.2 g.2
  map_smul' t f := gradFeat_smul (isDNSpace_on U K) t f.2

/-- The restricted gradient feature has its genuine local energy. -/
theorem norm_testGradOn_sq {U : TopologicalSpace.Opens ℂ} (K : Set ℂ) (f : zsSub U) :
    ‖testGradOn U K f‖^2 = dirichletEnergyOn K f.1 :=
  norm_gradFeat_sq ((isDNSpace_on U K).smooth _ f.2) ((isDNSpace_on U K).energy _ f.2)

/-- Zero extension makes every local gradient restriction bounded by
the whole original gradient norm. -/
theorem norm_testGradOn_le {U : TopologicalSpace.Opens ℂ} (K : Set ℂ) (f : zsSub U) :
    ‖testGradOn U K f‖ ≤ ‖gradLin U f‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  rw [norm_testGradOn_sq,norm_gradLin_sq,dirichletEnergyOn,dirichletEnergyOn,← derivative_sq_integral_eq f.2]
  have hfull : Integrable (fun z => ‖fderiv ℝ f.1 z‖^2) := by
    have h := (isDNSpace_on (U : Set ℂ) univ).energy _ f.2
    simpa only [integrableOn_univ] using h
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hfull (ae_of_all _ fun _ => sq_nonneg _)) (by positivity)

/-- The true local gradient map, extended through the existing dense
Dirichlet gradient features. -/
def localGrad (U : TopologicalSpace.Opens ℂ) (K : Set ℂ) :
    gradClosure U (zeroSpace U) →L[ℝ] GradSpace K :=
  (testGradOn U K).extendOfNorm (gradLin U)

theorem localGrad_gradLin {U : TopologicalSpace.Opens ℂ} (K : Set ℂ) (f : zsSub U) :
    localGrad U K (gradLin U f) = testGradOn U K f :=
  LinearMap.extendOfNorm_eq (denseRange_gradLin U) ⟨1,fun g => by simpa only [one_mul] using norm_testGradOn_le K g⟩ f

theorem norm_localGrad_le {U : TopologicalSpace.Opens ℂ} (K : Set ℂ) (v : gradClosure U (zeroSpace U)) :
    ‖localGrad U K v‖ ≤ ‖v‖ := by
  have h := LinearMap.norm_extendOfNorm_apply_le (f := testGradOn U K) (e := gradLin U)
    (denseRange_gradLin U) 1 (fun g => by simpa only [one_mul] using norm_testGradOn_le K g) v
  simpa only [localGrad,one_mul] using h

end IGBlueprint.Lib.N30_2LocalGradient
