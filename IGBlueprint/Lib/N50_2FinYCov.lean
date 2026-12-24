import IGBlueprint.Lib.N50_2FinYBnk
import Mathlib.Analysis.Complex.Isometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Node 50.2, step `LowStep`: the covariance of the zero boundary field under a turn

`cov_iso`: the covariance is invariant under each linear isometry of the plane, for all functions and all sets. `green_rot`: the form for the turned ray.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N50_2Fin.LowY
open IGBlueprint IGBlueprint.Lib
open QuantumZipper (zeroGFFTestCov testMeasPos testMeasNeg dualCov dualNormSq zeroSpace dirichletEnergyOn)

variable (T : ℂ ≃ₗᵢ[ℝ] ℂ)

theorem energy_iso (U : Set ℂ) (f : ℂ → ℝ) : dirichletEnergyOn U (fun w => f (T w)) = dirichletEnergyOn (T '' U) f := by
  have h1 : ∀ z, ‖fderiv ℝ (fun w => f (T w)) z‖ = ‖fderiv ℝ f (T z)‖ := fun z => by
    have h := T.toContinuousLinearEquiv.comp_right_fderiv (f := f) (x := z)
    rw [show (fun w => f (T w)) = f ∘ T.toContinuousLinearEquiv from rfl, h]
    set A : ℂ →L[ℝ] ℝ := fderiv ℝ f (T z)
    refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_) (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_)
    · exact (A.le_opNorm (T v)).trans_eq (by rw [T.norm_map])
    · have h2 := (A.comp (T.toContinuousLinearEquiv : ℂ →L[ℝ] ℂ)).le_opNorm (T.symm v)
      rw [T.symm.norm_map] at h2
      refine le_trans (le_of_eq ?_) h2
      show ‖A v‖ = ‖A (T (T.symm v))‖
      rw [T.apply_symm_apply]
  unfold dirichletEnergyOn
  congr 1
  simp_rw [h1]
  have h2 : MeasurePreserving T (volume : Measure ℂ) volume := T.measurePreserving
  exact (h2.setIntegral_image_emb T.toHomeomorph.measurableEmbedding (fun y => ‖fderiv ℝ f y‖ ^ 2) U).symm

theorem space_iso {U : Set ℂ} {f : ℂ → ℝ} (hf : f ∈ zeroSpace (T '' U)) : (fun w => f (T w)) ∈ zeroSpace U := by
  obtain ⟨hc, hs, ht⟩ := hf
  refine ⟨hc.comp T.contDiff, hs.comp_homeomorph T.toHomeomorph, fun z hz => ?_⟩
  have h1 : T z ∈ tsupport f := tsupport_comp_subset_preimage f T.continuous hz
  obtain ⟨w, hw, e⟩ := ht h1
  exact T.injective e ▸ hw

theorem dual_le (U : Set ℂ) (μ : Measure ℂ) : dualNormSq (T '' U) (zeroSpace (T '' U)) (μ.map T) ≤ dualNormSq U (zeroSpace U) μ := by
  unfold dualNormSq
  refine iSup₂_le fun f hf => ?_
  have hg : (fun w => f (T w)) ∈ {g ∈ zeroSpace U | 0 < dirichletEnergyOn U g} :=
    ⟨space_iso T hf.1, by rw [energy_iso]; exact hf.2⟩
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun g (_ : g ∈ {g ∈ zeroSpace U | 0 < dirichletEnergyOn U g}) =>
    ENNReal.ofReal ((∫ x, g x ∂μ) ^ 2 / dirichletEnergyOn U g)) _ hg)
  rw [show ∫ x, f x ∂(μ.map T) = ∫ x, f (T x) ∂μ from T.toHomeomorph.measurableEmbedding.integral_map f, energy_iso]

theorem dual_iso (U : Set ℂ) (μ : Measure ℂ) : dualNormSq (T '' U) (zeroSpace (T '' U)) (μ.map T) = dualNormSq U (zeroSpace U) μ := by
  refine le_antisymm (dual_le T U μ) ?_
  have h := dual_le T.symm (T '' U) (μ.map T)
  have e1 : T.symm '' (T '' U) = U := by rw [image_image]; simp
  have e2 : (μ.map T).map T.symm = μ := by
    rw [Measure.map_map T.symm.continuous.measurable T.continuous.measurable, show T.symm ∘ T = id from funext fun x => T.symm_apply_apply x, Measure.map_id]
  rwa [e1, e2] at h

theorem dualCov_iso (U : Set ℂ) (μ ν : Measure ℂ) :
    dualCov (T '' U) (zeroSpace (T '' U)) (μ.map T) (ν.map T) = dualCov U (zeroSpace U) μ ν := by
  unfold dualCov
  rw [← Measure.map_add _ _ T.continuous.measurable, dual_iso, dual_iso, dual_iso]

theorem dens_iso (g : ℂ → ℝ≥0∞) : (volume.withDensity fun z => g (T z)).map T = volume.withDensity g := by
  ext s hs
  rw [Measure.map_apply T.continuous.measurable hs, withDensity_apply _ (T.continuous.measurable hs), withDensity_apply _ hs]
  exact T.measurePreserving.setLIntegral_comp_preimage_emb T.toHomeomorph.measurableEmbedding g s

/-- **The covariance is invariant under a linear isometry.** -/
theorem cov_iso (U : Set ℂ) (φ ψ : ℂ → ℝ) : zeroGFFTestCov U (fun z => φ (T z)) (fun z => ψ (T z)) = zeroGFFTestCov (T '' U) φ ψ := by
  have hp : ∀ χ : ℂ → ℝ, (testMeasPos fun z => χ (T z)).map T = testMeasPos χ := fun χ => dens_iso T fun z => ENNReal.ofReal (χ z)
  have hn : ∀ χ : ℂ → ℝ, (testMeasNeg fun z => χ (T z)).map T = testMeasNeg χ := fun χ => dens_iso T fun z => ENNReal.ofReal (-χ z)
  unfold zeroGFFTestCov
  simp only [← hp φ, ← hp ψ, ← hn φ, ← hn ψ, dualCov_iso]

/-- The turn as an isometry. -/
def tn (α : ℝ) : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp α)

theorem tn_apply (α : ℝ) (z : ℂ) : tn α z = cis α * z := by
  rw [tn, rotation_apply, Circle.coe_exp]; rfl

theorem green_rot (e : PlaneRay) (s α : ℝ) (φ : PlaneTest) :
    greenCov (e.outside s) (N24_5.push (cis_ne (-α)) φ) (N24_5.push (cis_ne (-α)) φ) = greenCov ((rot α e).outside s) φ φ := by
  have h1 : (N24_5.push (cis_ne (-α)) φ : ℂ → ℝ) = fun z => φ (tn α z) := by
    funext z
    rw [N24_5.push_apply, ArcNonconstancy.norm_cis, one_pow, div_one, tn_apply]
    congr 1
    rw [div_eq_iff (cis_ne _), mul_right_comm, cis_mul_neg, one_mul]
  have h2 : tn α '' e.outside s = (rot α e).outside s := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩; rw [tn_apply]; exact (out_rot e α s x).2 hx
    · exact fun hz => ⟨cis (-α) * z, (out_rot e α s _).1 (by rwa [back]), by rw [tn_apply, back]⟩
  rw [h1, ← h2]
  exact cov_iso (tn α) _ _ _

end IGBlueprint.Lib.N50_2Fin.LowY
