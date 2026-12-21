import IGBlueprint.Lib.N21_1DiskCovLinear
import IGBlueprint.Lib.N21_1DiskHarmonicAE

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Metric Complex
open scoped RealInnerProductSpace
open Laplacian
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_1Pair N2_2Integrand
open LQGMetric LQGMetric.MarkovZB QuantumZipper InteractingSLE

/-- The fixed translation from the disk to an upper-half-plane disk
commutes with the normalized Dirichlet test. -/
theorem diskTestShift_dirTest (v : DiskTest) : diskTestShift (dirTest v)=dirTest (diskTestShift v) := by
  ext z
  change dirTest v (z-2*I)=dirTest (diskTestShift v) z
  rw [(disk_dirTest_spec v).1,dirTest_eq_lapTest (diskTestShift v) le_rfl (diskTestShift v).tsupport_subset,
    coe_lapTest le_rfl,negLap_eq (v.contDiff.of_le (by simp))]
  change -(2*Real.pi)⁻¹*Δ (⇑v) (z-2*I)= -(2*Real.pi)⁻¹*Δ (fun w:ℂ=>v (w-2*I)) z
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    iteratedFDeriv_comp_sub]

/-- Dirichlet inner products are unchanged by the same fixed
translation, extending the support in the upper half-plane by zero. -/
theorem disk_dirPair_shift (v w : DiskTest) :
    dirPair (points dWin) v w=dirPair (points hWin) (diskTestShift v) (diskTestShift w) := by
  have he (φ : DiskTest) : energy (points hWin) (diskTestShift φ)=energy (points dWin) φ := by
    let T:=(fun z:ℂ=>z-2*I) ⁻¹' D
    have hT : T⊆H:=disk_translate_subset_halfPlane (O:=D) subset_rfl
    have hSupp : tsupport (diskTestShift φ : ℂ→ℝ)⊆T := by
      intro z hz
      change z-2*I∈D
      rw [←points_diskWin]
      exact φ.tsupport_subset (tsupport_comp_subset_preimage φ (continuous_sub_right (2*I)) hz)
    rw [energy_eq_of_tsupport_subset (hSupp.trans hT),←energy_eq_of_tsupport_subset hSupp,points_diskWin]
    simpa [T,sub_eq_add_neg,diskTestShift] using WholeField.dirichletEnergyOn_comp_add (-(2*I)) D (⇑φ)
  unfold dirPair
  rw [←show (diskTestShift (v+w):ℂ→ℝ)=(diskTestShift v:ℂ→ℝ)+(diskTestShift w:ℂ→ℝ) from rfl,
    he (v+w),he v,he w]
  rfl

/-- The covariance Dirichlet pairings on a disk residual are the
orthogonal Dirichlet pairings of the original compact tests. -/
theorem disk_cov_dirTest {A : Set ℂ} (hA : IsOpen A) (hAD : A⊆D)
    {v w : DiskTest} (hv : tsupport v⊆A) (hw : tsupport w⊆A) :
    greenCov A (dirTest v) (dirTest w)=dirPair (points dWin) v w := by
  have hs (φ:DiskTest) (hφ:tsupport φ⊆A) : tsupport (diskTestShift φ : ℂ→ℝ)⊆(fun z:ℂ=>z-2*I) ⁻¹' A :=
    (tsupport_comp_subset_preimage φ (continuous_sub_right (2*I))).trans (preimage_mono hφ)
  rw [disk_greenCov_eq_inner_shift hA hAD,diskTestShift_dirTest,diskTestShift_dirTest,covL_apply,covL_apply,
    inner_covVec_dirTest _ _ (hs v hv) (hs w hw),←disk_dirPair_shift]

theorem disk_cov_dirTest_left {A : Set ℂ} (hA : IsOpen A) (hAD : A⊆D)
    {v : DiskTest} (hv : tsupport v⊆A) (φ : DiskTest) :
    greenCov A (dirTest v) φ=∫ z,v z*φ z := by
  have hs : tsupport (diskTestShift v : ℂ→ℝ)⊆(fun z:ℂ=>z-2*I) ⁻¹' A :=
    (tsupport_comp_subset_preimage v (continuous_sub_right (2*I))).trans (preimage_mono hv)
  rw [disk_greenCov_eq_inner_shift hA hAD,diskTestShift_dirTest,covL_apply,covL_apply,
    inner_covVec_dirTest_left _ _ hs]
  change (∫ z,v (z-2*I)*φ (z-2*I))=_
  exact integral_sub_right_eq_self (fun z=>v z*φ z) (2*I)

/-- The actual harmonic representative annihilates every Dirichlet
direction supported in its surviving open set. -/
theorem disk_harmonic_dirTest_zero {A : Set ℂ} (hA : IsOpen A) {M : DiskField}
    (hM : HarmonicDist M A) {v : DiskTest} (hv : tsupport v⊆A) : M (dirTest v)=0 := by
  obtain ⟨m,hm,hRep⟩:=hM
  rw [hRep _ ((disk_dirTest_spec v).2.trans hv)]
  have hz : (v:ℂ→ℝ)∈zeroSpace A:=⟨v.contDiff,v.hasCompactSupport,hv⟩
  have h:=HarmLoc.integral_mul_cmTest_of_harmonic hA hm (zsTest hz) hv
  simp_rw [(disk_dirTest_spec v).1,negLap_eq (v.contDiff.of_le (by simp))]
  exact h

end IGBlueprint.Lib.N25_6
