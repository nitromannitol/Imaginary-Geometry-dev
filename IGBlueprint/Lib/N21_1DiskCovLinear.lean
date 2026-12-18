import IGBlueprint.Lib.N21_1DiskCovPositive
import IGBlueprint.Lib.N2_2PTest
import InteractingSLE.Spec.Coupling.WholeField8Shift

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Metric
open scoped RealInnerProductSpace Classical

namespace IGBlueprint.Lib.N21_1Pair

open Complex QuantumZipper
open IGBlueprint.Lib.N2_2Integrand (covL)

/-- The fixed disk translation into the upper half-plane. -/
theorem disk_translate_subset_halfPlane {O : Set ℂ} (hOD : O⊆D) :
    (fun z : ℂ => z-2*I) ⁻¹' O⊆IGBlueprint.H := by
  intro z hz
  have h : ‖z-2*I‖<1 := by simpa [D,Metric.mem_ball,dist_zero_right] using hOD hz
  have hi := (Complex.abs_im_le_norm (z-2*I)).trans_lt h
  have he : (z-2*I).im=z.im-2 := by simp
  rw [he,abs_lt] at hi
  show 0<z.im
  linarith

/-- Translation of disk tests as a linear map into half-plane tests. -/
def diskTestShift : DiskTest →ₗ[ℝ] HTest where
  toFun φ := ⟨fun z => φ (z-2*I),φ.contDiff.comp (contDiff_id.sub contDiff_const),
    φ.hasCompactSupport.comp_homeomorph (Homeomorph.subRight (2*I)),
    fun z hz => disk_translate_subset_halfPlane (O := D) subset_rfl
      (show z-2*I∈D from points_diskWin ▸ φ.tsupport_subset (tsupport_comp_subset_preimage φ (continuous_sub_right (2*I)) hz))⟩
  map_add' φ ψ := by ext z; rfl
  map_smul' c φ := by ext z; rfl

/-- The full ambient signed test covariance in every open disk subdomain
is the inner product of a linear map into a real Hilbert space. -/
theorem disk_greenCov_eq_inner_shift {O : Set ℂ} (hO : IsOpen O) (hOD : O⊆D) (φ ψ : DiskTest) :
    greenCov O φ ψ=⟪covL (hO.preimage (continuous_sub_right (2*I))) (disk_translate_subset_halfPlane hOD) (diskTestShift φ),
      covL (hO.preimage (continuous_sub_right (2*I))) (disk_translate_subset_halfPlane hOD) (diskTestShift ψ)⟫ := by
  rw [← IGBlueprint.Lib.N2_2Integrand.greenCov_eq_inner]
  have h := InteractingSLE.WholeField.zeroGFFTestCov_comp_add (2*I) ((fun z : ℂ => z-2*I) ⁻¹' O)
    (ρ := fun z => φ (z-2*I)) (σ := fun z => ψ (z-2*I))
    (φ.continuous.comp (continuous_sub_right _)) (ψ.continuous.comp (continuous_sub_right _))
  have hE : (fun z : ℂ => z+2*I) ⁻¹' ((fun z : ℂ => z-2*I) ⁻¹' O)=O := by ext z; simp
  rw [hE] at h
  simp only [add_sub_cancel_right] at h
  exact h

/-- Bilinearity, including the case of signed tests crossing the boundary
of the chosen subdomain. -/
theorem disk_greenCov_add_left {O : Set ℂ} (hO : IsOpen O) (hOD : O⊆D) (φ ψ ξ : DiskTest) :
    greenCov O (φ+ψ : DiskTest) ξ=greenCov O φ ξ+greenCov O ψ ξ := by
  simp only [disk_greenCov_eq_inner_shift hO hOD,map_add,inner_add_left]

theorem disk_greenCov_smul_left {O : Set ℂ} (hO : IsOpen O) (hOD : O⊆D) (c : ℝ) (φ ψ : DiskTest) :
    greenCov O (c • φ : DiskTest) ψ=c*greenCov O φ ψ := by
  simp only [disk_greenCov_eq_inner_shift hO hOD,map_smul,real_inner_smul_left]

theorem disk_greenCov_comm {O : Set ℂ} (hO : IsOpen O) (hOD : O⊆D) (φ ψ : DiskTest) :
    greenCov O φ ψ=greenCov O ψ φ := by
  simp only [disk_greenCov_eq_inner_shift hO hOD]
  exact real_inner_comm _ _

theorem disk_greenCov_add_right {O : Set ℂ} (hO : IsOpen O) (hOD : O⊆D) (φ ψ ξ : DiskTest) :
    greenCov O φ (ψ+ξ : DiskTest)=greenCov O φ ψ+greenCov O φ ξ := by
  simp only [disk_greenCov_eq_inner_shift hO hOD,map_add,inner_add_right]

theorem disk_greenCov_smul_right {O : Set ℂ} (hO : IsOpen O) (hOD : O⊆D) (c : ℝ) (φ ψ : DiskTest) :
    greenCov O φ (c • ψ : DiskTest)=c*greenCov O φ ψ := by
  simp only [disk_greenCov_eq_inner_shift hO hOD,map_smul,real_inner_smul_right]

end IGBlueprint.Lib.N21_1Pair
