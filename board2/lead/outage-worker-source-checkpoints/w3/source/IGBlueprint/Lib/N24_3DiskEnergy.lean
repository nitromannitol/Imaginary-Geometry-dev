import IGBlueprint.Lib.N24_3SmoothCutEnergy
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB
namespace IGBlueprint.Lib.N24_3
open IGBlueprint N30_2EnergyTesting N30_2MultiplierRiesz

def diskHeight (z : ℂ) : ℝ := 1-‖z‖^2

theorem positive_diskHeight (z : ℂ) : 0<diskHeight z↔z∈D := by
  rw [mem_ball_zero_iff]
  unfold diskHeight
  rw [sub_pos]
  simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg z) (show (0:ℝ)≤1 by norm_num))

/-- A smooth function on a neighborhood of the closed reciprocal
disk, vanishing on the circle, is O(1-|z|²) and has bounded gradient.
The estimate uses only the ordinary mean-value theorem. -/
theorem smooth_disk_heightCut {W : Window} {G : ℂ→ℝ} {A : Set ℂ}
    (hA : IsOpen A) (hDA : closedBall (0:ℂ) 1⊆A)
    (hG : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G A)
    (hZero : ∀ z,‖z‖=1→G z=0)
    (hWD : points W⊆D)
    {K : Set ℂ} (hK : IsCompact K) (hKW : K∩D⊆points W)
    (hSupp : ∀ z∈D,G z≠0→z∈K) :
    SmoothCut W diskHeight G := by
  have hH : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) diskHeight :=
    contDiff_const.sub (contDiff_norm_sq ℝ)
  have hc := (isCompact_closedBall (0:ℂ) 1).bddAbove_image
    ((hH.continuous_fderiv (by simp : 1≤((⊤ : ℕ∞) : WithTop ℕ∞))).norm.continuousOn)
  obtain ⟨B,hB⟩ := hc
  have hGcont := (hG.continuousOn_fderiv_of_isOpen hA (by simp : 1≤((⊤ : ℕ∞) : WithTop ℕ∞))).norm
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) 1).bddAbove_image (hGcont.mono hDA)
  let C := max M 0
  have hC (z : ℂ) (hz : z∈closedBall (0:ℂ) 1) : ‖fderiv ℝ G z‖≤C :=
    (hM (mem_image_of_mem _ hz)).trans (le_max_left _ _)
  refine ⟨hH,⟨max B 0,le_max_right _ _,fun z hz=>?_⟩,
    fun z hz=>(positive_diskHeight z).2 (hWD hz),?_ ,⟨C,le_max_right _ _,?_⟩,?_⟩
  · exact (hB (mem_image_of_mem _ (ball_subset_closedBall ((positive_diskHeight z).1 hz)))).trans (le_max_left _ _)
  · exact hG.mono fun z hz=>hDA (ball_subset_closedBall ((positive_diskHeight z).1 hz))
  · intro z hz
    have hzD := (positive_diskHeight z).1 hz
    have hzC := ball_subset_closedBall hzD
    have hu : ∃ u : ℂ,‖u‖=1 ∧ z=‖z‖ • u := by
      by_cases h : z=0
      · exact ⟨1,norm_one,by simp [h]⟩
      · refine ⟨‖z‖⁻¹ • z,by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.2 h)],?_⟩
        rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.2 h),one_smul]
    obtain ⟨u,hu,hzu⟩ := hu
    have huC := mem_closedBall_zero_iff.2 hu.le
    have hLip := (convex_closedBall (0:ℂ) 1).norm_image_sub_le_of_norm_fderiv_le
      (fun w hw=>(hG.contDiffAt (hA.mem_nhds (hDA hw))).differentiableAt (by simp))
      hC huC hzC
    rw [hZero u hu,sub_zero,Real.norm_eq_abs] at hLip
    have hd : ‖z-u‖=1-‖z‖ := by
      rw [show z-u=(‖z‖-1) • u from by nth_rw 1 [hzu];rw [sub_smul,one_smul]]
      rw [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.2 (mem_ball_zero_iff.1 hzD).le)]
      ring
    rw [hd] at hLip
    refine ⟨hLip.trans (mul_le_mul_of_nonneg_left ?_ (le_max_right _ _)),hC z hzC⟩
    unfold diskHeight
    nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.2 (mem_ball_zero_iff.1 hzD).le)]
  · exact ⟨K,hK,fun z hz=>hKW ⟨hz.1,(positive_diskHeight z).1 hz.2⟩,
      fun z hz=>hSupp z ((positive_diskHeight z).1 hz)⟩

/-- The actual smooth zero-circle collar correction has completed
zero-boundary energy on its chosen disk collar window. -/
theorem disk_collar_energyRep {W : Window} {G : ℂ→ℝ} {A : Set ℂ}
    (hA : IsOpen A) (hDA : closedBall (0:ℂ) 1⊆A)
    (hG : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) G A)
    (hZero : ∀ z,‖z‖=1→G z=0)
    (hWD : points W⊆D) (hWne : (points W).Nonempty)
    {K : Set ℂ} (hK : IsCompact K) (hKW : K∩D⊆points W)
    (hSupp : ∀ z∈D,G z≠0→z∈K) :
    ∃ v : gradClosure W (zeroSpace W),EnergyRep v G :=
  heightCut_energyRep (zbAdmissible_of_isBounded (Metric.isBounded_ball.subset hWD)) hWne
    (smooth_disk_heightCut hA hDA hG hZero hWD hK hKW hSupp)

end IGBlueprint.Lib.N24_3
