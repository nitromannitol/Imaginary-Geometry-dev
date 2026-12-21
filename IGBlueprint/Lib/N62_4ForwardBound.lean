import IGBlueprint.Lib.N4_6ComponentLive
import InteractingSLE.Spec.ZhanGT4.CrosscutInterior
import QuantumZipper.Proofs.Thm11.ClockIntegrable

set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open InteractingSLE
open QuantumZipper (H fwdMap fwdHull IsForwardSol)

/-- The active forward coordinate at a genuine finite stop is bounded
on every bounded physical region, including points arbitrarily close
to the stopped trace. -/
theorem exists_bound_active_forward {a : Stage} (hg : a.generated)
    (hW : Continuous a.W) (h0 : a.W 0=0) {t : ℝ≥0}
    (ht : (t:ℝ≥0∞)<a.life) {K : Set ℂ} (hK : Bornology.IsBounded K) :
    ∃ M : ℝ,∀ z∈K,z∈H \ fwdHull a.toDrive.realDriver t →
      ‖fwdMap a.toDrive.realDriver t z‖≤M := by
  let W := a.toDrive.realDriver
  have hW' : Continuous W := hW.comp continuous_real_toNNReal
  have h0' : W 0=0 := by simpa [W,Drive.realDriver] using h0
  have htrack : IsCompact (a.track t) := isCompact_Icc.image (N2_5.continuous_eta_of_generated hg)
  obtain ⟨r,hr,hrsub⟩ := exists_closure_subset_ball htrack.isBounded
  obtain ⟨b,hb⟩ := (isBounded_iff_subset_closedBall (0:ℂ)).mp hK
  let R := r+|b|+2
  have hR : 0<R := by dsimp [R]; linarith [abs_nonneg b]
  have hfill : fwdHull W t=fillH (a.track t) :=
    Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hg.1 ht
  have hHull : fwdHull W t⊆ball 0 r := hfill.symm ▸ fillH_subset_ball hr hrsub
  have hdis (x : ℝ) (hx : |x|=R) : Disjoint (ball (x:ℂ) 1) (fwdHull W t) := by
    refine disjoint_left.2 ?_
    intro z hz hzH
    have hz1 := mem_ball.mp hz
    have hz2 := mem_ball_zero_iff.mp (hHull hzH)
    have hx' : ‖(x:ℂ)‖=R := by rw [norm_real,Real.norm_eq_abs,hx]
    have hdist : ‖(x:ℂ)-z‖<1 := by rw [←dist_eq_norm,dist_comm]; exact hz1
    have hle : ‖(x:ℂ)‖≤‖(x:ℂ)-z‖+‖z‖ := by
      simpa only [sub_add_cancel] using norm_add_le ((x:ℂ)-z) z
    rw [hx'] at hle
    dsimp [R] at hle
    linarith [abs_nonneg b]
  have hp := ZhanGT4.exists_isForwardSol_of_disjoint_ball hW' h0' hR.ne' t.coe_nonneg
    one_pos (hdis R (abs_of_pos hR))
  have hm := ZhanGT4.exists_isForwardSol_of_disjoint_ball hW' h0' (neg_ne_zero.mpr hR.ne') t.coe_nonneg
    one_pos (hdis (-R) (by simp [abs_of_pos hR]))
  have hbnd (z : ℂ) (hz : z∈K) : |z.re|<R ∧ z.im≤b := by
    have hz' := mem_closedBall_zero_iff.mp (hb hz)
    refine ⟨lt_of_le_of_lt ((abs_re_le_norm z).trans hz') ?_,
      (le_abs_self _).trans ((abs_im_le_norm z).trans hz')⟩
    dsimp [R]
    linarith [le_abs_self b]
  obtain ⟨M,hM⟩ := QuantumZipper.ClockInt.exists_bound_fwdMap_of_barriers hW' h0' hR hp hm hbnd
  exact ⟨M,fun z hz hza=>hM z hz hza t ⟨t.coe_nonneg,le_rfl⟩⟩

end IGBlueprint.Lib.N62_4
