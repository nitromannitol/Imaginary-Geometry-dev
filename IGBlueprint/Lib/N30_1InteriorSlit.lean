import IGBlueprint.Lib.N30_1Disk
import Mathlib.Analysis.Normed.Module.Connected

/-! An interior slit in a disk leaves a single face in the finite-arc argument. -/

set_option autoImplicit false

open Set Topology Metric
open InteractingSLE.Foundations.ThetaCurve

namespace IGBlueprint.Lib.N30_1InteriorSlit

/-- A round collar in the unit disk is connected. -/
theorem isConnected_round_collar {r : ℝ} (hr : 0 ≤ r) (hr1 : r < 1) :
    IsConnected {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
  have hs : IsConnected (sphere (0 : ℂ) 1) :=
    isConnected_sphere (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) 0 zero_le_one
  let G : ℂ × ℝ → ℂ := fun p => (p.2 : ℂ) * p.1
  have hG : Continuous G := (Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst
  have hEq : G '' (sphere (0 : ℂ) 1 ×ˢ Ioo r 1) = {z : ℂ | r < ‖z‖ ∧ ‖z‖ < 1} := by
    ext z
    constructor
    · rintro ⟨⟨v, s⟩, ⟨hv, hs⟩, rfl⟩
      have hv1 := mem_sphere_zero_iff_norm.mp hv
      have hs0 : 0 < s := hr.trans_lt hs.1
      change r < ‖(s : ℂ) * v‖ ∧ ‖(s : ℂ) * v‖ < 1
      simpa only [norm_mul, hv1, Complex.norm_real, Real.norm_of_nonneg hs0.le, mul_one] using
        (show r < s ∧ s < 1 from ⟨hs.1, hs.2⟩)
    · rintro ⟨hzr, hz1⟩
      have hz0 : 0 < ‖z‖ := hr.trans_lt hzr
      have hcast : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz0.ne'
      refine ⟨(z / (‖z‖ : ℂ), ‖z‖), ⟨?_, ⟨hzr, hz1⟩⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hz0.le,
          div_self hz0.ne']
      · change (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) = z
        field_simp [hcast]
  rw [← hEq]
  exact (hs.prod (isConnected_Ioo hr1)).image G hG.continuousOn

/-- The disk minus a simple arc contained in its interior is connected. Every component
reaches the outer circle. By compactness there is a connected collar of that circle missing
the slit, so all those components coincide. -/
theorem isConnected_disk_diff_interior_arc {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1))
    (hwi : InjOn w (Icc 0 1)) (hwD : arc w ⊆ ball (0 : ℂ) 1) :
    IsConnected (ball (0 : ℂ) 1 \ arc w) := by
  let E := ball (0 : ℂ) 1 \ arc w
  have hK : IsCompact (arc w) := isCompact_Icc.image_of_continuousOn hwc
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn
    ⟨w 0, mem_image_of_mem _ (left_mem_Icc.mpr zero_le_one)⟩ continuous_norm.continuousOn
  let r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg _
  have hr1 : r < 1 := mem_ball_zero_iff.mp (hwD hz)
  let S : Set ℂ := {y | r < ‖y‖ ∧ ‖y‖ < 1}
  have hS : IsConnected S := isConnected_round_collar hr hr1
  have hSE : S ⊆ E := by
    intro y hy
    exact ⟨mem_ball_zero_iff.mpr hy.2, fun hyK => hy.1.not_ge (hmax hyK)⟩
  obtain ⟨s, hs⟩ := hS.nonempty
  have hsE := hSE hs
  have hcomp : ∀ y ∈ E, y ∈ connectedComponentIn E s := by
    intro y hy
    have hC : IsComp E (connectedComponentIn E y) := ⟨y, hy, rfl⟩
    obtain ⟨p, hp, _, hpcl⟩ := N30_1Disk.exists_free_boundary_point hwc hwi
      (hwD.trans ball_subset_closedBall) hC
    have hp1 := mem_sphere_zero_iff_norm.mp hp
    have hOp : IsOpen {u : ℂ | r < ‖u‖} := isOpen_lt continuous_const continuous_norm
    have hpO : p ∈ {u : ℂ | r < ‖u‖} := by simpa [hp1] using hr1
    obtain ⟨u, hu, huC⟩ := mem_closure_iff.mp hpcl _ hOp hpO
    have huS : u ∈ S := ⟨hu, mem_ball_zero_iff.mp (connectedComponentIn_subset _ _ huC).1⟩
    have hsu : u ∈ connectedComponentIn E s :=
      hS.isPreconnected.subset_connectedComponentIn hs hSE huS
    have heq : connectedComponentIn E y = connectedComponentIn E s :=
      (connectedComponentIn_eq huC).trans (connectedComponentIn_eq hsu).symm
    exact heq ▸ mem_connectedComponentIn hy
  have heq : connectedComponentIn E s = E :=
    (connectedComponentIn_subset _ _).antisymm hcomp
  change IsConnected E
  rw [← heq]
  exact isConnected_connectedComponentIn_iff.mpr hsE

end IGBlueprint.Lib.N30_1InteriorSlit
