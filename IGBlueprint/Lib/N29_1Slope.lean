import IGBlueprint.Lib.N29_1S
import IGBlueprint.Lib.RadSewB
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.AbsMax

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal

namespace IGBlueprint.Lib.N29_1

open IGBlueprint

theorem dslope_near {W : Angle} (hW : Continuous W) {c : ℝ≥0} {ε : ℝ}
    (hε : ∀ z ∈ D, ‖radialInv W c z - z‖ ≤ ε) :
    ∀ z ∈ D, ‖dslope (radialInv W c) 0 z - 1‖ ≤ 2 * ε := by
  set g := radialInv W c
  have hcW := RadSew.contW hW c
  have hgd : DifferentiableOn ℂ g D := radialInv_differentiableOn hcW
  have hD0 : (0 : ℂ) ∈ D := Metric.mem_ball_self one_pos
  have hDnhds : D ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds hD0
  have hH : DifferentiableOn ℂ (dslope g 0) D :=
    (Complex.differentiableOn_dslope hDnhds).2 hgd
  have g0 : g 0 = 0 := radialInv_zero hcW
  have hε0 : 0 ≤ ε := by
    have := hε 0 hD0
    rw [g0, sub_zero, norm_zero] at this
    exact this
  intro z hz
  have hz1 : ‖z‖ < 1 := norm_lt_one_of_mem_D hz
  set ρ := (max ‖z‖ (1 / 2) + 1) / 2 with hρdef
  have hm1 : max ‖z‖ (1 / 2) < 1 := max_lt hz1 (by norm_num)
  have hρ1 : ρ < 1 := by linarith
  have hρz : ‖z‖ < ρ := by linarith [le_max_left ‖z‖ (1 / 2)]
  have hρh : 3 / 4 ≤ ρ := by linarith [le_max_right ‖z‖ (1 / 2)]
  have hρ0 : 0 < ρ := by linarith
  have hsub : Metric.closedBall (0 : ℂ) ρ ⊆ D := by
    intro w hw
    show w ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff]
    exact lt_of_le_of_lt (mem_closedBall_zero_iff.1 hw) hρ1
  have hdc : DiffContOnCl ℂ (fun w => dslope g 0 w - 1) (Metric.ball 0 ρ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ hρ0.ne']
    exact (hH.sub_const 1).mono hsub
  apply Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc
  · intro w hw
    rw [frontier_ball _ hρ0.ne', mem_sphere_zero_iff_norm] at hw
    have hw0 : w ≠ 0 := by
      intro h
      rw [h, norm_zero] at hw
      linarith
    have hwD : w ∈ D := hsub (mem_closedBall_zero_iff.2 hw.le)
    rw [dslope_of_ne _ hw0, slope_def_field, g0, sub_zero, sub_zero]
    have : g w / w - 1 = (g w - w) / w := by field_simp
    rw [this, norm_div, hw, div_le_iff₀ hρ0]
    calc ‖g w - w‖ ≤ ε := hε w hwD
      _ ≤ 2 * ε * ρ := by nlinarith
  · rw [closure_ball _ hρ0.ne']
    exact mem_closedBall_zero_iff.2 hρz.le

end IGBlueprint.Lib.N29_1
