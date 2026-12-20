import IGBlueprint.Lib.N20_1Interior
import IGBlueprint.Lib.N20_1Rotate

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N20_1

private theorem cis_fullTurn : cis (2 * π) = 1 := by
  unfold cis
  push_cast
  exact Complex.exp_two_pi_mul_I

private theorem cis_zero : cis 0 = 1 := by simp [cis]

private theorem circle_angle {z : ℂ} (hz : ‖z‖ = 1) : ∃ a ∈ Icc (0 : ℝ) (2 * π), z = cis a := by
  have hz' : z = cis z.arg := by
    have h := Complex.norm_mul_exp_arg_mul_I z
    change (‖z‖ : ℂ) * cis z.arg = z at h
    rw [hz, Complex.ofReal_one, one_mul] at h
    exact h.symm
  by_cases h : 0 ≤ z.arg
  · exact ⟨_, ⟨h, by linarith [Complex.arg_le_pi z, Real.pi_pos]⟩, hz'⟩
  · refine ⟨z.arg + 2 * π, ⟨by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos],
      by linarith [lt_of_not_ge h]⟩, ?_⟩
    rw [← cis_mul_cis, cis_fullTurn, mul_one]
    exact hz'

private theorem cis_dist_driver {w a : ℝ} (ha : a ∈ Icc (0 : ℝ) (2 * π)) :
    ‖cis (w + a) - cis w‖ ≤ min a (2 * π - a) := by
  refine le_min ?_ ?_
  · simpa [abs_of_nonneg ha.1] using N20_1T.norm_cis_sub_le (w + a) w
  · have h : cis (w + a - 2 * π) = cis (w + a) := by
      have h' := cis_mul_cis (w + a - 2 * π) (2 * π)
      rw [cis_fullTurn, mul_one, sub_add_cancel] at h'
      exact h'
    rw [← h]
    have hgap : w + a - 2 * π - w = -(2 * π - a) := by ring
    simpa only [hgap, abs_neg, abs_of_nonneg (sub_nonneg.2 ha.2)] using
      N20_1T.norm_cis_sub_le (w + a - 2 * π) w

/-- A ball around the driver that is mapped inside the original disk confines every
original-circle preimage to the corresponding closed angular arc. -/
theorem preimages_in_startArc {W : Angle} {s : ℝ≥0} (hW : Continuous W)
    {δ : ℝ} (hδ : 0 < δ)
    (hinside : ∀ v ∈ closure D, ‖v - cis (W s)‖ < δ → radialInv W s v ∈ D) :
    ∀ v ∈ closure D, radialInv W s v ∉ D → ∃ a ∈ Icc δ (2 * π - δ), v = cis (W s + a) := by
  intro v hv hbad
  have hvD : v ∉ D := fun h => hbad (RadSew.radialInv_mem_D hW h)
  have hvnorm : ‖v‖ = 1 := by
    have hlo : 1 ≤ ‖v‖ := le_of_not_gt fun h => hvD (mem_ball_zero_iff.2 h)
    have hhi : ‖v‖ ≤ 1 := by
      change v ∈ closure (ball (0 : ℂ) 1) at hv
      rwa [closure_ball _ one_ne_zero, mem_closedBall_zero_iff] at hv
    exact le_antisymm hhi hlo
  have hnorm : ‖cis (-W s) * v‖ = 1 := by rw [norm_mul, norm_cis, one_mul, hvnorm]
  obtain ⟨a, ha, he⟩ := circle_angle hnorm
  have huv : v = cis (W s + a) := by
    rw [← cis_mul_cis, ← he, ← mul_assoc, cis_mul_cis, add_neg_cancel, cis_zero, one_mul]
  have hd : δ ≤ ‖v - cis (W s)‖ := le_of_not_gt fun h => hbad (hinside v hv h)
  rw [huv] at hd
  have hmin := hd.trans (cis_dist_driver (w := W s) ha)
  refine ⟨a, ⟨hmin.trans (min_le_left _ _), ?_⟩, huv⟩
  linarith [hmin.trans (min_le_right a (2 * π - a))]

/-- At an interior tip with a separated force, choose one angular arc containing both
the force point and every preimage of the original circle. -/
theorem exists_startArc {r : Radial} {s : ℝ≥0} (hW : Continuous r.W)
    (hgen : diskGenerated r.W s) (htip : r.tip s ∈ D) (hgap : r.oneGap s ∈ Ioo 0 (2 * π)) :
    ∃ δ ∈ Ioo 0 π, r.oneGap s ∈ Icc δ (2 * π - δ) ∧
      ∀ v ∈ closure D, r.inv s v ∉ D → ∃ a ∈ Icc δ (2 * π - δ), v = cis (r.W s + a) := by
  obtain ⟨ε, hε, hW'⟩ := inverse_maps_near_driver_inside hgen htip
  let δ := min (ε / 2) (min (r.oneGap s / 2) ((2 * π - r.oneGap s) / 2))
  have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos hgap.1) (half_pos (sub_pos.2 hgap.2)))
  have heps_bound : δ ≤ ε / 2 := min_le_left _ _
  have h₁ : δ ≤ r.oneGap s / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have h₂ : δ ≤ (2 * π - r.oneGap s) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, ⟨hδ, by linarith [Real.pi_pos]⟩, ⟨by linarith [hgap.1], by linarith [hgap.2]⟩, ?_⟩
  exact preimages_in_startArc hW hδ (fun v hv h => hW' v hv (h.trans_le (by linarith)))

end IGBlueprint.Lib.N20_1
