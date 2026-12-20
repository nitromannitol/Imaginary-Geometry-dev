import IGBlueprint.Lib.N29_1Slope

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- A uniform short-time inverse estimate from a bound on driver oscillation. -/
theorem radialInv_near_of_osc {W : Angle} (hW : Continuous W) {c : ℝ≥0} {κ : ℝ}
    (hκ : 0 < κ) (hκ4 : κ ≤ 1/4) (hc : (c : ℝ) ≤ κ^2)
    (hosc : ∀ r ∈ Icc (0 : ℝ) c, |W r.toNNReal-W 0| ≤ κ) :
    ∀ z ∈ D, ‖radialInv W c z-z‖ ≤ 20*κ := by
  have hc0 : (0 : ℝ) ≤ c := c.coe_nonneg
  have hpi : π < 7 / 2 := by linarith [Real.pi_lt_d2]
  have hpi0 : 3 < π := Real.pi_gt_three
  have hmM : ∀ r ∈ Icc (0 : ℝ) c, W r.toNNReal ∈ Icc (W 0 - κ) (W 0 + κ) := by
    intro r hr
    have h := abs_le.1 (hosc r hr)
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  have hs : (3 / 2 * κ) ^ 2 + 2 * π * c < (π / 2) ^ 2 := by
    have : (3 / 2 * κ) ^ 2 + 2 * π * c ≤ 10 * κ ^ 2 := by nlinarith
    nlinarith
  intro z hz
  have h := norm_radialInv_sub_le (RadSew.contW hW c) hmM (by nlinarith) hκ (by linarith) hs hz
  have h1 : √(κ ^ 2 + 4 * c) ≤ 3 * κ := by
    rw [show 3 * κ = √((3 * κ) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h2 : √((3 / 2 * κ) ^ 2 + 2 * π * c) ≤ 4 * κ := by
    rw [show 4 * κ = √((4 * κ) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have h3 : 2 / κ * c ≤ 2 * κ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hκ]
    nlinarith
  have : (W 0 + κ) - (W 0 - κ) = 2 * κ := by ring
  rw [this] at h
  show ‖radialInv W c z - z‖ ≤ 20 * κ
  linarith

end IGBlueprint.Lib.N29_1
