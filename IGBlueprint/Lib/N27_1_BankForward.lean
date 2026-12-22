import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N29_1TurnConstant
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.ArcTurn

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem BankForward {e : Side} {J : Set ℝ} {p : ℝ → ℝ}
    (ho : ∀ x ∈ J, ∀ y ∈ J, p x < p y ↔ 0 < e.sign * (x-y))
    (hc : ContinuousOn p J) (hv : Convex ℝ J) {x : ℝ} (hx : J ∈ 𝓝 x) :
    ∀ᶠ u in 𝓝[>] (p x), ∃ y ∈ J, p y = u ∧ 0 < e.sign * (x-y) := by
  have hxJ : x ∈ J := mem_of_mem_nhds hx
  have hy : ∃ y ∈ J, 0 < e.sign * (x-y) := by
    obtain ⟨d, hd, hsub⟩ := Metric.mem_nhds_iff.1 hx
    have hs : |e.sign| = 1 := by cases e <;> norm_num [Side.sign]
    have h2 : e.sign * e.sign = 1 := by cases e <;> norm_num [Side.sign]
    refine ⟨x - e.sign * (d/2), hsub ?_, ?_⟩
    · rw [Metric.mem_ball, Real.dist_eq,
        show x - e.sign * (d/2) - x = -(e.sign * (d/2)) by ring, abs_neg, abs_mul, hs, one_mul,
        abs_of_pos (half_pos hd)]
      exact half_lt_self hd
    · rw [show e.sign * (x - (x - e.sign * (d/2))) = (e.sign * e.sign) * (d/2) by ring, h2,
        one_mul]
      exact half_pos hd
  obtain ⟨y, hyJ, hy0⟩ := hy
  have hpxy : p x < p y := (ho x hxJ y hyJ).2 hy0
  filter_upwards [Ioo_mem_nhdsGT hpxy] with u hu
  have hsub : uIcc x y ⊆ J := hv.ordConnected.uIcc_subset hxJ hyJ
  have hu' : u ∈ uIcc (p x) (p y) := Icc_subset_uIcc (Ioo_subset_Icc_self hu)
  obtain ⟨r, hr, hpr⟩ := intermediate_value_uIcc (hc.mono hsub) hu'
  exact ⟨r, hsub hr, hpr, (ho x hxJ r (hsub hr)).1 (hpr ▸ hu.1)⟩

end IGBlueprint.Lib.N27_1
