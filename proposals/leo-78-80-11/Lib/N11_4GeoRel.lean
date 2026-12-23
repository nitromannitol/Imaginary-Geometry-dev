import IGBlueprint.Story
import IGBlueprint.Lib.CurveMeasCore

/-!
# Node 11.4: from distance on the sphere to relative distance

In a compact range of levels, two points which are close on the sphere are close relatively to the
modulus of one of them.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N11_4Re
open IGBlueprint IGBlueprint.Lib
attribute [local irreducible] sdist
attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

theorem rel_of_sdist (M : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ > 0, ∀ z z' : Sph, z ≠ pt 0 → z ≠ pole → |level z| ≤ M → sdist z z' < δ →
      z' ≠ pt 0 ∧ z' ≠ pole ∧ ‖value z' - value z‖ < ρ * ‖value z‖ := by
  set A : Set ℂ := {w | Real.exp (-M) ≤ ‖w‖ ∧ ‖w‖ ≤ Real.exp M} with hA
  have hAc : IsCompact A := by
    refine Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) ?_
    exact (isBounded_closedBall (x := (0 : ℂ)) (r := Real.exp M)).subset fun w hw =>
      mem_closedBall_zero_iff.2 hw.2
  have hK : IsCompact (pt '' A) := hAc.image OnePoint.continuous_coe
  set r : ℝ := min (ρ / 4) (1 / 2) with hr
  have hr0 : 0 < r := lt_min (by positivity) (by norm_num)
  have h0 : ∀ c ∈ A, 0 < ‖c‖ := fun c hc => (Real.exp_pos _).trans_le hc.1
  have hopen : ∀ c : A, IsOpen (pt '' ball (c : ℂ) (r * ‖(c : ℂ)‖)) := fun c =>
    OnePoint.isOpen_image_coe.2 isOpen_ball
  have hcov : pt '' A ⊆ ⋃ c : A, pt '' ball (c : ℂ) (r * ‖(c : ℂ)‖) := by
    rintro _ ⟨w, hw, rfl⟩
    exact mem_iUnion.2 ⟨⟨w, hw⟩, w, mem_ball_self (mul_pos hr0 (h0 w hw)), rfl⟩
  obtain ⟨δ, hδ, H⟩ := lebesgue_number_lemma_of_metric hK hopen hcov
  refine ⟨δ, hδ, fun z z' hz0 hzp hlev hd => ?_⟩
  obtain ⟨w, rfl⟩ : ∃ w : ℂ, pt w = z := OnePoint.ne_infty_iff_exists.1 hzp
  have hv : value (pt w) = w := rfl
  have hw0 : w ≠ 0 := fun h => hz0 (by rw [h])
  have hn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hw : w ∈ A := by
    have h : |Real.log ‖w‖| ≤ M := hlev
    rw [abs_le] at h
    exact ⟨(Real.le_log_iff_exp_le hn).1 h.1, (Real.log_le_iff_le_exp hn).1 h.2⟩
  obtain ⟨c, hc⟩ := H (pt w) (mem_image_of_mem _ hw)
  have hz : pt w ∈ pt '' ball (c : ℂ) (r * ‖(c : ℂ)‖) := hc (mem_ball_self hδ)
  have hz' : z' ∈ pt '' ball (c : ℂ) (r * ‖(c : ℂ)‖) := by
    refine hc (mem_ball.2 ?_)
    rw [dist_comm]
    exact (CurveBorel.dist_le_sdist _ _).trans_lt hd
  obtain ⟨a, ha, ea⟩ := hz
  obtain rfl : a = w := OnePoint.coe_injective ea
  obtain ⟨b, hb, rfl⟩ := hz'
  have hcp : 0 < ‖(c : ℂ)‖ := h0 _ c.2
  rw [mem_ball, dist_eq_norm] at ha hb
  have hr2 : r * ‖(c : ℂ)‖ ≤ 1 / 2 * ‖(c : ℂ)‖ :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) hcp.le
  have hr4 : r * ‖(c : ℂ)‖ ≤ ρ / 4 * ‖(c : ℂ)‖ :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hcp.le
  have hca : ‖(c : ℂ)‖ ≤ 2 * ‖a‖ := by
    have h := norm_le_insert a (c : ℂ)
    linarith
  have hba : ‖b - a‖ < ρ * ‖a‖ := by
    have h : ‖b - a‖ ≤ ‖b - (c : ℂ)‖ + ‖a - (c : ℂ)‖ := by
      rw [norm_sub_rev a]
      exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h' : ρ * ‖(c : ℂ)‖ ≤ ρ * (2 * ‖a‖) := mul_le_mul_of_nonneg_left hca hρ.le
    nlinarith
  have hb0 : b ≠ 0 := by
    rintro rfl
    have h1 : ‖(0 : ℂ) - (c : ℂ)‖ = ‖(c : ℂ)‖ := by rw [zero_sub, norm_neg]
    linarith
  exact ⟨fun h => hb0 (OnePoint.coe_injective h), OnePoint.coe_ne_infty _, hba⟩

end IGBlueprint.Lib.N11_4Re
