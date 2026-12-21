import IGBlueprint.Lib.N4_1LocalTube
import Mathlib.Analysis.Complex.Basic

/-! A fixed thickened real interval contains an enlarged fixed real
interval and, on a short time window, the whole moving interval. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
namespace IGBlueprint.Lib.N4_1

theorem enlarged_interval_in_tube {L R η : ℝ} (hLR : L ≤ R) (hη : 0 < η) :
    Complex.ofReal '' Icc (L-η/2) (R+η/2) ⊆ thickening η (Complex.ofReal '' Icc L R) := by
  rintro _ ⟨x,hx,rfl⟩
  rcases le_or_gt L x with h|h
  · rcases le_or_gt x R with h'|h'
    · exact self_subset_thickening hη _ ⟨x,⟨h,h'⟩,rfl⟩
    · refine Metric.mem_thickening_iff.2 ⟨(R : ℂ),⟨R,⟨hLR,le_rfl⟩,rfl⟩,?_⟩
      rw [dist_eq_norm,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.2 h'.le)]
      linarith [hx.2]
  · refine Metric.mem_thickening_iff.2 ⟨(L : ℂ),⟨L,⟨le_rfl,hLR⟩,rfl⟩,?_⟩
    rw [dist_eq_norm,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.2 h.le)]
    linarith [hx.1]

theorem moving_interval_in_fixed_tube {J : Set ℝ} {L R : ℝ → ℝ} (hL : ContinuousOn L J) (hR : ContinuousOn R J)
    {t : ℝ} (ht : t ∈ J) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ s ∈ J, s ∈ closedBall t ε →
      Icc (L s) (R s) ⊆ Icc (L t-η/2) (R t+η/2) := by
  obtain ⟨εL,hεL,hnearL⟩ := Metric.continuousWithinAt_iff.1 (hL t ht) (η/2) (by positivity)
  obtain ⟨εR,hεR,hnearR⟩ := Metric.continuousWithinAt_iff.1 (hR t ht) (η/2) (by positivity)
  let ε := min εL εR / 2
  have hε : 0 < ε := by positivity
  refine ⟨ε,hε,?_⟩
  intro s hs hsb x hx
  have hl := hnearL hs (hsb.trans_lt ((half_lt_self (lt_min hεL hεR)).trans_le (min_le_left _ _)))
  have hr := hnearR hs (hsb.trans_lt ((half_lt_self (lt_min hεL hεR)).trans_le (min_le_right _ _)))
  rw [Real.dist_eq,abs_lt] at hl hr
  exact ⟨by linarith [hl.1,hx.1],by linarith [hr.2,hx.2]⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.enlarged_interval_in_tube
#print axioms IGBlueprint.Lib.N4_1.moving_interval_in_fixed_tube
