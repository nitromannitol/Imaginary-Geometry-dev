import IGBlueprint.Lib.N24_3IncrementSupport

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric ComplexConjugate
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib N74_1Collar

/-- Reflection changes the distance to a unit circle point by
exactly the reciprocal radius. -/
theorem circle_reflection_dist {q z : ℂ} (hq : ‖q‖=1) (hz : z≠0) :
    dist (rf z) q=dist z q/‖z‖ := by
  have hc0 : conj z≠0 := (map_ne_zero _).2 hz
  have he : rf z-q=(conj q-conj z)*q/conj z := by
    rw [rf,eq_div_iff hc0,sub_mul,inv_mul_cancel₀ hc0,sub_mul,conj_mul_self hq]
    ring
  rw [dist_eq_norm,dist_eq_norm,he,norm_div,norm_mul,hq,mul_one,Complex.norm_conj,
    ←map_sub,Complex.norm_conj,norm_sub_rev]

/-- On a smaller doubled free ball, a reflected analytic
mapping-out extension is bounded solely by its input radius.
The inner lower modulus bound is the Schwarz lemma for its
normalized inverse transition. -/
theorem free_arc_reflection_bound {q : ℂ} (hq : ‖q‖=1) {r : ℝ}
    (hr : 0< r) (hr1 : r<1) {G : ℂ→ℂ}
    (hd : DifferentiableOn ℂ G (ball q r))
    (hunit : ∀ z∈ball q r,‖z‖=1→‖G z‖=1)
    (houter : ∀ z∈ball q r,1<‖z‖→1<‖G z‖)
    (hinner : ∀ z∈ball q r,‖z‖<1→‖z‖≤‖G z‖ ∧ ‖G z‖<1) :
    ∀ z∈ball q (r/2),‖G z‖≤2 := by
  have hn (z : ℂ) (hz : z∈ball q r) : G z≠0 := by
    have hz0 : 0<‖z‖ := by
      have hd' := mem_ball.1 hz
      rw [dist_eq_norm] at hd'
      have hh := norm_sub_norm_le q z
      rw [hq,norm_sub_rev] at hh
      linarith
    rcases lt_trichotomy ‖z‖ 1 with h|h|h
    · exact norm_pos_iff.1 (hz0.trans_le (hinner z hz h).1)
    · exact norm_pos_iff.1 (by rw [hunit z hz h];norm_num)
    · exact norm_pos_iff.1 (zero_lt_one.trans (houter z hz h))
  have hrf (z : ℂ) (hz : z∈ball q (r/2)) : rf z∈ball q r := by
    have hdist := mem_ball.1 hz
    have hnz : 1/2<‖z‖ := by
      rw [dist_eq_norm] at hdist
      have hh := norm_sub_norm_le q z
      rw [hq,norm_sub_rev] at hh
      linarith
    rw [mem_ball,circle_reflection_dist hq (norm_pos_iff.1 ((by norm_num : (0:ℝ)<1/2).trans hnz))]
    exact (div_lt_iff₀ ((by norm_num : (0:ℝ)<1/2).trans hnz)).2
      (hdist.trans (by nlinarith))
  let H := fun z=>rf (G (rf z))
  have hHd : DifferentiableOn ℂ H (ball q (r/2)) := by
    intro z hz
    have hz0 : z≠0 := by
      intro he
      rw [he,mem_ball,dist_zero_left,hq] at hz
      linarith
    exact (differentiableAt_rf_comp hz0
      (hd.differentiableAt (isOpen_ball.mem_nhds (hrf z hz))) (hn _ (hrf z hz))).differentiableWithinAt
  have hGd := hd.mono (ball_subset_ball (by linarith : r/2≤ r))
  have hEq : EqOn G H (ball q (r/2)) := by
    apply (hGd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (hHd.analyticOnNhd isOpen_ball) isPreconnected_ball (mem_ball_self (half_pos hr))
    have hrot := tendsto_rot hq
    have hfreq : ∃ᶠ t : ℝ in 𝓝[≠] 0,q*cis t∈ball q (r/2) :=
      (hrot.mono_right nhdsWithin_le_nhds).eventually (ball_mem_nhds q (half_pos hr)) |>.frequently
    apply hrot.frequently
    apply hfreq.mono
    intro t ht
    have hq1 := norm_mul_cis hq t
    change G (q*cis t)=rf (G (rf (q*cis t)))
    rw [rf_of_norm_one hq1,rf_of_norm_one (hunit _ (ball_subset_ball (by linarith : r/2≤ r) ht) hq1)]
  intro z hz
  have hz' : z∈ball q r := ball_subset_ball (by linarith) hz
  rcases lt_trichotomy ‖z‖ 1 with h|h|h
  · exact (hinner z hz' h).2.le.trans (by norm_num)
  · rw [hunit z hz' h];norm_num
  · have hrf1 : ‖rf z‖<1 := by rw [norm_rf];exact inv_lt_one_of_one_lt₀ h
    have hlow := (hinner _ (hrf z hz) hrf1).1
    rw [hEq hz,norm_rf]
    have hpos : 0<‖rf z‖ := by rw [norm_rf];exact inv_pos.2 (zero_lt_one.trans h)
    exact (inv_le_inv₀ (hpos.trans_le hlow) hpos).2 hlow |>.trans (by
      rw [norm_rf,inv_inv]
      have hd' := mem_ball.1 hz
      rw [dist_eq_norm] at hd'
      have hh := norm_sub_norm_le z q
      rw [hq] at hh
      linarith)

end IGBlueprint.Lib.N24_3
