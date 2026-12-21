import InteractingSLE.Spec.Sec2.AddMarksPath

/-! The compact real collar bounds the retained force positions and
keeps the remote force terms separated, even when retained marks
collide with the driver. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace IGBlueprint.Lib.N4_1
open InteractingSLE

theorem right_force_order_on_interval {T : ℝ} {W u v : ℝ → ℝ} (hT : 0 ≤ T)
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T)) (h0 : v 0 ≤ u 0)
    (hui : IntervalIntegrable (fun s => 2/(u s-W s)) volume 0 T)
    (hvi : IntervalIntegrable (fun s => 2/(v s-W s)) volume 0 T)
    (hue : ∀ t ∈ Icc 0 T, u t = u 0 + ∫ s in (0 : ℝ)..t, 2/(u s-W s))
    (hve : ∀ t ∈ Icc 0 T, v t = v 0 + ∫ s in (0 : ℝ)..t, 2/(v s-W s))
    (huw : ∀ᵐ s : ℝ, s ∈ Icc 0 T → W s < u s) :
    ∀ t ∈ Icc 0 T, v t ≤ u t := by
  intro t ht
  have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hsu : uIcc 0 t ⊆ uIcc 0 T := by rw [uIcc_of_le ht.1,uIcc_of_le hT]; exact hs
  have h := Sec2.nonneg_of_integral_eq (D := fun s => u s-v s)
    (φ := fun s => 2/(u s-W s)-2/(v s-W s)) ht.1 ((hu.sub hv).mono hs)
    (sub_nonneg.2 h0) ((hui.sub hvi).mono_set hsu) ?_ ?_
  · exact sub_nonneg.1 h
  · intro r hr
    have hsub : uIcc 0 r ⊆ uIcc 0 T := by rw [uIcc_of_le hr.1,uIcc_of_le hT]; exact Icc_subset_Icc_right (hr.2.trans ht.2)
    rw [intervalIntegral.integral_sub (hui.mono_set hsub) (hvi.mono_set hsub),hue r (hs hr),hve r (hs hr)]
    ring
  · filter_upwards [huw] with r hr hr' hneg
    have hp := sub_pos.2 (hr (hs hr'))
    have hl : u r-W r ≤ v r-W r := by linarith
    exact sub_nonneg.2 (div_le_div_of_nonneg_left (by norm_num) hp hl)

theorem left_force_order_on_interval {T : ℝ} {W u v : ℝ → ℝ} (hT : 0 ≤ T)
    (hu : ContinuousOn u (Icc 0 T)) (hv : ContinuousOn v (Icc 0 T)) (h0 : v 0 ≤ u 0)
    (hui : IntervalIntegrable (fun s => 2/(u s-W s)) volume 0 T)
    (hvi : IntervalIntegrable (fun s => 2/(v s-W s)) volume 0 T)
    (hue : ∀ t ∈ Icc 0 T, u t = u 0 + ∫ s in (0 : ℝ)..t, 2/(u s-W s))
    (hve : ∀ t ∈ Icc 0 T, v t = v 0 + ∫ s in (0 : ℝ)..t, 2/(v s-W s))
    (hvw : ∀ᵐ s : ℝ, s ∈ Icc 0 T → v s < W s) :
    ∀ t ∈ Icc 0 T, v t ≤ u t := by
  have flip : ∀ r x : ℝ, 2/(-x - -r) = -(2/(x-r)) := by intro r x; rw [neg_sub_neg,← neg_sub x r,div_neg]
  have h := right_force_order_on_interval (W := fun s => -W s) hT hv.neg hu.neg (neg_le_neg h0)
    (by change IntervalIntegrable (fun s => 2/(-v s - -W s)) volume 0 T; simp_rw [flip]; exact hvi.neg)
    (by change IntervalIntegrable (fun s => 2/(-u s - -W s)) volume 0 T; simp_rw [flip]; exact hui.neg)
    (fun t ht => by simp_rw [Pi.neg_apply,flip,intervalIntegral.integral_neg]; rw [hve t ht]; ring)
    (fun t ht => by simp_rw [Pi.neg_apply,flip,intervalIntegral.integral_neg]; rw [hue t ht]; ring)
    (hvw.mono fun s hs ht => neg_lt_neg (hs ht))
  exact fun t ht => neg_le_neg_iff.1 (h t ht)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.right_force_order_on_interval
#print axioms IGBlueprint.Lib.N4_1.left_force_order_on_interval
