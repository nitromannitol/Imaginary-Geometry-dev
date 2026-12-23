import IGBlueprint.Lib.N29_7FinLoc

/-!
# Node 40.4: the points strictly between the tip and the force are visible

`vis_side`: a point of the circle strictly between the tip and the force is not sent to the source of the ray. Otherwise it could be
followed backward for all time without meeting the driver, and its distance to the force would grow linearly.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N23_1 RadSew IGBlueprint.Lib.N23_1Fin IGBlueprint.Lib.N28_1Fin
  IGBlueprint.Lib.N29_6Fin IGBlueprint.Lib.N29_7Fin

theorem cot_gap {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y < 2 * π) :
    (y - x) / 2 ≤ Real.cot (x / 2) - Real.cot (y / 2) := by
  have h1 : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h2 : 0 < Real.sin (y / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set δ := (y - x) / 4 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ < π / 2 := by rw [hδ]; linarith
  have hc : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hδ1⟩
  have hs : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  have e : Real.cot (x / 2) - Real.cot (y / 2) = Real.sin (y / 2 - x / 2) / (Real.sin (x / 2) * Real.sin (y / 2)) := by
    rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.sin_sub]
    field_simp
  have e2 : Real.sin (y / 2 - x / 2) = 2 * Real.sin δ * Real.cos δ := by
    rw [← Real.sin_two_mul]; congr 1; rw [hδ]; ring
  have e3 : Real.sin (x / 2) * Real.sin (y / 2) ≤ Real.cos δ ^ 2 := by
    have h3 := Real.cos_sub (x / 2) (y / 2)
    have h4 := Real.cos_add (x / 2) (y / 2)
    have h5 := Real.neg_one_le_cos (x / 2 + y / 2)
    have h6 : Real.cos (x / 2 - y / 2) = 2 * Real.cos δ ^ 2 - 1 := by
      rw [← Real.cos_two_mul, ← Real.cos_neg]; congr 1; rw [hδ]; ring
    nlinarith
  rw [e, e2, le_div_iff₀ (mul_pos h1 h2)]
  have h7 : δ * Real.cos δ ≤ Real.sin δ := (Real.lt_tan hδ0 hδ1).le |> fun h => by
    rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at h; exact h
  have h8 : (y - x) / 2 = 2 * δ := by rw [hδ]; ring
  rw [h8]
  nlinarith [mul_le_mul_of_nonneg_left e3 hδ0.le]

/-- A difference that does not decrease backward stays positive. -/
theorem stay_pos {f : ℝ → ℝ} {T : ℝ} (hc : ContinuousOn f (Icc 0 T)) (hT : 0 < f T)
    (h : ∀ a ∈ Ioc 0 T, (∀ u ∈ Icc a T, 0 < f u) → f T ≤ f a) : ∀ u ∈ Ioc 0 T, f T ≤ f u := by
  have key : ∀ u ∈ Ioc 0 T, 0 < f u := by
    intro u₀ hu₀
    by_contra hcon
    have hT0 : 0 ≤ T := hu₀.1.le.trans hu₀.2
    have hcm : ContinuousOn (fun u => f (max u u₀)) (Icc 0 T) := hc.comp (by fun_prop)
      fun u hu => ⟨hu.1.trans (le_max_left _ _), max_le hu.2 hu₀.2⟩
    have h1 := no_separation (f := fun u => f (max u u₀)) hT0 hcm (by simp only [max_eq_right hu₀.1.le]; exact not_lt.1 hcon)
      fun a ha hpos => by
        have h2 : u₀ < a := by
          by_contra h3
          have := hpos u₀ ⟨not_lt.1 h3, hu₀.2⟩
          simp only [max_self] at this
          exact hcon this
        simp only [max_eq_left hu₀.2, max_eq_left h2.le]
        exact h a ⟨hu₀.1.trans h2, ha.2⟩ fun u hu => by
          have := hpos u hu
          simp only [max_eq_left (h2.le.trans hu.1)] at this
          exact this
    simp only [max_eq_left hu₀.2] at h1
    linarith
  exact fun u hu => h u hu fun v hv => key v ⟨hu.1.trans_le hv.1, hv.2⟩

section
variable {W X : Angle} (hA : AllGen W) (hF : ForceEq W X) {d : ℝ≥0} {y : ℝ}
    (him : ∀ u ∈ Icc (0 : ℝ) d, (coverStep W u.toNNReal d y).im = 0)
    (hne : ∀ u ∈ Ioc (0 : ℝ) d, ∀ k : ℤ, gapAt W d y u ≠ 2*π*k)
include hA hF him hne

theorem grow_lower (hy : y-W d ∈ Ioo 0 (X d)) : (d : ℝ) * (X d - (y - W d)) ≤ 8 * π := by
  rcases d.coe_nonneg.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; positivity
  have hc := continuousOn_gapAt hA d y
  have hst := stay_after (a := 0) (b := 2*π) hc (by rw [gapAt_end hA]; exact ⟨hy.1,hy.2.trans_le (hF.mem d).2⟩)
    (fun u hu => by simpa using hne u hu 0) (fun u hu => by simpa using hne u hu 1)
  have hXc : Continuous fun u : ℝ => X u.toNNReal := hF.cont.comp continuous_real_toNNReal
  have hend : X (d : ℝ).toNNReal - gapAt W d y d = X d - (y - W d) := by rw [gapAt_end hA, Real.toNNReal_coe]
  have hp : ∀ u ∈ Ioc (0 : ℝ) d, X (d : ℝ).toNNReal - gapAt W d y d ≤ X u.toNNReal - gapAt W d y u :=
    stay_pos (f := fun u => X u.toNNReal-gapAt W d y u) (hXc.continuousOn.sub hc)
    (by show 0 < X (d : ℝ).toNNReal - gapAt W d y d; rw [hend]; linarith [hy.2]) fun a ha hpos =>
      gap_mono_left hA hF d y ha.1.le ha.2 le_rfl (fun u hu => him u ⟨ha.1.le.trans hu.1,hu.2⟩) fun u hu =>
        ⟨(hst u ⟨ha.1.trans_le hu.1,hu.2⟩).1,by have := hpos u hu; unfold gapAt at this; linarith⟩
  rw [hend] at hp
  set D := X d - (y - W d) with hD
  have hD0 : 0 < D := by rw [hD]; linarith [hy.2]
  have ha : (0 : ℝ) < d / 2 := by linarith
  have hab : (d : ℝ) / 2 ≤ d := by linarith
  have hin : ∀ u ∈ Icc ((d : ℝ) / 2) d, (coverStep W u.toNNReal d y).re-W u.toNNReal ∈ Ioo 0 (2*π) := fun u hu =>
    hst u ⟨ha.trans_le hu.1, hu.2⟩
  have i1 := back_integral hA d y ha.le hab le_rfl (fun u hu => him u ⟨ha.le.trans hu.1, hu.2⟩) hin
  have i2 := hF.integral ha.le h0.le
  have i3 := intervalIntegral.integral_mono_ae_restrict hab
    ((hF.integrable ha.le h0.le).add (intervalIntegrable_const (c := D / 2)))
    ((continuousOn_backcot hA d y le_rfl hin).intervalIntegrable_of_Icc hab) (by
      filter_upwards [hF.ae_mem ha.le h0.le,ae_restrict_mem measurableSet_Icc] with u hu huI
      have h1 := hp u ⟨ha.trans_le huI.1, huI.2⟩
      unfold gapAt at h1
      have h2 := cot_gap (hin u huI).1 (y := X u.toNNReal) (by linarith) hu.2
      linarith)
  rw [intervalIntegral.integral_add (hF.integrable ha.le h0.le) intervalIntegrable_const, i1, i2,
    intervalIntegral.integral_const, smul_eq_mul] at i3
  have h3 := (hin _ ⟨le_rfl, hab⟩).1
  have h4 := (hF.mem ((d : ℝ) / 2).toNNReal).2
  have h5 := gapAt_end hA d y
  unfold gapAt at h5
  rw [Real.toNNReal_coe] at i3 h5
  nlinarith

theorem grow_upper (hy : y-W d ∈ Ioo (X d) (2*π)) : (d : ℝ) * ((y - W d) - X d) ≤ 8 * π := by
  rcases d.coe_nonneg.eq_or_lt with h0 | h0
  · rw [← h0, zero_mul]; positivity
  have hc := continuousOn_gapAt hA d y
  have hst := stay_after (a := 0) (b := 2*π) hc (by rw [gapAt_end hA]; exact ⟨(hF.mem d).1.trans_lt hy.1,hy.2⟩)
    (fun u hu => by simpa using hne u hu 0) (fun u hu => by simpa using hne u hu 1)
  have hXc : Continuous fun u : ℝ => X u.toNNReal := hF.cont.comp continuous_real_toNNReal
  have hend : gapAt W d y d - X (d : ℝ).toNNReal = (y - W d) - X d := by rw [gapAt_end hA, Real.toNNReal_coe]
  have hp : ∀ u ∈ Ioc (0 : ℝ) d, gapAt W d y d - X (d : ℝ).toNNReal ≤ gapAt W d y u - X u.toNNReal :=
    stay_pos (f := fun u => gapAt W d y u - X u.toNNReal) (hc.sub hXc.continuousOn)
    (by show 0 < gapAt W d y d - X (d : ℝ).toNNReal; rw [hend]; linarith [hy.1]) fun a ha hpos =>
      gap_mono_right hA hF d y ha.1.le ha.2 le_rfl (fun u hu => him u ⟨ha.1.le.trans hu.1,hu.2⟩) fun u hu =>
        ⟨by have := hpos u hu; unfold gapAt at this; linarith, (hst u ⟨ha.1.trans_le hu.1,hu.2⟩).2⟩
  rw [hend] at hp
  set D := (y - W d) - X d with hD
  have hD0 : 0 < D := by rw [hD]; linarith [hy.1]
  have ha : (0 : ℝ) < d / 2 := by linarith
  have hab : (d : ℝ) / 2 ≤ d := by linarith
  have hin : ∀ u ∈ Icc ((d : ℝ) / 2) d, (coverStep W u.toNNReal d y).re-W u.toNNReal ∈ Ioo 0 (2*π) := fun u hu =>
    hst u ⟨ha.trans_le hu.1, hu.2⟩
  have i1 := back_integral hA d y ha.le hab le_rfl (fun u hu => him u ⟨ha.le.trans hu.1, hu.2⟩) hin
  have i2 := hF.integral ha.le h0.le
  have i3 := intervalIntegral.integral_mono_ae_restrict hab
    (((continuousOn_backcot hA d y le_rfl hin).intervalIntegrable_of_Icc hab).add (intervalIntegrable_const (c := D / 2)))
    (hF.integrable ha.le h0.le) (by
      filter_upwards [hF.ae_mem ha.le h0.le,ae_restrict_mem measurableSet_Icc] with u hu huI
      have h1 := hp u ⟨ha.trans_le huI.1, huI.2⟩
      unfold gapAt at h1
      have h2 := cot_gap hu.1 (y := (coverStep W u.toNNReal d y).re-W u.toNNReal) (by linarith) (hin u huI).2
      linarith)
  rw [intervalIntegral.integral_add ((continuousOn_backcot hA d y le_rfl hin).intervalIntegrable_of_Icc hab)
    intervalIntegrable_const, i1, i2, intervalIntegral.integral_const, smul_eq_mul] at i3
  have h3 := (hin _ ⟨le_rfl, hab⟩).2
  have h4 := (hF.mem ((d : ℝ) / 2).toNNReal).1
  have h5 := gapAt_end hA d y
  unfold gapAt at h5
  rw [Real.toNNReal_coe] at i3 h5
  nlinarith

end

/-- **The points strictly between the tip and the force are visible.** -/
theorem vis_side {e : PlaneRay} (h : Fine e) {t θ : ℝ}
    (hθ : θ + e.U t ∈ Ioo 0 (2 * π - e.X t) ∨ θ + e.U t ∈ Ioo (2 * π - e.X t) (2 * π)) : Vis e t (θ : ℂ) := by
  refine ⟨by simp, fun h0 => ?_⟩
  have hz : e.inv t (cpt θ) = pt 0 := by rw [← h0, exp_real]; rfl
  have key : ∀ c ≤ t, (t - c) * |2 * π - e.X t - (θ + e.U t)| ≤ 8 * π := by
    intro c hct
    have him := win_im h.good hct hz (zero_mem_trace e c)
    have hne := win_ne h.good hct hz (zero_mem_trace e c) fun s _ _ => h.ne s
    have hA := drv_allGen h.gen c
    have hF := drv_forceEq (h.good.passive c)
    have hd := coe_len hct
    rcases hθ with hθ | hθ
    · have h1 := grow_lower hA hF him hne (by rw [drv_end hct, gapOf_end hct, sub_neg_eq_add]; exact hθ)
      rw [drv_end hct, gapOf_end hct, sub_neg_eq_add, hd] at h1
      rwa [abs_of_pos (by linarith [hθ.2])]
    · have h1 := grow_upper hA hF him hne (by rw [drv_end hct, gapOf_end hct, sub_neg_eq_add]; exact hθ)
      rw [drv_end hct, gapOf_end hct, sub_neg_eq_add, hd] at h1
      rw [abs_of_neg (by linarith [hθ.1])]
      linarith
  have hδ : 0 < |2 * π - e.X t - (θ + e.U t)| := abs_pos.2 (by
    rcases hθ with hθ | hθ
    · exact (show 0 < 2 * π - e.X t - (θ + e.U t) by linarith [hθ.2]).ne'
    · exact (show 2 * π - e.X t - (θ + e.U t) < 0 by linarith [hθ.1]).ne)
  set δ := |2 * π - e.X t - (θ + e.U t)|
  have h1 := key (t - (8 * π + 1) / δ) (by have : 0 < (8 * π + 1) / δ := by positivity
                                           linarith)
  rw [sub_sub_cancel, div_mul_cancel₀ _ hδ.ne'] at h1
  linarith

/-- The same on the left of the tip. -/
theorem vis_side' {e : PlaneRay} (h : Fine e) {t θ : ℝ}
    (hθ : θ + e.U t ∈ Ioo 0 (2 * π - e.X t) ∨ θ + e.U t ∈ Ioo (-e.X t) 0) : Vis e t (θ : ℂ) := by
  rcases hθ with hθ | hθ
  · exact vis_side h (Or.inl hθ)
  · have h1 := vis_shift (vis_side h (t := t) (θ := θ + 2 * π) (Or.inr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)) 1
    simpa using h1

end IGBlueprint.Lib.N40_4Fin
