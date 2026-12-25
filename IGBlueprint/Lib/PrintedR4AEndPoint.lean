import IGBlueprint.Lib.PrintedR4ALawData

/-!
# The angles seen from the point, with one more force point
-/

set_option autoImplicit false

noncomputable section

open Set Real
open scoped Classical

namespace IGBlueprint.PrintedIV.EndPoint

open IGBlueprint.PrintedIV.DriveLaw

/-- The angle of the new force point for the side `ε`, seen from `ξ`. -/
def bb (ε : ℝ) (ξ : ℂ) : ℝ :=
  if ε = 1 then min (ξ.arg + π / 2) (π - 1 / 16) else max (ξ.arg - π / 2) (1 / 16)

/-- The distance from the driver to the new force point at the start. -/
def uu (ε : ℝ) (ξ : ℂ) : ℝ := ε * (ξ.re - ξ.im * (cos (bb ε ξ) / sin (bb ε ξ)))

/-- The difference of the two angles, in `(0, 2π)` while the point is alive. -/
def gam (ε : ℝ) (ξ : ℂ) (U : ℝ) : ℝ := 2 * (ξ.arg - (ξ - (ε * U : ℝ)).arg) + π * (1 + ε)

/-- The angle stays in the good range. -/
def Good (ε : ℝ) (ξ : ℂ) (U : ℝ) : Prop := gam ε ξ U ∈ Icc (π / 4) (7 * π / 4)

theorem arg_mem {w : ℂ} (hw : 0 < w.im) : 0 < w.arg ∧ w.arg < π := by
  have h1 : 0 ≤ w.arg := Complex.arg_nonneg_iff.2 hw.le
  have h2 : w.arg ≠ 0 := fun h => hw.ne' (Complex.arg_eq_zero_iff.1 h).2
  refine ⟨lt_of_le_of_ne h1 (Ne.symm h2), lt_of_le_of_ne (Complex.arg_le_pi w) fun h => ?_⟩
  exact hw.ne' (Complex.arg_eq_pi_iff.1 h).2

theorem bb_mem {ε : ℝ} {ξ : ℂ} (hξ : 0 < ξ.im) : bb ε ξ ∈ Icc (1 / 16) (π - 1 / 16) := by
  obtain ⟨h1, h2⟩ := arg_mem hξ
  have h3 := pi_gt_three
  unfold bb
  split_ifs
  · exact ⟨le_min (by linarith) (by linarith), min_le_right _ _⟩
  · exact ⟨le_max_right _ _, max_le (by linarith) (by linarith)⟩

theorem sin_bb_pos {ε : ℝ} {ξ : ℂ} (hξ : 0 < ξ.im) : 0 < sin (bb ε ξ) := by
  have h := bb_mem (ε := ε) hξ
  exact sin_pos_of_pos_of_lt_pi (lt_of_lt_of_le (by norm_num) h.1)
    (lt_of_le_of_lt h.2 (by linarith))

theorem arg_sub_cot {ξ : ℂ} (hξ : 0 < ξ.im) {b : ℝ} (h0 : 0 < b) (h1 : b < π) :
    (ξ - (ξ.re - ξ.im * (cos b / sin b) : ℝ)).arg = b := by
  have hs : 0 < sin b := sin_pos_of_pos_of_lt_pi h0 h1
  have e : ξ - (ξ.re - ξ.im * (cos b / sin b) : ℝ)
      = ((ξ.im / sin b : ℝ) : ℂ) * (Complex.cos b + Complex.sin b * Complex.I) := by
    have hs' : (sin b : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    apply Complex.ext
    · simp [← Complex.ofReal_div, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      field_simp
    · simp [← Complex.ofReal_div, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
      field_simp
  rw [e, Complex.arg_mul_cos_add_sin_mul_I (div_pos hξ hs)]
  exact ⟨by linarith [pi_pos], h1.le⟩

theorem sub_uu {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (ξ : ℂ) :
    ((ε * uu ε ξ : ℝ)) = ξ.re - ξ.im * (cos (bb ε ξ) / sin (bb ε ξ)) := by
  have h : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  rw [uu, ← mul_assoc, h, one_mul]

theorem gam_uu {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {ξ : ℂ} (hξ : 0 < ξ.im) :
    gam ε ξ (uu ε ξ) = 2 * (ξ.arg - bb ε ξ) + π * (1 + ε) := by
  have h := bb_mem (ε := ε) hξ
  unfold gam
  rw [sub_uu hε, arg_sub_cot hξ (lt_of_lt_of_le (by norm_num) h.1)
    (lt_of_le_of_lt h.2 (by linarith))]

/-- At the start the difference of the angles is near `π`, for the side chosen by the angle. -/
theorem gam_start {ε : ℝ} {ξ : ℂ} (hξ : 0 < ξ.im)
    (hε : ε = if ξ.arg ≤ π / 2 then 1 else -1) :
    gam ε ξ (uu ε ξ) ∈ Icc (π - 1 / 8) (π + 1 / 8) := by
  have h12 : ε = 1 ∨ ε = -1 := by
    rw [hε]; split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨h1, h2⟩ := arg_mem hξ
  have h3 := pi_gt_three
  rw [gam_uu h12 hξ]
  by_cases ha : ξ.arg ≤ π / 2
  · rw [if_pos ha] at hε
    subst hε
    unfold bb
    rw [if_pos rfl]
    rcases le_total (ξ.arg + π / 2) (π - 1 / 16) with h | h
    · rw [min_eq_left h]; constructor <;> linarith
    · rw [min_eq_right h]; constructor <;> linarith
  · rw [if_neg ha] at hε
    subst hε
    unfold bb
    rw [if_neg (by norm_num : (-1 : ℝ) ≠ 1)]
    push Not at ha
    rcases le_total (ξ.arg - π / 2) (1 / 16) with h | h
    · rw [max_eq_right h]; constructor <;> linarith
    · rw [max_eq_left h]; constructor <;> linarith

theorem sub_eq_cot {w : ℂ} (hw : 0 < w.im) : w.re = w.im * (cos w.arg / sin w.arg) := by
  have hn : 0 < ‖w‖ := norm_pos_iff.2 fun h => hw.ne' (by rw [h]; rfl)
  obtain ⟨h1, h2⟩ := arg_mem hw
  have hs : 0 < sin w.arg := sin_pos_of_pos_of_lt_pi h1 h2
  have hr : w.re = ‖w‖ * cos w.arg := (Complex.norm_mul_cos_arg w).symm
  have hi : w.im = ‖w‖ * sin w.arg := (Complex.norm_mul_sin_arg w).symm
  calc w.re = ‖w‖ * cos w.arg := hr
    _ = (‖w‖ * sin w.arg) * (cos w.arg / sin w.arg) := by field_simp
    _ = w.im * (cos w.arg / sin w.arg) := by rw [← hi]

/-- The law of sines. -/
theorem sines {ξ : ℂ} (hξ : 0 < ξ.im) (u : ℝ) :
    u * (sin ξ.arg * sin (ξ - (u : ℂ)).arg) = ξ.im * sin ((ξ - (u : ℂ)).arg - ξ.arg) := by
  have him : (ξ - (u : ℂ)).im = ξ.im := by simp
  have hw : 0 < (ξ - (u : ℂ)).im := by rw [him]; exact hξ
  have h1 := sub_eq_cot hξ
  have h2 := sub_eq_cot hw
  rw [him, Complex.sub_re, Complex.ofReal_re] at h2
  have s1 : 0 < sin ξ.arg := sin_pos_of_pos_of_lt_pi (arg_mem hξ).1 (arg_mem hξ).2
  have s2 : 0 < sin (ξ - (u : ℂ)).arg := sin_pos_of_pos_of_lt_pi (arg_mem hw).1 (arg_mem hw).2
  have e : u = ξ.im * (cos ξ.arg / sin ξ.arg)
      - ξ.im * (cos (ξ - (u : ℂ)).arg / sin (ξ - (u : ℂ)).arg) := by linarith
  rw [sin_sub]
  generalize hA : ξ.arg = A at *
  generalize hB : (ξ - (u : ℂ)).arg = B at *
  conv_lhs => rw [e]
  field_simp

/-- In the good range the new force point is away from the driver. -/
theorem good_bound {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {ξ : ℂ} (hξ : 0 < ξ.im) {U : ℝ}
    (h : Good ε ξ U) : ξ.im * sin (π / 8) ≤ U := by
  have hw : 0 < (ξ - ((ε * U : ℝ) : ℂ)).im := by simpa using hξ
  set a := ξ.arg with ha
  set b := (ξ - ((ε * U : ℝ) : ℂ)).arg with hb
  have s1 : 0 < sin a := sin_pos_of_pos_of_lt_pi (arg_mem hξ).1 (arg_mem hξ).2
  have s2 : 0 < sin b := sin_pos_of_pos_of_lt_pi (arg_mem hw).1 (arg_mem hw).2
  have hpi := pi_pos
  have hsin : ∀ x, x ∈ Icc (π / 8) (7 * π / 8) → sin (π / 8) ≤ sin x := by
    intro x hx
    have hm := strictMonoOn_sin.monotoneOn
    rcases le_total x (π / 2) with h' | h'
    · exact hm ⟨by linarith, by linarith⟩ ⟨by linarith [hx.1], h'⟩ hx.1
    · rw [← sin_pi_sub x]
      exact hm ⟨by linarith, by linarith⟩ ⟨by linarith [hx.2], by linarith⟩ (by linarith [hx.2])
  have key : sin (π / 8) ≤ ε * sin (b - a) := by
    unfold Good gam at h
    rw [← ha, ← hb] at h
    rcases hε with h1 | h1
    · rw [h1] at h ⊢
      rw [one_mul]
      have e : sin (b - a) = sin (π - (b - a)) := (sin_pi_sub _).symm
      rw [e]
      exact hsin _ ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
    · rw [h1] at h ⊢
      rw [neg_one_mul, ← sin_neg]
      exact hsin _ ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
  have l := sines hξ (ε * U)
  rw [← ha, ← hb] at l
  have h2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have l' : U * (sin a * sin b) = ξ.im * (ε * sin (b - a)) := by
    linear_combination ε * l - U * (sin a * sin b) * h2
  have c0 : 0 ≤ sin (π / 8) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hU : 0 ≤ U := by
    have : 0 ≤ U * (sin a * sin b) := l' ▸ mul_nonneg hξ.le (c0.trans key)
    exact nonneg_of_mul_nonneg_left this (mul_pos s1 s2)
  calc ξ.im * sin (π / 8) ≤ ξ.im * (ε * sin (b - a)) := mul_le_mul_of_nonneg_left key hξ.le
    _ = U * (sin a * sin b) := l'.symm
    _ ≤ U * 1 := mul_le_mul_of_nonneg_left
        (mul_le_one₀ (sin_le_one _) s2.le (sin_le_one _)) hU
    _ = U := mul_one U

theorem sin_eighth_pos : 0 < sin (π / 8) :=
  sin_pos_of_pos_of_lt_pi (by linarith [pi_pos]) (by linarith [pi_pos])

theorem abs_cot_gam_le {ε : ℝ} {ξ : ℂ} {U : ℝ} (h : Good ε ξ U) :
    |cos (gam ε ξ U / 2) / sin (gam ε ξ U / 2)| ≤ (sin (π / 8))⁻¹ := by
  have hpi := pi_pos
  set x := gam ε ξ U / 2 with hx
  have h1 : π / 8 ≤ x := by rw [hx]; linarith [h.1]
  have h2 : x ≤ 7 * π / 8 := by rw [hx]; linarith [h.2]
  have hm := strictMonoOn_sin.monotoneOn
  have hs : sin (π / 8) ≤ sin x := by
    rcases le_total x (π / 2) with h' | h'
    · exact hm ⟨by linarith, by linarith⟩ ⟨by linarith, h'⟩ h1
    · rw [← sin_pi_sub x]
      exact hm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have c0 := sin_eighth_pos
  rw [abs_div, abs_of_pos (c0.trans_le hs), inv_eq_one_div]
  exact div_le_div₀ zero_le_one (abs_cos_le_one _) c0 hs

/-- **The drift with one more force point**, by the law of sines. -/
theorem drift_eq (α β : ℝ) {ε : ℝ} (hε : ε = 1 ∨ ε = -1) {ξ : ℂ} (hξ : 0 < ξ.im) {U : ℝ}
    (hU : U ≠ 0) :
    thf α β ξ + 2 * α / (ε * U)
      = 2 * (ξ⁻¹).im * (β + α * (cos (gam ε ξ U / 2) / sin (gam ε ξ U / 2))) := by
  have hw : 0 < (ξ - ((ε * U : ℝ) : ℂ)).im := by simpa using hξ
  have hε0 : ε ≠ 0 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hu : ε * U ≠ 0 := mul_ne_zero hε0 hU
  have l := sines hξ (ε * U)
  set u := ε * U with hue
  set a := ξ.arg with ha
  set b := (ξ - (u : ℂ)).arg with hb
  have s1 : 0 < sin a := sin_pos_of_pos_of_lt_pi (arg_mem hξ).1 (arg_mem hξ).2
  have s2 : 0 < sin b := sin_pos_of_pos_of_lt_pi (arg_mem hw).1 (arg_mem hw).2
  have sab : sin (b - a) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at l
    exact hu ((mul_eq_zero.1 l).resolve_right (mul_pos s1 s2).ne')
  have hg : gam ε ξ U / 2 = (a - b) + (if ε = 1 then π else 0) := by
    unfold gam
    rw [← hue, ← ha, ← hb]
    rcases hε with h | h
    · rw [h, if_pos rfl]; ring
    · rw [h, if_neg (by norm_num : (-1 : ℝ) ≠ 1)]; ring
  have hcot : cos (gam ε ξ U / 2) / sin (gam ε ξ U / 2) = cos (a - b) / sin (a - b) := by
    rw [hg]
    split_ifs
    · rw [cos_add_pi, sin_add_pi, neg_div_neg_eq]
    · rw [add_zero]
  have hn : 0 < ‖ξ‖ := norm_pos_iff.2 fun h => hξ.ne' (by rw [h]; rfl)
  have hre : ξ.re = ‖ξ‖ * cos a := (Complex.norm_mul_cos_arg ξ).symm
  have him : ξ.im = ‖ξ‖ * sin a := (Complex.norm_mul_sin_arg ξ).symm
  have hsq : Complex.normSq ξ = ‖ξ‖ ^ 2 := Complex.normSq_eq_norm_sq ξ
  have i1 : (ξ⁻¹).im = -(sin a) / ‖ξ‖ := by
    rw [Complex.inv_im, hsq, him]
    field_simp
  have i2 : (ξ⁻¹).re = cos a / ‖ξ‖ := by
    rw [Complex.inv_re, hsq, hre]
    field_simp
  have hu' : u = ‖ξ‖ * sin (b - a) / sin b := by
    rw [eq_div_iff s2.ne']
    have : u * sin b * sin a = ‖ξ‖ * sin (b - a) * sin a := by
      rw [him] at l
      linear_combination l
    exact mul_right_cancel₀ s1.ne' this
  have hab : sin (a - b) = -sin (b - a) := by rw [← sin_neg, neg_sub]
  have hcab : cos (a - b) = cos (b - a) := by rw [← cos_neg, neg_sub]
  have hcb : sin b = sin (b - a) * cos a + cos (b - a) * sin a := by
    rw [← sin_add, sub_add_cancel]
  rw [hcot, hab, hcab, thf, i1, i2, hu']
  field_simp
  rw [hcb]
  ring

end IGBlueprint.PrintedIV.EndPoint
