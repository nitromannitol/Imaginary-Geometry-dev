import IGBlueprint.Lib.ExtYuOneFlow

/-! # Deterministic facts on the flow `Tk`: comparison, stability, two-point identity -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.ExtYuFlow

open IGBlueprint.Lib.ExtYuOne
open IGBlueprint.Lib.ExtZhan (one_side compare contOn_int sub_int)

variable {β f W W' Y Y' Z A B : ℝ → ℝ} {x x₀ x' a b t T D : ℝ}

/-- Pushing the driver to the left and moving the starting point to the right increases the image. -/
theorem mono (hW : Pushed β f W) (hx : x₀ ≤ x) (hZ : Tk β x₀ Z) (hY : Tk W x Y) (ht : 0 ≤ t) :
    Z t ≤ Y t := by
  have h := one_side (d := fun t => Z t - Y t) (f := fun s => 2 * (1 / Z s - 1 / Y s) - f s)
    (g := fun _ => 0) (u := 0) (u0 := x₀ - x) (T := t) le_rfl (by linarith)
    ((((hZ.int t ht).sub (hY.int t ht)).const_mul 2).sub (hW.int t ht)) intervalIntegrable_const
    (fun r hr => by
      rw [intervalIntegral.integral_sub (((hZ.int r hr.1).sub (hY.int r hr.1)).const_mul 2)
        (hW.int r hr.1), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hZ.int r hr.1) (hY.int r hr.1), hZ.eq r hr.1, hY.eq r hr.1,
        hW.eq r hr.1]
      ring)
    (ae_of_all _ fun s hs hpos => by
      have a1 := hY.pos s hs.1
      have : 1 / Z s ≤ 1 / Y s := one_div_le_one_div_of_le a1 (by linarith)
      have := hW.nn s hs.1
      simp only [abs_zero]; linarith) t ⟨ht, le_rfl⟩
  simp only [abs_zero, intervalIntegral.integral_zero, add_zero] at h
  linarith

theorem pushed_self (β : ℝ → ℝ) : Pushed β (fun _ => 0) β :=
  ⟨fun _ _ => intervalIntegrable_const, fun _ _ => le_rfl, fun t _ => by simp⟩

theorem lip_aux (hY : Tk W x Y) (hY' : Tk W' x' Y') (hT : 0 ≤ T)
    (hD : ∀ t ∈ Icc 0 T, |W t - W' t| ≤ D) : ∀ t ∈ Icc 0 T, Y t - Y' t ≤ |x - x'| + 2 * D := by
  intro t ht
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD t ht)
  have h1 := one_side (d := fun t => (Y t + W t) - (Y' t + W' t) - D)
    (f := fun s => 2 * (1 / Y s - 1 / Y' s)) (g := fun _ => 0) (u := |x - x'|)
    (u0 := x - x' - D) (T := T) (abs_nonneg _) (by linarith [le_abs_self (x - x')])
    (((hY.int T hT).sub (hY'.int T hT)).const_mul 2) intervalIntegrable_const
    (fun r hr => by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hY.int r hr.1) (hY'.int r hr.1), hY.eq r hr.1, hY'.eq r hr.1]
      ring)
    (ae_of_all _ fun s hs hpos => by
      have a1 := hY'.pos s hs.1
      have a3 := abs_le.1 (hD s ⟨hs.1.le, hs.2⟩)
      have : 1 / Y s ≤ 1 / Y' s := one_div_le_one_div_of_le a1 (by linarith)
      simp only [abs_zero]; linarith) t ht
  simp only [abs_zero, intervalIntegral.integral_zero, add_zero] at h1
  linarith [(abs_le.1 (hD t ht)).1]

/-- The flow is Lipschitz in the driver and in the starting point. -/
theorem lip (hY : Tk W x Y) (hY' : Tk W' x' Y') (hT : 0 ≤ T)
    (hD : ∀ t ∈ Icc 0 T, |W t - W' t| ≤ D) : ∀ t ∈ Icc 0 T, |Y t - Y' t| ≤ |x - x'| + 2 * D := by
  intro t ht
  have h1 := lip_aux hY hY' hT hD t ht
  have h2 := lip_aux hY' hY hT (fun t ht => by rw [abs_sub_comm]; exact hD t ht) t ht
  rw [abs_sub_comm x' x] at h2
  exact abs_le.2 ⟨by linarith, h1⟩

theorem Tk.nonneg (h : Tk W x Y) (hx : 0 ≤ x) (ht : 0 ≤ t) : 0 ≤ Y t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [h.zero]; exact hx
  · exact (h.pos t ht).le

theorem Tk.pos' (h : Tk W x Y) (hx : 0 < x) (ht : 0 ≤ t) : 0 < Y t := by
  rcases ht.eq_or_lt with rfl | ht
  · rw [h.zero]; exact hx
  · exact h.pos t ht

/-- The lower bound that does not degenerate at time zero. -/
theorem low (hW : Pushed β f W) (hZ : Tk β 0 Z) (hY : Tk W x Y) (ha : 0 ≤ a) (hx : a ≤ x) (ht : 0 ≤ t) :
    max (Z t) (a - β t) ≤ Y t := by
  refine max_le (mono hW (ha.trans hx) hZ hY ht) ?_
  have h1 := hY.eq t ht
  have h2 := hW.eq t ht
  have h3 : 0 ≤ ∫ s in (0 : ℝ)..t, 1 / Y s := intervalIntegral.integral_nonneg ht fun s hs =>
    one_div_nonneg.2 (Tk.nonneg hY (ha.trans hx) hs.1)
  have h4 : 0 ≤ ∫ s in (0 : ℝ)..t, f s := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict ht ?_
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun s hs => hW.nn s hs.1)
  linarith

theorem Tk.drive_zero (h : Tk β 0 Z) : β 0 = 0 := by
  have := h.eq 0 le_rfl
  rw [h.zero] at this
  simp at this; linarith

theorem low_pos (hZ : Tk β 0 Z) (ha : 0 < a) (ht : 0 ≤ t) : 0 < max (Z t) (a - β t) := by
  rcases ht.eq_or_lt with rfl | ht
  · refine lt_max_of_lt_right ?_
    rw [Tk.drive_zero hZ]; linarith
  · exact lt_max_of_lt_left (hZ.pos t ht)

theorem low_inv (hW : Pushed β f W) (hZ : Tk β 0 Z) (hY : Tk W x Y) (ha : 0 < a) (hx : a ≤ x) {S : ℝ}
    (hS : ∀ t ∈ Icc 0 T, 1 / max (Z t) (a - β t) ≤ S) : ∀ t ∈ Icc 0 T, 0 < Y t ∧ 1 / Y t ≤ S :=
  fun t ht => ⟨Tk.pos' hY (ha.trans_le hx) ht.1, (one_div_le_one_div_of_le (low_pos hZ ha ht.1)
    (low hW hZ hY ha.le hx ht.1)).trans (hS t ht)⟩

/-- A linear equation with a rate that may be singular at `0`. -/
theorem lin_eq {d r : ℝ → ℝ} (hT : 0 ≤ T) (hd : ContinuousOn d (Icc 0 T)) (hr : ContinuousOn r (Ioi 0))
    (hri : IntervalIntegrable r volume 0 T) (hrd : IntervalIntegrable (fun s => r s * d s) volume 0 T)
    (h : ∀ t ∈ Icc 0 T, d t = d 0 - ∫ s in (0 : ℝ)..t, r s * d s) :
    d T = d 0 * Real.exp (-∫ s in (0 : ℝ)..T, r s) := by
  have hcI := contOn_int hT hri 0
  simp only [zero_add] at hcI
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (f := fun t => d t * Real.exp (∫ s in (0 : ℝ)..t, r s)) (f' := fun _ => 0)
    (hd.mul (Real.continuous_exp.comp_continuousOn hcI)) (fun t ht => by
      have hsub := sub_int hri le_rfl ht.1.le ht.2.le
      have hsub' := sub_int hrd le_rfl ht.1.le ht.2.le
      have hrc : ContinuousAt r t := hr.continuousAt (Ioi_mem_nhds ht.1)
      have hdc : ContinuousAt d t := hd.continuousAt (Icc_mem_nhds ht.1 ht.2)
      have hdo : ContinuousOn d (Ioo 0 T) := hd.mono Ioo_subset_Icc_self
      have e1 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, r s) (r t) t :=
        intervalIntegral.integral_hasDerivAt_right hsub.1
          (hr.stronglyMeasurableAtFilter isOpen_Ioi _ ht.1) hrc
      have e2 : HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, r s * d s) (r t * d t) t :=
        intervalIntegral.integral_hasDerivAt_right hsub'.1
          (((hr.mono Ioo_subset_Ioi_self).mul hdo).stronglyMeasurableAtFilter isOpen_Ioo _ ht)
          (hrc.mul hdc)
      have e3 : HasDerivAt d (-(r t * d t)) t := by
        refine (e2.const_sub (d 0)).congr_of_eventuallyEq ?_
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with q hq using h q hq
      refine (e3.mul e1.exp).congr_deriv ?_
      ring) intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, intervalIntegral.integral_same, Real.exp_zero, mul_one] at key
  rw [Real.exp_neg, ← div_eq_mul_inv, eq_div_iff (Real.exp_pos _).ne']
  linarith

/-- **The two-point identity**, also from the image of `0⁺`. -/
theorem gap (hA : Tk W a A) (hB : Tk W b B) (hb : 0 < b) (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => 2 / (A s * B s)) volume 0 t ∧
    B t - A t = (b - a) * Real.exp (-∫ s in (0 : ℝ)..t, 2 / (A s * B s)) := by
  have hBc : ContinuousOn (fun s => 2 / B s) (uIcc 0 t) := by
    rw [uIcc_of_le ht]
    exact continuousOn_const.div hB.cont.continuousOn fun s hs => (Tk.pos' hB hb hs.1).ne'
  have hi : IntervalIntegrable (fun s => 2 / (A s * B s)) volume 0 t := by
    refine ((hA.int t ht).mul_continuousOn hBc).congr fun s _ => ?_
    simp only [div_eq_mul_inv, mul_inv]; ring
  refine ⟨hi, ?_⟩
  have hc : Continuous fun s => B s - A s := hB.cont.sub hA.cont
  have h := lin_eq (d := fun s => B s - A s) (r := fun s => 2 / (A s * B s)) ht hc.continuousOn
    (continuousOn_const.div (hA.cont.mul hB.cont).continuousOn fun s hs =>
      (mul_pos (hA.pos s hs) (hB.pos s hs)).ne') hi (hi.mul_continuousOn hc.continuousOn)
    fun r hr => by
      have e : (∫ s in (0 : ℝ)..r, 2 / (A s * B s) * (B s - A s)) =
          ∫ s in (0 : ℝ)..r, 2 * (1 / A s - 1 / B s) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
        rw [uIoc_of_le hr.1] at hs
        have h1 := (hA.pos s hs.1).ne'
        have h2 := (hB.pos s hs.1).ne'
        field_simp
      rw [e, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_sub (hA.int r hr.1) (hB.int r hr.1), hA.zero, hB.zero, hA.eq r hr.1,
        hB.eq r hr.1]
      ring
  rw [hA.zero, hB.zero] at h
  exact h

/-- Grönwall's inequality in integral form. -/
theorem gronwall {φ : ℝ → ℝ} {c K : ℝ} (hφ : Continuous φ) (hK : 0 ≤ K)
    (h : ∀ t ∈ Icc 0 T, φ t ≤ c + K * ∫ s in (0 : ℝ)..t, φ s) :
    ∀ t ∈ Icc 0 T, φ t ≤ c * Real.exp (K * t) := by
  intro t ht
  let g : ℝ → ℝ := fun t => (c + K * ∫ s in (0 : ℝ)..t, φ s) * Real.exp (-(K * t))
  have hg : ∀ r, HasDerivAt g ((K * φ r) * Real.exp (-(K * r)) +
      (c + K * ∫ s in (0 : ℝ)..r, φ s) * (Real.exp (-(K * r)) * (-(K * 1)))) r := fun r =>
    (((hφ.integral_hasStrictDerivAt 0 r).hasDerivAt.const_mul K).const_add c).mul
      (((hasDerivAt_id r).const_mul K).neg.exp)
  have hanti : AntitoneOn g (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun r _ => (hg r).continuousAt.continuousWithinAt)
      (fun r _ => (hg r).differentiableAt.differentiableWithinAt) fun r hr => ?_
    rw [interior_Icc] at hr
    rw [(hg r).deriv]
    have h1 := h r ⟨hr.1.le, hr.2.le⟩
    have h2 := Real.exp_pos (-(K * r))
    have h3 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hK h2.le)
    nlinarith
  have h1 := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  simp only [g, intervalIntegral.integral_same, mul_zero, add_zero, neg_zero, Real.exp_zero, mul_one] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)] at h1
  exact (h t ht).trans h1

end IGBlueprint.Lib.ExtYuFlow
