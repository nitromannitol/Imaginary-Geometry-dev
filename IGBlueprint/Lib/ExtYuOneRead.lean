import IGBlueprint.Lib.ExtYuOneTrack
import IGBlueprint.Lib.ExtYuRatio

/-!
# Side ratios and side derivatives as limits along the flow
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open IGBlueprint.Lib.N7_2Fin (Shore Mk drR gS Nrm)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtYuOne

open IGBlueprint IGBlueprint.Lib

section Real

variable {W U Y : ℝ → ℝ} {x : ℝ}

/-- `1 / (Y U)` is integrable for a track from a positive point. -/
theorem Tk.int_mul (hU : Tk W 0 U) (hx : 0 < x) (hY : Tk W x Y) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => 1 / (Y s * U s)) volume 0 t := by
  have hpos : ∀ s ∈ uIcc 0 t, Y s ≠ 0 := fun s hs => by
    rw [uIcc_of_le ht] at hs
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, hY.zero]; exact hx.ne'
    · exact (hY.pos s h).ne'
  have h1 : ContinuousOn (fun s => 1 / Y s) (uIcc 0 t) := continuousOn_const.div hY.cont.continuousOn hpos
  refine ((hU.int t ht).continuousOn_mul h1).congr fun s _ => ?_
  simp only [one_div, mul_inv]

/-- The gap to the leftmost point. -/
theorem Tk.gap (hU : Tk W 0 U) (hx : 0 < x) (hY : Tk W x Y) {t : ℝ} (ht : 0 ≤ t) :
    Y t - U t = x * Real.exp (-(2 * ∫ s in (0 : ℝ)..t, 1 / (Y s * U s))) := by
  have hi := Tk.int_mul hU hx hY ht
  set I : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, 1 / (Y s * U s) with hI
  have hIc : ContinuousOn I (Icc 0 t) := by
    have := intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
    rwa [uIcc_of_le ht] at this
  have hd : ∀ u, 0 ≤ u → Y u - U u = x + 2 * ((∫ s in (0 : ℝ)..u, 1 / Y s) - ∫ s in (0 : ℝ)..u, 1 / U s) :=
    fun u hu => by rw [hY.eq u hu, hU.eq u hu]; ring
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
    (f := fun u => (Y u - U u) * Real.exp (2 * I u)) (f' := fun _ => 0)
    (((hY.cont.sub hU.cont).continuousOn).mul (Real.continuous_exp.comp_continuousOn
      (continuousOn_const.mul hIc))) (fun u hu => ?_) (by simp)
  · have hI0 : I 0 = 0 := by simp [hI]
    simp only [intervalIntegral.integral_zero, hI0, mul_zero, Real.exp_zero, mul_one, hY.zero, hU.zero,
      sub_zero] at key
    have h1 : (Y t - U t) * Real.exp (2 * I t) = x := by linarith
    have : Y t - U t = x * (Real.exp (2 * I t))⁻¹ := by
      rw [← h1, mul_assoc, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    rw [this, Real.exp_neg]
  · have hYp := hY.pos u hu.1
    have hUp := hU.pos u hu.1
    have hsm : ∀ {g : ℝ → ℝ} (hg : ContinuousOn g (Ioi 0)) (hgi : IntervalIntegrable g volume 0 u),
        HasDerivAt (fun v => ∫ s in (0 : ℝ)..v, g s) (g u) u := fun hg hgi =>
      intervalIntegral.integral_hasDerivAt_right hgi (hg.stronglyMeasurableAtFilter isOpen_Ioi _ hu.1)
        (hg.continuousAt (Ioi_mem_nhds hu.1))
    have cY : ContinuousOn (fun s => 1 / Y s) (Ioi 0) :=
      continuousOn_const.div hY.cont.continuousOn fun s hs => (hY.pos s hs).ne'
    have cU : ContinuousOn (fun s => 1 / U s) (Ioi 0) :=
      continuousOn_const.div hU.cont.continuousOn fun s hs => (hU.pos s hs).ne'
    have cYU : ContinuousOn (fun s => 1 / (Y s * U s)) (Ioi 0) :=
      continuousOn_const.div (hY.cont.mul hU.cont).continuousOn fun s hs =>
        (mul_pos (hY.pos s hs) (hU.pos s hs)).ne'
    have h1 : HasDerivAt (fun v => Y v - U v) (2 * (1 / Y u - 1 / U u)) u := by
      have := (((hsm cY (hY.int u hu.1.le)).sub (hsm cU (hU.int u hu.1.le))).const_mul 2).const_add x
      refine this.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hu.1] with v hv using hd v (le_of_lt hv)
    have h2 := (((hsm cYU (Tk.int_mul hU hx hY hu.1.le)).const_mul 2).exp)
    refine (h1.mul h2).congr_deriv ?_
    show 2 * (1 / Y u - 1 / U u) * Real.exp (2 * I u) + (Y u - U u) *
      (Real.exp (2 * I u) * (2 * (1 / (Y u * U u)))) = 0
    field_simp
    ring

/-- The inverse side derivative without the singular integral. -/
theorem Tk.dq_eq (hU : Tk W 0 U) (hx : 0 < x) (hY : Tk W x Y) {t : ℝ} (ht : 0 ≤ t) :
    dq U Y t = ((x * Real.exp (-∫ s in (0 : ℝ)..t, 2 / Y s ^ 2)) / (Y t - U t))⁻¹ := by
  have hi := Tk.int_mul hU hx hY ht
  have hYp : ∀ s ∈ uIcc 0 t, Y s ≠ 0 := fun s hs => by
    rw [uIcc_of_le ht] at hs
    rcases hs.1.eq_or_lt with h | h
    · rw [← h, hY.zero]; exact hx.ne'
    · exact (hY.pos s h).ne'
  have hi2 : IntervalIntegrable (fun s => 2 / Y s ^ 2) volume 0 t :=
    (continuousOn_const.div (hY.cont.pow 2).continuousOn fun s hs => pow_ne_zero 2 (hYp s hs)).intervalIntegrable
  have e : (∫ s in (0 : ℝ)..t, 2 * (Y s - U s) / (Y s ^ 2 * U s)) =
      2 * (∫ s in (0 : ℝ)..t, 1 / (Y s * U s)) - ∫ s in (0 : ℝ)..t, 2 / Y s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hi.const_mul 2) hi2]
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs => ?_)
    rw [uIoc_of_le ht] at hs
    have h1 := (hY.pos s hs.1).ne'
    have h2 := (hU.pos s hs.1).ne'
    show 2 * (Y s - U s) / (Y s ^ 2 * U s) = 2 * (1 / (Y s * U s)) - 2 / Y s ^ 2
    field_simp
  rw [dq, e, Tk.gap hU hx hY ht, neg_sub, Real.exp_sub, inv_div, Real.exp_neg, Real.exp_neg]
  have h3 := (Real.exp_pos (∫ s in (0 : ℝ)..t, 2 / Y s ^ 2)).ne'
  have h4 := (Real.exp_pos (2 * ∫ s in (0 : ℝ)..t, 1 / (Y s * U s))).ne'
  field_simp

theorem Tk.lt (hU : Tk W 0 U) (hx : 0 < x) (hY : Tk W x Y) {t : ℝ} (ht : 0 ≤ t) : U t < Y t := by
  have := Tk.gap hU hx hY ht
  have h2 : 0 < x * Real.exp (-(2 * ∫ s in (0 : ℝ)..t, 1 / (Y s * U s))) := by positivity
  linarith

theorem dq_pos (U Y : ℝ → ℝ) (t : ℝ) : 0 < dq U Y t := Real.exp_pos _

theorem Tk.dq_le (hU : Tk W 0 U) (hx : 0 < x) (hY : Tk W x Y) {t : ℝ} (ht : 0 ≤ t) : dq U Y t ≤ 1 := by
  rw [dq, Real.exp_le_one_iff, neg_nonpos]
  refine intervalIntegral.integral_nonneg_of_ae_restrict ht ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 ?_
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with s hs hst
  have h0 : 0 < s := lt_of_le_of_ne hst.1 (Ne.symm hs)
  have h1 := hY.pos s h0
  have h2 := hU.pos s h0
  have h3 := (Tk.lt hU hx hY hst.1).le
  show 0 ≤ 2 * (Y s - U s) / (Y s ^ 2 * U s)
  have : 0 ≤ Y s - U s := by linarith
  positivity

end Real

section Curve

variable {a : Stage} {U : ℝ → ℝ}

theorem tend_real {g : ℝ≥0 → ℝ} {G : ℝ → ℝ} {l : ℝ} (h : Tendsto g atTop (𝓝 l))
    (e : ∀ t : ℝ≥0, g t = G t) : Tendsto (fun t : ℝ≥0 => G t) atTop (𝓝 l) := by
  simpa only [← e] using h

/-- **The side ratio is the limit of the ratios of the flow.** -/
theorem rq_lim (h : Shore a .right) (hN : Nrm a.path .right) (h0 : Mk a .right 0 fun t : ℝ≥0 => U t)
    {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    Tendsto (fun t : ℝ≥0 => rq U (fx a u) (fx a v) t) atTop (𝓝 (sideRatio a.path u v)) := by
  have h1 := Mk.ratio_lim h h0 (mk_fx h hu) (mk_fx h hv) (ray_pos hv)
  have e : ∀ x : ℝ, 0 < x → |gS a.path .right x| = gS a.path .right x := fun x hx => by
    have h3 : 0 < gS a.path .right x := by
      have h4 : 0 < Side.right.sign * gS a.path .right x := (hN.inv _ (ray_pos hx)).1
      simpa [Side.sign, Side.select] using h4
    exact abs_of_pos h3
  rw [hN.rEq (ray_pos hu) (ray_pos hv), e u hu, e v hv]
  exact h1

/-- **The side derivative is the limit of the derivatives of the flow.** -/
theorem dq_lim (h : Shore a .right) (hN : Nrm a.path .right) (h0 : Mk a .right 0 fun t : ℝ≥0 => U t)
    (hU : Tk (drR a) 0 U) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ≥0 => dq U (fx a x) t) atTop (𝓝 (sideD a.path x)⁻¹) := by
  have h1 := (Mk.der_lim h h0 (mk_fx h hx) (ray_pos hx)).const_mul x
  have h3 : 0 < gS a.path .right x := by
    have h4 : 0 < Side.right.sign * gS a.path .right _ := (hN.inv _ (ray_pos hx)).1
    simpa [Side.sign, Side.select] using h4
  have e : x * (deriv (gS a.path .right) x / gS a.path .right x) = sideD a.path x := by
    rw [hN.dEq (ray_pos hx), abs_of_pos hx, abs_of_pos h3]; ring
  rw [e] at h1
  refine (h1.inv₀ (hN.sideD_pos (ray_pos hx)).ne').congr fun t => ?_
  rw [Tk.dq_eq hU hx (tk_fx h hx) t.coe_nonneg, mul_div_assoc]
  congr 4
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  rw [uIcc_of_le t.coe_nonneg] at hs
  simp only [Real.coe_toNNReal s hs.1]

end Curve

end IGBlueprint.Lib.ExtYuOne
