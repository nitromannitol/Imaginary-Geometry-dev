import MoT.S06O4A
import MoT.S06O4B

/-!
# 6.O4, part C: the kernel, the mixed kernel and the mean are even harmonic functions of `e^{-z}`
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S06O4

open S03F1 (kerH)
open Anc6 (mixKer rightStrip)

variable {f G : ℂ → ℂ} {V p : ℂ}

/-! ## `Reflects` -/

theorem Reflects.add {u v : ℂ → ℝ} (hu : Reflects u) (hv : Reflects v) : Reflects fun z => u z + v z := by
  obtain ⟨g, h1, h2, h3⟩ := hu
  obtain ⟨g', h1', h2', h3'⟩ := hv
  exact ⟨g + g', h1.add h1', fun ζ hζ => by simp only [Pi.add_apply]; rw [h2 ζ hζ, h2' ζ hζ],
    fun z hz => by simp only [Pi.add_apply]; rw [h3 z hz, h3' z hz]⟩

theorem Reflects.mul {u : ℂ → ℝ} (hu : Reflects u) (a : ℝ) : Reflects fun z => a * u z := by
  obtain ⟨g, h1, h2, h3⟩ := hu
  exact ⟨a • g, h1.const_smul, fun ζ hζ => by simp only [Pi.smul_apply]; rw [h2 ζ hζ],
    fun z hz => by simp only [Pi.smul_apply, smul_eq_mul]; rw [h3 z hz]⟩

theorem reflects_const (a : ℝ) : Reflects fun _ => a :=
  ⟨fun _ => a, InnerProductSpace.harmonicOnNhd_const a, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Reflects.congr {u v : ℂ → ℝ} (hu : Reflects u) (h : ∀ z ∈ points rightStrip, v z = u z) : Reflects v := by
  obtain ⟨g, h1, h2, h3⟩ := hu
  exact ⟨g, h1, h2, fun z hz => (h z hz).trans (h3 z hz)⟩

/-- `log |E|` for `E` holomorphic without zeros. -/
theorem harm_log {E : ℂ → ℂ} (hE : DifferentiableOn ℂ E (Metric.ball 0 1)) (h0 : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, E ζ ≠ 0) :
    InnerProductSpace.HarmonicOnNhd (fun ζ => Real.log ‖E ζ‖) (Metric.ball 0 1) := fun ζ hζ =>
  AnalyticAt.harmonicAt_log_norm (hE.analyticOnNhd Metric.isOpen_ball ζ hζ) (h0 ζ hζ)

theorem right_iff {z : ℂ} : z ∈ points rightStrip ↔ (0 < z.im ∧ z.im < π) ∧ 0 < z.re := by
  rw [S03F5.points_right]; rfl

theorem exp_right {z : ℂ} (hz : z ∈ points rightStrip) : Complex.exp (-z) ∈ Metric.ball (0 : ℂ) 1 :=
  exp_mem (right_iff.1 hz).2

theorem exp_im {z : ℂ} (hz : z ∈ points rightStrip) : (Complex.exp (-z)).im < 0 := by
  have h := right_iff.1 hz
  rw [Complex.exp_im, Complex.neg_im, Real.sin_neg]
  have := mul_pos (Real.exp_pos (-z).re) (Real.sin_pos_of_pos_of_lt_pi h.1.1 h.1.2)
  linarith

theorem star_ball {ζ : ℂ} (h : ζ ∈ Metric.ball (0 : ℂ) 1) : star ζ ∈ Metric.ball (0 : ℂ) 1 := by simpa using h

/-- Each point of the lower half of the disk is `e^{-z}`. -/
theorem exists_log {ζ : ℂ} (h : ζ ∈ Metric.ball (0 : ℂ) 1) (hi : ζ.im < 0) :
    ∃ z ∈ points rightStrip, Complex.exp (-z) = ζ := by
  have h1 : star ζ ∈ upB := ⟨by show 0 < (star ζ).im; simpa using hi, star_ball h⟩
  exact ⟨zc (star ζ), zc_mem h1, by rw [zc_exp (upB_ne h1), star_star]⟩

theorem Ext.half (hG : Ext f V p G) (h : HalfEnd f V p) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) (hi : ζ.im < 0) :
    0 < (G ζ).im := by
  obtain ⟨z, hz, rfl⟩ := exists_log hζ hi
  rw [hG.val z hz]; exact S03F1.mem_half.1 (h.conf.maps (right_sub hz))

theorem Ext.half' (hG : Ext f V p G) (h : HalfEnd f V p) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) (hi : 0 < ζ.im) :
    (G ζ).im < 0 := by
  have h1 := hG.half h (star_ball hζ) (by simpa using hi)
  rw [hG.sym ζ hζ] at h1; simpa using h1

/-- `G` omits each point of the closed upper half-plane which is not a value of `f` or a boundary value. -/
theorem Ext.omits (hG : Ext f V p G) (h : HalfEnd f V p) {w : ℂ} (hw : 0 ≤ w.im) (h1 : w ∉ f '' points rightStrip)
    (h2 : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ζ.im = 0 → G ζ ≠ w) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) : G ζ ≠ w := by
  intro he
  rcases lt_trichotomy ζ.im 0 with hi | hi | hi
  · obtain ⟨z, hz, rfl⟩ := exists_log hζ hi
    exact h1 ⟨z, hz, (hG.val z hz).symm.trans he⟩
  · exact h2 ζ hζ hi he
  · have := hG.half' h hζ hi
    rw [he] at this; linarith

theorem norm_star_sub (a b : ℂ) : ‖star a - b‖ = ‖a - star b‖ := by
  rw [← norm_star, star_sub, star_star]

/-- `log |f - w| + log |f - w̄|`. -/
theorem reflects_two (hG : Ext f V p G) (h : HalfEnd f V p) {w : ℂ} (hw : 0 ≤ w.im) (h1 : w ∉ f '' points rightStrip)
    (h2 : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, ζ.im = 0 → G ζ ≠ w) :
    Reflects fun z => Real.log ‖f z - w‖ + Real.log ‖f z - star w‖ := by
  have h3 : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, G ζ - w ≠ 0 := fun ζ hζ => sub_ne_zero.2 (hG.omits h hw h1 h2 hζ)
  have h4 : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, G ζ - star w ≠ 0 := fun ζ hζ h0 => by
    refine h3 _ (star_ball hζ) ?_
    rw [hG.sym ζ hζ, sub_eq_zero.1 h0, star_star, sub_self]
  refine ⟨_, (harm_log (hG.diff.sub_const w) h3).add (harm_log (hG.diff.sub_const (star w)) h4), fun ζ hζ => ?_, fun z hz => ?_⟩
  · simp only [Pi.add_apply]
    rw [hG.sym ζ hζ, norm_star_sub, norm_star_sub, star_star, add_comm]
  · simp only [Pi.add_apply]; rw [hG.val z hz]

/-- The kernel seen from a point outside the component of the half-strip. -/
theorem reflects_ker (hG : Ext f V p G) (h : HalfEnd f V p) {w : ℂ} (hw : 0 < w.im) (h1 : w ∉ f '' points rightStrip) :
    Reflects fun z => kerH (f z) w := by
  refine ((reflects_two hG h hw.le h1 fun ζ hζ hi he => ?_).mul (-1)).congr fun z _ => by unfold kerH; ring
  have := hG.im_real ζ hζ hi
  rw [he] at this; exact hw.ne' this

theorem reflects_p (hG : Ext f V p G) (h : HalfEnd f V p) :
    Reflects fun z => Real.log ‖f z - p‖ + Real.log ‖f z - star p‖ :=
  reflects_two hG h h.low (fun ⟨z, hz, e⟩ => h.out ⟨z, (S03F5.points_right ▸ hz).1, e⟩) hG.ne_p

/-! ## Quotients -/

theorem ds_diff (hG : Ext f V p G) {c : ℂ} (hc : c ∈ Metric.ball (0 : ℂ) 1) :
    DifferentiableOn ℂ (dslope G c) (Metric.ball 0 1) :=
  (Complex.differentiableOn_dslope (Metric.isOpen_ball.mem_nhds hc)).2 hG.diff

theorem ds_ne (hG : Ext f V p G) {c : ℂ} (hc : c ∈ Metric.ball (0 : ℂ) 1)
    (hi : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, G ζ = G c → ζ = c) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) : dslope G c ζ ≠ 0 := by
  by_cases h : ζ = c
  · subst h; rw [dslope_same]; exact hG.deriv_ne ζ hζ
  · rw [dslope_of_ne _ h, slope_def_field]
    exact div_ne_zero (sub_ne_zero.2 fun e => h (hi ζ hζ e)) (sub_ne_zero.2 h)

theorem ds_star (hG : Ext f V p G) {c : ℂ} (hc : c ∈ Metric.ball (0 : ℂ) 1) {ζ : ℂ} (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    ‖dslope G (star c) (star ζ)‖ = ‖dslope G c ζ‖ := by
  have hd : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv G (star w) = star (deriv G w) := fun w hw => by
    have h5 : HasDerivAt (star ∘ G ∘ star) (star (deriv G w)) (star w) :=
      (hG.diff.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt.conj_conj
    have h6 : (star ∘ G ∘ star) =ᶠ[𝓝 (star w)] G := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (star_ball hw)] with x hx
      show star (G (star x)) = G x
      rw [hG.sym x hx, star_star]
    exact (h5.congr_of_eventuallyEq h6.symm).deriv
  by_cases h : ζ = c
  · subst h; rw [dslope_same, dslope_same, hd ζ hζ, norm_star]
  · rw [dslope_of_ne _ h, dslope_of_ne _ (fun e => h (star_injective e)), slope_def_field, slope_def_field,
      hG.sym ζ hζ, hG.sym c hc, ← star_sub, ← star_sub, norm_div, norm_div, norm_star, norm_star]

/-- `log |f - V| + x`. -/
theorem reflects_V (hG : Ext f V p G) (h : HalfEnd f V p) : Reflects fun z => Real.log ‖f z - V‖ + z.re := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  have hi : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, G ζ = G 0 → ζ = 0 := fun ζ hζ he => by
    rw [hG.zero] at he
    by_contra hne
    rcases lt_trichotomy ζ.im 0 with h1 | h1 | h1
    · have := hG.half h hζ h1
      rw [he, h.real] at this; exact lt_irrefl _ this
    · exact hG.ne_V ζ hζ h1 hne he
    · have := hG.half' h hζ h1
      rw [he, h.real] at this; exact lt_irrefl _ this
  refine ⟨_, harm_log (ds_diff hG h0) fun ζ hζ => ds_ne hG h0 hi hζ, fun ζ hζ => ?_, fun z hz => ?_⟩
  · have := ds_star hG h0 hζ
    rw [star_zero] at this
    simp only [this]
  · have h1 := Complex.exp_ne_zero (-z)
    have h2 : f z - V ≠ 0 := fun e => by
      have := S03F1.mem_half.1 (h.conf.maps (right_sub hz))
      rw [sub_eq_zero.1 e, h.real] at this; exact lt_irrefl _ this
    simp only
    rw [dslope_of_ne _ h1, slope_def_field, hG.val z hz, hG.zero, sub_zero, norm_div,
      Real.log_div (norm_ne_zero_iff.2 h2) (norm_ne_zero_iff.2 h1), Complex.norm_exp, Real.log_exp]
    simp

/-- `log |f'| + x`. -/
theorem reflects_deriv (hG : Ext f V p G) (h : HalfEnd f V p) : Reflects fun z => Real.log ‖deriv f z‖ + z.re := by
  have hd : DifferentiableOn ℂ (deriv G) (Metric.ball 0 1) := hG.diff.deriv Metric.isOpen_ball
  refine ⟨_, harm_log hd hG.deriv_ne, fun ζ hζ => ?_, fun z hz => ?_⟩
  · have := ds_star hG hζ hζ
    rw [dslope_same, dslope_same] at this
    simp only [this]
  · have h1 : HasDerivAt G (deriv G (Complex.exp (-z))) (Complex.exp (-z)) :=
      (hG.diff.differentiableAt (Metric.isOpen_ball.mem_nhds (exp_right hz))).hasDerivAt
    have h2 : HasDerivAt (fun z => Complex.exp (-z)) (Complex.exp (-z) * -1) z := (hasDerivAt_id z).neg.cexp
    have h3 := h1.comp z h2
    have h4 : (G ∘ fun z => Complex.exp (-z)) =ᶠ[𝓝 z] f := by
      filter_upwards [rightStrip.isOpen.mem_nhds hz] with w hw using hG.val w hw
    have h5 := (h3.congr_of_eventuallyEq h4.symm).deriv
    simp only
    rw [h5, norm_mul, norm_mul, norm_neg, norm_one, mul_one,
      Real.log_mul (norm_ne_zero_iff.2 (hG.deriv_ne _ (exp_right hz))) (norm_ne_zero_iff.2 (Complex.exp_ne_zero _)),
      Complex.norm_exp, Real.log_exp]
    simp

/-! ## The kernel minus the mixed kernel -/

/-- For `w` in the half-strip the kernel minus the mixed kernel is even harmonic; the value at `z = w` (where the
logarithms of Lean are junk) is corrected. -/
theorem reflects_mix (hG : Ext f V p G) (h : HalfEnd f V p) {w : ℂ} (hw : w ∈ points rightStrip) :
    ∃ c : ℝ, Reflects (Function.update (fun z => kerH (f z) (f w) - mixKer z w) w c) := by
  set v := Complex.exp (-w) with hv
  have hvb := exp_right hw
  have hvi := exp_im hw
  have hGv : G v = f w := hG.val w hw
  have hinj : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, G ζ = G v → ζ = v := fun ζ hζ he => by
    have hpos := hG.half h hvb hvi
    rcases lt_trichotomy ζ.im 0 with h1 | h1 | h1
    · obtain ⟨z, hz, rfl⟩ := exists_log hζ h1
      rw [hG.val z hz, hGv] at he
      rw [h.conf.inj (right_sub hz) (right_sub hw) he]
    · have := hG.im_real ζ hζ h1
      rw [he] at this; exact absurd this hpos.ne'
    · have := hG.half' h hζ h1
      rw [he] at this; exact absurd this (not_lt.2 hpos.le)
  have hinj' : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, G ζ = G (star v) → ζ = star v := fun ζ hζ he => by
    rw [hG.sym v hvb] at he
    have h1 := hinj _ (star_ball hζ) (by rw [hG.sym ζ hζ, he, star_star])
    rw [← h1, star_star]
  have hone : ∀ a b : ℂ, a ∈ Metric.ball (0 : ℂ) 1 → b ∈ Metric.ball (0 : ℂ) 1 → 1 - a * b ≠ 0 := fun a b ha hb h0 => by
    have h1 : ‖a * b‖ = 1 := by rw [← sub_eq_zero.1 h0, norm_one]
    rw [norm_mul] at h1
    nlinarith [norm_nonneg a, norm_nonneg b, mem_ball_zero_iff.1 ha, mem_ball_zero_iff.1 hb]
  let g : ℂ → ℝ := fun ζ => (-1 : ℝ) • ((Real.log ‖dslope G v ζ‖ + Real.log ‖dslope G (star v) ζ‖) +
    (Real.log ‖1 - ζ * star v‖ + Real.log ‖1 - ζ * v‖))
  have hg : InnerProductSpace.HarmonicOnNhd g (Metric.ball 0 1) :=
    (((harm_log (ds_diff hG hvb) fun ζ hζ => ds_ne hG hvb hinj hζ).add
      (harm_log (ds_diff hG (star_ball hvb)) fun ζ hζ => ds_ne hG (star_ball hvb) hinj' hζ)).add
      ((harm_log (E := fun ζ => 1 - ζ * star v) (by fun_prop) fun ζ hζ => hone _ _ hζ (star_ball hvb)).add
        (harm_log (E := fun ζ => 1 - ζ * v) (by fun_prop) fun ζ hζ => hone _ _ hζ hvb))).const_smul (c := (-1 : ℝ))
  refine ⟨g v, g, hg, fun ζ hζ => ?_, fun z hz => ?_⟩
  · have e1 : ‖dslope G v (star ζ)‖ = ‖dslope G (star v) ζ‖ := by
      have := ds_star hG (star_ball hvb) hζ
      rwa [star_star] at this
    have e2 : ‖dslope G (star v) (star ζ)‖ = ‖dslope G v ζ‖ := ds_star hG hvb hζ
    have e3 : ‖1 - star ζ * star v‖ = ‖1 - ζ * v‖ := by
      rw [← norm_star (1 - ζ * v)]; congr 1; simp [mul_comm]
    have e4 : ‖1 - star ζ * v‖ = ‖1 - ζ * star v‖ := by
      rw [← norm_star (1 - ζ * star v)]; congr 1; simp
    simp only [g, e1, e2, e3, e4]
    congr 1; ring
  · by_cases hzw : z = w
    · subst hzw; simp [hv]
    rw [Function.update_of_ne hzw]
    set u := Complex.exp (-z) with hu
    have hub := exp_right hz
    have huv : u ≠ v := fun e => hzw (h.conf.inj (right_sub hz) (right_sub hw) (by
      rw [← hG.val z hz, ← hG.val w hw]; exact congrArg G e))
    have huv' : u ≠ star v := fun e => by
      have h1 := exp_im hz
      rw [← hu, e] at h1
      have : (star v).im = -v.im := by simp
      linarith
    have hn1 : G u - G v ≠ 0 := sub_ne_zero.2 fun e => huv (hinj u hub e)
    have hn2 : G u - G (star v) ≠ 0 := sub_ne_zero.2 fun e => huv' (hinj' u hub e)
    simp only [g]
    rw [dslope_of_ne _ huv, dslope_of_ne _ huv', slope_def_field, slope_def_field, norm_div, norm_div,
      Real.log_div (norm_ne_zero_iff.2 hn1) (norm_ne_zero_iff.2 (sub_ne_zero.2 huv)),
      Real.log_div (norm_ne_zero_iff.2 hn2) (norm_ne_zero_iff.2 (sub_ne_zero.2 huv')), hG.sym v hvb, hGv,
      show G u = f z from hG.val z hz]
    unfold kerH mixKer
    simp only [← hu, ← hv, smul_eq_mul]
    ring

end MoT.S06O4
