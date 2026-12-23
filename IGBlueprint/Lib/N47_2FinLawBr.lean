import IGBlueprint.Lib.N29_5FinLog
import IGBlueprint.Lib.N27_4FinTurn
import IGBlueprint.Lib.N27_1FinSecant

/-!
# Node 47.2, step `LawStep`: the argument of `z - W t` off a path from the line

`ar0`: the argument on the closed half-plane. `br W t z`: the argument of `z - W t` for `z` off the path `W` on `[0,t]`, with the values of
`ar0` far away. `near`: a lift of a number with positive real part is its principal argument if this is so at one point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real

namespace IGBlueprint.Lib.N47_2FinLaw

open IGBlueprint

theorem cl_iff {z : ℂ} : z ∈ closure H ↔ 0 ≤ z.im := by
  have h : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
  rw [h]; rfl

theorem argMul {x y : ℝ} {z w : ℂ} (hz : ArgOf x z) (hw : ArgOf y w) : ArgOf (x + y) (z * w) := by
  refine ⟨mul_ne_zero hz.1 hw.1, ?_⟩
  conv_lhs => rw [hz.2, hw.2]
  unfold cis
  rw [norm_mul, Complex.ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

theorem argInv {x : ℝ} {z : ℂ} (hz : ArgOf x z) : ArgOf (-x) z⁻¹ := by
  refine ⟨inv_ne_zero hz.1, ?_⟩
  conv_lhs => rw [hz.2]
  unfold cis
  rw [norm_inv, mul_inv, Complex.ofReal_inv, ← Complex.exp_neg, Complex.ofReal_neg, neg_mul]

theorem argDiv {x y : ℝ} {z w : ℂ} (hz : ArgOf x z) (hw : ArgOf y w) : ArgOf (x - y) (z / w) := by
  rw [sub_eq_add_neg, div_eq_mul_inv]; exact argMul hz (argInv hw)

/-- **A lift of numbers in the right half-plane is the principal argument.** -/
theorem near {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {D : X → ℝ} {q : X → ℂ} (hD : ContinuousOn D S)
    (hq : ContinuousOn q S) (ha : ∀ x ∈ S, ArgOf (D x) (q x)) (hr : ∀ x ∈ S, 0 < (q x).re) {x₀ : X} (h₀ : x₀ ∈ S)
    (hs : |D x₀| < 3 * π / 2) : ∀ x ∈ S, D x = (q x).arg := by
  have hc : ContinuousOn (fun x => (q x).arg) S := fun x hx =>
    (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hr x hx)))).comp_continuousWithinAt (hq x hx)
  have hd : ∀ x ∈ S, ∃ n : ℤ, D x - (q x).arg = n * fullTurn := fun x hx =>
    N27_1Fin.argOf_diff (ha x hx) (N27_1Fin.argOf_arg (ha x hx).1)
  intro x hx
  obtain ⟨n, hn⟩ := hd x₀ h₀
  have h1 : |(q x₀).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hr x₀ h₀))
  have h2 : n = 0 := by
    have hpi := Real.pi_pos
    have h3 : |(n : ℝ) * fullTurn| < 2 * π := by
      rw [← hn]
      have := abs_sub (D x₀) (q x₀).arg
      linarith
    rw [show fullTurn = 2 * π from rfl, abs_mul, abs_of_pos (show (0 : ℝ) < 2 * π by linarith)] at h3
    have h4 : |(n : ℝ)| < 1 := by
      by_contra h
      nlinarith [not_lt.1 h]
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  have h3 := N29_1.connected_turn_constant hS (hD.sub hc) hd hx h₀
  rw [h2, Int.cast_zero, zero_mul] at hn
  have h4 : D x - (q x).arg = 0 := h3.trans hn
  linarith

/-! ### The argument on the closed half-plane -/

/-- The argument on the closed half-plane, with values in `[0, π]`. -/
def ar0 (w : ℂ) : ℝ := (Complex.log (-Complex.I * w)).im + π / 2

theorem ar0_re (w : ℂ) : (-Complex.I * w).re = w.im := by simp
theorem ar0_im (w : ℂ) : (-Complex.I * w).im = -w.re := by simp

theorem ar0_argOf {w : ℂ} (hw : w ≠ 0) : ArgOf (ar0 w) w := by
  have h : Complex.exp (Complex.log (-Complex.I * w) + π / 2 * Complex.I) = w := by
    rw [Complex.exp_add, Complex.exp_log (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) hw), Complex.exp_pi_div_two_mul_I]
    linear_combination (-w) * Complex.I_mul_I
  have h1 := N27_1Fin.argOf_im h
  have h2 : (Complex.log (-Complex.I * w) + π / 2 * Complex.I).im = ar0 w := by
    unfold ar0
    rw [Complex.add_im]
    congr 1
    have : (π / 2 * Complex.I : ℂ) = ((π / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.im_ofReal_mul]; simp
  rwa [h2] at h1

theorem ar0_mem {w : ℂ} (hw : 0 ≤ w.im) : ar0 w ∈ Icc 0 π := by
  have h : |(-Complex.I * w).arg| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 (by rw [ar0_re]; exact hw)
  rw [abs_le] at h
  unfold ar0
  rw [Complex.log_im]
  constructor <;> linarith [h.1, h.2]

theorem ar0_slit {w : ℂ} (hw : 0 ≤ w.im) (h0 : w ≠ 0) : -Complex.I * w ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, ar0_re, ar0_im]
  rcases hw.lt_or_eq with h | h
  · exact Or.inl h
  · refine Or.inr fun h1 => h0 (Complex.ext ?_ h.symm)
    simpa using h1

theorem ar0_cont {w : ℂ} (hw : 0 ≤ w.im) (h0 : w ≠ 0) : ContinuousAt ar0 w := by
  have h : ContinuousAt (fun w : ℂ => Complex.log (-Complex.I * w)) w :=
    (continuousAt_const.mul continuousAt_id).clog (ar0_slit hw h0)
  exact (Complex.continuous_im.continuousAt.comp h).add continuousAt_const

theorem ar0_pos {x : ℝ} (hx : 0 < x) : ar0 x = 0 := by
  unfold ar0
  have h : -Complex.I * (x : ℂ) = (x : ℂ) * -Complex.I := by ring
  rw [Complex.log_im, h, Complex.arg_real_mul _ hx, Complex.arg_neg_I]; ring

theorem ar0_neg {x : ℝ} (hx : x < 0) : ar0 x = π := by
  unfold ar0
  have h : -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [Complex.log_im, h, Complex.arg_real_mul _ (neg_pos.2 hx), Complex.arg_I]; ring

/-! ### The argument off a path -/

/-- The argument of `z - W t` for a point `z` off the path `W` on `[0,t]`. -/
def br (W : ℝ → ℂ) (t : ℝ) (z : ℂ) : ℝ := ar0 (z - W 0) + (N29_5Fin.turn W 0 t z).im

variable {W : ℝ → ℂ} {t : ℝ}

theorem br_argOf (h0 : 0 ≤ t) (hW : ContinuousOn W (Icc 0 t)) {z : ℂ} (hz : ∀ s ∈ Icc 0 t, W s ≠ z) : ArgOf (br W t z) (z - W t) := by
  obtain ⟨L, hL⟩ := N29_5Fin.exists_liftOn h0 hW hz
  have h1 : z - W 0 ≠ 0 := sub_ne_zero.2 (hz 0 ⟨le_rfl, h0⟩).symm
  have h2 : ArgOf (N29_5Fin.turn W 0 t z).im ((W t - z) / (W 0 - z)) := by
    rw [hL.turn_eq h0]
    refine N27_1Fin.argOf_im ?_
    rw [Complex.exp_sub, hL.2 t ⟨h0, le_rfl⟩, hL.2 0 ⟨le_rfl, h0⟩]
  have h3 := argMul (ar0_argOf h1) h2
  have h4 : (z - W 0) * ((W t - z) / (W 0 - z)) = z - W t := by
    have : W 0 - z ≠ 0 := sub_ne_zero.2 (hz 0 ⟨le_rfl, h0⟩)
    field_simp; ring
  rwa [h4] at h3

theorem br_cont (h0 : 0 ≤ t) (hW : ContinuousOn W (Icc 0 t)) (hW0 : (W 0).im = 0) {z : ℂ} (hzi : 0 ≤ z.im)
    (hz : ∀ s ∈ Icc 0 t, W s ≠ z) : ContinuousAt (br W t) z := by
  have h1 : z - W 0 ≠ 0 := sub_ne_zero.2 (hz 0 ⟨le_rfl, h0⟩).symm
  have h2 : ContinuousAt (fun z => ar0 (z - W 0)) z :=
    ContinuousAt.comp (f := fun z : ℂ => z - W 0) (ar0_cont (by rw [Complex.sub_im, hW0, sub_zero]; exact hzi) h1)
      (continuousAt_id.sub continuousAt_const)
  have h3 : ContinuousAt (N29_5Fin.turn W 0 t) z := by
    have e := N29_5Fin.turn_near h0 hW hz
    refine ContinuousAt.congr ?_ (EventuallyEq.symm e)
    have hc : ∀ s, W s ≠ z → ContinuousAt (fun w => Complex.log (1 - (w - z) / (W s - z))) z := fun s hs => by
      refine ContinuousAt.clog ?_ (by rw [sub_self, zero_div, sub_zero]; exact Complex.one_mem_slitPlane)
      exact continuousAt_const.sub ((continuousAt_id.sub continuousAt_const).div_const _)
    exact continuousAt_const.add ((hc t (hz t ⟨h0, le_rfl⟩)).sub (hc 0 (hz 0 ⟨le_rfl, h0⟩)))
  exact h2.add (Complex.continuous_im.continuousAt.comp h3)

/-- **Far away the argument is the one of the half-plane.** -/
theorem br_far (h0 : 0 ≤ t) (hW : ContinuousOn W (Icc 0 t)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in cobounded ℂ, |br W t z - ar0 (z - W 0)| < ε := by
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hW
  have hlim : ∀ a : ℂ, Tendsto (fun z : ℂ => Complex.log (1 - a / z)) (cobounded ℂ) (𝓝 0) := fun a => by
    have h1 : Tendsto (fun z : ℂ => 1 - a / z) (cobounded ℂ) (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (by
        have h := (tendsto_inv₀_cobounded (α := ℂ)).const_mul a
        rw [mul_zero] at h
        exact h.congr fun z => (div_eq_mul_inv a z).symm)
    rw [sub_zero] at h1
    have h2 := (continuousAt_clog Complex.one_mem_slitPlane).tendsto.comp h1
    rw [Complex.log_one] at h2
    exact h2
  have h1 := ((hlim (W t)).sub (hlim (W 0)))
  rw [sub_zero] at h1
  have h2 := (Complex.continuous_im.tendsto _).comp h1
  have h3 := h2.eventually (Metric.ball_mem_nhds _ hε)
  filter_upwards [h3, tendsto_norm_cobounded_atTop.eventually_gt_atTop R] with z h4 h5
  have e : (N29_5Fin.turn W 0 t z).im = (Complex.log (1 - W t / z) - Complex.log (1 - W 0 / z)).im := by
    rw [N29_5Fin.turn_far h0 hW hR h5]
  unfold br
  rw [add_sub_cancel_left, e]
  simpa [Real.dist_eq] using h4

end IGBlueprint.Lib.N47_2FinLaw
