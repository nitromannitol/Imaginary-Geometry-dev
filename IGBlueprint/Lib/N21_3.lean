import IGBlueprint.Lib.GapContraction
import IGBlueprint.PlaneGrowth

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal Real

/-! # Node 21.3: recovery of the separator from the driver

Printed proof of 21.3 (IG.tex 9300-9311): starting the separator with a fixed gap at an earlier cut `-n`
gives a function of the driver with error at most `2π e^{-(t+n)/2}` by the contraction (20.0). The
separator gap `X = w - v` of a plane ray follows the passive equation
`X_t = X_s - (U_t - U_s) + ∫_s^t cot(X/2)` (equation (separate) with `dw = -dU`). This is `GapEq` with
`q = 1`, `ρ = 0`, `μ = 0` and the noise `B_t = -(U_{s+t} - U_s)`, so `gapContraction` applies; letting
`s → -∞` shows that two separators driven by the same `U` coincide. -/

namespace IGBlueprint.Lib.N21_3

/-- The passive separator equation on `[s, ∞)`, read from the cut `s`. -/
def PassiveFrom (U X : ℝ → ℝ) (s : ℝ) : Prop :=
  GapEq 1 0 0 (fun t : ℝ≥0 => -(U (s + t) - U s)) (fun t : ℝ≥0 => X (s + t))

theorem passive_contraction {U X Y : ℝ → ℝ} {s : ℝ} (hX : PassiveFrom U X s)
    (hY : PassiveFrom U Y s) (t : ℝ≥0) :
    |X (s + t) - Y (s + t)| ≤ Real.exp (-(1 / 2) * (t : ℝ)) * |X s - Y s| := by
  have h := GapContraction.gapContraction 1 0 0 (by norm_num) _ _ _ hX hY 0 t bot_le
  simp only [NNReal.coe_zero, add_zero, sub_zero] at h
  convert h using 3
  norm_num

theorem passive_mem {U X : ℝ → ℝ} {s : ℝ} (hX : PassiveFrom U X s) : X s ∈ Icc 0 (2 * π) := by
  have := (hX.2.2 0).1
  simpa using this

/-- **Entrance uniqueness of the separator.** Two separators driven by the same `U`, each solving
the passive equation from every cut, coincide. -/
theorem passive_unique {U X Y : ℝ → ℝ} (hX : ∀ s, PassiveFrom U X s)
    (hY : ∀ s, PassiveFrom U Y s) : X = Y := by
  funext t
  have hb : ∀ n : ℝ≥0, |X t - Y t| ≤ Real.exp (-(1 / 2) * (n : ℝ)) * (2 * π) := by
    intro n
    have h := passive_contraction (hX (t - n)) (hY (t - n)) n
    rw [sub_add_cancel] at h
    have hx := passive_mem (hX (t - n))
    have hy := passive_mem (hY (t - n))
    have hxy : |X (t - n) - Y (t - n)| ≤ 2 * π := by
      rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    exact h.trans (mul_le_mul_of_nonneg_left hxy (Real.exp_pos _).le)
  have hlim : Tendsto (fun n : ℝ≥0 => Real.exp (-(1 / 2) * (n : ℝ)) * (2 * π)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℝ≥0 => -(1 / 2) * (n : ℝ)) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)).comp
        (NNReal.tendsto_coe_atTop.2 tendsto_id)
    simpa using (Real.tendsto_exp_atBot.comp h1).mul_const (2 * π)
  have h0 : |X t - Y t| ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hb)
  have := abs_nonpos_iff.1 h0
  linarith

/-! ### The restart equation gives the passive equation -/

theorem cot_two_pi_sub (x : ℝ) : Real.cot ((2 * π - x) / 2) = -Real.cot (x / 2) := by
  rw [show (2 * π - x) / 2 = π - x / 2 by ring, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
    Real.cos_pi_sub, Real.sin_pi_sub, neg_div]

theorem noCollisionTime_reflect {X : Angle} {t : ℝ≥0} (h : noCollisionTime X t) :
    noCollisionTime (fun u => 2 * π - X u) t := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h1] with u hu
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  · exact h3
  · simpa using h2

/-- Read through the reciprocal chart at a cut `s`, a solution of the radial restart equation for
the reciprocal one-force word makes the separator gap solve the passive equation from `s`. -/
theorem passiveFrom_of_solves (e : PlaneRay) (s : ℝ) {q μ ρ : ℝ} {B : Angle}
    (h : (e.inward s).solves q μ (e.initial ρ s) B) : PassiveFrom e.U e.X s := by
  set a := e.initial ρ s with ha
  set r := e.inward s with hr
  have hidx : ∀ i : a.Idx, i = ⟨0, by simp [ha, PlaneRay.initial, CircleWord.reciprocal]⟩ :=
    fun i => Fin.ext (by have := i.2; simp [ha, PlaneRay.initial, CircleWord.reciprocal] at this; omega)
  set i0 : a.Idx := ⟨0, by simp [ha, PlaneRay.initial, CircleWord.reciprocal]⟩
  have hW : ∀ t : ℝ≥0, r.W t = e.w s - (e.U (s + t) - e.U s) := fun t => rfl
  have hV : ∀ t : ℝ≥0, r.V 0 t = r.W t - e.X (s + t) := fun t => by
    simp [hr, PlaneRay.inward]
  have hgap : ∀ t : ℝ≥0, r.gap a i0 t = 2 * π - e.X (s + t) := by
    intro t
    simp only [Radial.gap, CircleWord.offset, CircleWord.turns]
    have : (a.data.get i0).2.2 = 1 := by simp [ha, PlaneRay.initial, CircleWord.reciprocal, i0]
    rw [this, show i0.val = 0 from rfl, hV]
    push_cast; ring
  have hv : a.v i0 = e.w s - e.X s := by
    simp [ha, PlaneRay.initial, CircleWord.reciprocal, CircleWord.v, i0, PlaneRay.v]
  have hg : r.gap a i0 = fun t : ℝ≥0 => 2 * π - e.X (s + t) := funext hgap
  have hcot : ∀ t : ℝ≥0, cotInt (r.gap a i0) t = -cotInt (fun t : ℝ≥0 => e.X (s + t)) t := by
    intro t
    rw [hg]
    unfold cotInt
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun u _ => ?_
    exact cot_two_pi_sub _
  have hXc : Continuous fun t : ℝ≥0 => e.X (s + t) := by
    have h1 := h.1.2.1 0
    have h2 := h.1.1
    have : (fun t : ℝ≥0 => e.X (s + t)) = fun t => r.W t - r.V 0 t := funext fun t => by
      rw [hV]; ring
    rw [this]
    exact h2.sub h1
  have hmem : ∀ t : ℝ≥0, e.X (s + t) ∈ Icc 0 (2 * π) := by
    intro t
    have := (h.2 t le_top).1.2 ⟨0, by simp [Radial.atCut, ha, PlaneRay.initial, CircleWord.reciprocal]⟩
    have hc : (r.atCut a t).gap ⟨0, by simp [Radial.atCut, ha, PlaneRay.initial,
        CircleWord.reciprocal]⟩ = r.gap a i0 t := by
      simp [CircleWord.gap, Radial.atCut, Radial.gap, CircleWord.v, CircleWord.offset,
        CircleWord.turns, i0]
    rw [hc, hgap] at this
    exact ⟨by linarith [this.2], by linarith [this.1]⟩
  have heq : ∀ t : ℝ≥0, e.X (s + t) = e.X s + -(e.U (s + t) - e.U s) +
      cotInt (fun t : ℝ≥0 => e.X (s + t)) t := by
    intro t
    have h1 := ((h.2 t le_top).2.2.1 i0).2
    rw [hcot, show i0.val = 0 from rfl, hV, hW, hv] at h1
    linarith
  refine ⟨hXc, by simpa using hmem 0, fun t => ⟨hmem t, ?_, ?_⟩⟩
  · have h1 := ((h.2 t le_top).2.2.1 i0).1
    rw [hg] at h1
    have h2 := noCollisionTime_reflect h1
    simpa using h2
  · beta_reduce
    rw [heq t]
    simp only [NNReal.coe_zero, add_zero, Real.sqrt_one]
    ring

/-! ### Algebra of the circle modes (IG.tex 9208-9232) -/

/-- `Y = (d² - |S|²)/(2cu) = 1 - cos θ` for `S = cW + uV`, `W = e^{-iw}`, `V = e^{-iv}`, `d = c + u`,
`θ = w - v`. -/
theorem collision_coordinate (c u w v : ℝ) (hcu : c * u ≠ 0) :
    ((c + u) ^ 2 - Complex.normSq ((c : ℂ) * Complex.exp (-(w * Complex.I)) +
      (u : ℂ) * Complex.exp (-(v * Complex.I)))) / (2 * c * u) = 1 - Real.cos (w - v) := by
  have hW : Complex.exp (-(w * Complex.I)) = ⟨Real.cos w, -Real.sin w⟩ := by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, ← Complex.ofReal_neg,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hV : Complex.exp (-(v * Complex.I)) = ⟨Real.cos v, -Real.sin v⟩ := by
    apply Complex.ext <;> simp [Complex.exp_re, Complex.exp_im, ← Complex.ofReal_neg,
      Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rw [hW, hV, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  rw [Real.cos_sub, div_eq_iff (by simpa [mul_assoc] using mul_ne_zero two_ne_zero hcu)]
  linear_combination (-c ^ 2) * Real.sin_sq_add_cos_sq w + (-u ^ 2) * Real.sin_sq_add_cos_sq v

/-- `(W + V)/(i(W - V)) = cot(θ/2)` for `W = e^{-iw}`, `V = e^{-iv}`, `θ = w - v`: the rank-two
inversion turns `iu(W - V) dv = -u(W + V) dt` into `dv = -cot(θ/2) dt`. -/
theorem mode_ratio (w v : ℝ) (hs : Real.sin ((w - v) / 2) ≠ 0) :
    (Complex.exp (-(w * Complex.I)) + Complex.exp (-(v * Complex.I))) /
      (Complex.I * (Complex.exp (-(w * Complex.I)) - Complex.exp (-(v * Complex.I)))) =
      (Real.cot ((w - v) / 2) : ℂ) := by
  set x : ℝ := (w - v) / 2 with hx
  set m : ℂ := Complex.exp (-(((w + v) / 2 : ℝ) : ℂ) * Complex.I)
  have hW : Complex.exp (-(w * Complex.I)) = m * Complex.exp (-((x : ℂ) * Complex.I)) := by
    rw [← Complex.exp_add]; congr 1; simp only [hx]; push_cast; ring
  have hV : Complex.exp (-(v * Complex.I)) = m * Complex.exp ((x : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; simp only [hx]; push_cast; ring
  have hm : m ≠ 0 := Complex.exp_ne_zero _
  clear_value x m
  have e1 : Complex.exp (-((x : ℂ) * Complex.I)) = Complex.cos x - Complex.sin x * Complex.I := by
    rw [show -((x : ℂ) * Complex.I) = (-(x : ℂ)) * Complex.I by ring, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg]
    ring
  have e2 : Complex.exp ((x : ℂ) * Complex.I) = Complex.cos x + Complex.sin x * Complex.I :=
    Complex.exp_mul_I _
  have hs' : Complex.sin x ≠ 0 := by rw [← Complex.ofReal_sin]; exact_mod_cast hs
  rw [hW, hV, e1, e2, Real.cot_eq_cos_div_sin, Complex.ofReal_div, Complex.ofReal_cos,
    Complex.ofReal_sin]
  have hd : Complex.I * (m * (Complex.cos x - Complex.sin x * Complex.I) -
      m * (Complex.cos x + Complex.sin x * Complex.I)) = 2 * m * Complex.sin x := by
    linear_combination (-2 * m * Complex.sin x) * Complex.I_sq
  rw [hd, div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hm) hs') hs']
  ring

end IGBlueprint.Lib.N21_3
