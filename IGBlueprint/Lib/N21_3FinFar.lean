import IGBlueprint.Lib.N21_2FinGreen
import IGBlueprint.Lib.KoebeAreaBound
import IGBlueprint.Lib.N21_3Fixed
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # Node 21.3: the exterior chart near infinity

Uniform estimates, over all generated rays, for the exterior chart far from the hull. With
`w = J_s(z)`, the normalized reciprocal chart `G(w) = e^s / z` satisfies `G(w) = w + O(|w|²)`.
Hence the exterior mean is constant up to `O(e^s)` on `|z| ≥ ρ`
(`far_mean`), and the differences of `J_s` are those of `e^s / z` (`far_diff`).

This is a copy of `N21_2FinFar` with lower imports: that file imports the statement file of node 21.3
(through `CompactExits`), which a provider of node 21.3 must not do. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_3Fin

open N21_3 N21_2Fin

theorem norm_exterior {e : PlaneRay} (he : e.generated) {s : ℝ} {z : ℂ} (hz : 4 * Real.exp s < ‖z‖) :
    z ∈ e.exterior s := by
  by_contra h
  exact absurd ((KoebeAreaBound.generated_exterior_estimates he s).1 z h) (not_le.2 hz)

/-- A normalized continuous logarithm of a function close to `1` is small. -/
theorem log_small {F D : ℂ → ℂ} {δ c : ℝ} (hδ : 0 < δ) (hc : 0 ≤ c) (hcδ : c * δ ≤ 1 / 2)
    (hF : ContinuousOn F (ball 0 δ)) (hD : ContinuousOn D (ball 0 δ)) (hF0 : F 0 = 0)
    (h : ∀ w ∈ ball (0 : ℂ) δ, Complex.exp (F w) * D w = 1)
    (hD1 : ∀ w ∈ ball (0 : ℂ) δ, ‖D w - 1‖ ≤ c * ‖w‖) {w : ℂ} (hw : w ∈ ball (0 : ℂ) δ) :
    ‖F w‖ ≤ 3 / 2 * (c * ‖w‖) := by
  have hb : ∀ w ∈ ball (0 : ℂ) δ, ‖D w - 1‖ ≤ 1 / 2 := fun w hw =>
    (hD1 w hw).trans ((mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hw).le hc).trans hcδ)
  have hsl : ∀ w ∈ ball (0 : ℂ) δ, D w ∈ Complex.slitPlane := fun w hw => by
    have h1 := Complex.mem_slitPlane_of_norm_lt_one (z := D w - 1) ((hb w hw).trans_lt (by norm_num))
    rwa [add_sub_cancel] at h1
  have hlog : ContinuousOn (fun w => F w + Complex.log (D w)) (ball 0 δ) :=
    hF.add (hD.clog hsl)
  have hper : ∀ w ∈ ball (0 : ℂ) δ, ∃ n : ℤ, F w + Complex.log (D w) = n * (2 * π * Complex.I) :=
    fun w hw => Complex.exp_eq_one_iff.1 (by
      rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hsl w hw)), h w hw])
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) δ := mem_ball_self hδ
  have hD0 : D 0 = 1 := by
    have := h 0 h0
    rwa [hF0, Complex.exp_zero, one_mul] at this
  have hconst : EqOn (fun w => (F w + Complex.log (D w)).im / (2 * π)) (fun _ => (0 : ℝ))
      (ball 0 δ) := by
    have hdisc : IsDiscrete (range ((↑) : ℤ → ℝ)) :=
      Int.isClosedEmbedding_coe_real.isEmbedding.isDiscrete_range
    have hmaps : MapsTo (fun w => (F w + Complex.log (D w)).im / (2 * π)) (ball 0 δ)
        (range ((↑) : ℤ → ℝ)) := fun w hw => by
      obtain ⟨n, hn⟩ := hper w hw
      refine ⟨n, ?_⟩
      show (n : ℝ) = (F w + Complex.log (D w)).im / (2 * π)
      rw [hn]
      have : ((n : ℂ) * (2 * π * Complex.I)).im = n * (2 * π) := by
        simp [Complex.mul_im]
      rw [this]; field_simp
    intro w hw
    have hpre : IsPreconnected (ball (0 : ℂ) δ) := (convex_ball 0 δ).isPreconnected
    have := hpre.eqOn_const_of_mapsTo hdisc
      ((Complex.continuous_im.comp_continuousOn hlog).div_const _) hmaps ⟨_, hmaps h0⟩
    obtain ⟨y, hy, hyc⟩ := this
    show (F w + Complex.log (D w)).im / (2 * π) = 0
    have e1 : (F w + Complex.log (D w)).im / (2 * π) = y := hyc hw
    have e2 : (F 0 + Complex.log (D 0)).im / (2 * π) = y := hyc h0
    rw [e1, ← e2, hF0, hD0, Complex.log_one]
    simp
  obtain ⟨n, hn⟩ := hper w hw
  have hn0 : n = 0 := by
    have h1 := hconst hw
    simp only [] at h1
    rw [hn] at h1
    have h2 : ((n : ℂ) * (2 * π * Complex.I)).im = n * (2 * π) := by simp [Complex.mul_im]
    rw [h2, mul_div_assoc, div_self (by positivity), mul_one] at h1
    exact_mod_cast h1
  have e : F w = -Complex.log (1 + (D w - 1)) := by
    rw [hn0, Int.cast_zero, zero_mul] at hn
    rw [add_sub_cancel]
    exact eq_neg_of_add_eq_zero_left hn
  rw [e, norm_neg]
  exact (Complex.norm_log_one_add_half_le_self (hb w hw)).trans
    (mul_le_mul_of_nonneg_left (hD1 w hw) (by norm_num))

/-- The normalized reciprocal chart `e^s / F_s(w)`. -/
def normG (e : PlaneRay) (s : ℝ) (w : ℂ) : ℂ := (Real.exp s : ℂ) * recipChart (e.inv s) w

variable {e : PlaneRay}

theorem normG_zero (he : e.generated) (s : ℝ) : normG e s 0 = 0 := by
  rw [normG, recipChart_zero (rd he s), mul_zero]

theorem differentiableOn_normG (he : e.generated) (s : ℝ) :
    DifferentiableOn ℂ (normG e s) (ball 0 1) :=
  (differentiableOn_recipChart (rd he s) (zero_mem_trace e s)).const_mul _

/-- `G(w) = w + O(|w|²)` with a constant which does not depend on the ray. -/
theorem normG_near (he : e.generated) (s : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 10) :
    ‖normG e s w - w‖ ≤ 10 * ‖w‖ ^ 2 := by
  by_cases hw0 : w = 0
  · rw [hw0, normG_zero he, sub_zero, norm_zero]; norm_num
  have hwp : w ∈ (puncDisc : Set ℂ) := mem_puncDisc (by rw [mem_ball_zero_iff]; linarith) hw0
  have h1 := (KoebeAreaBound.generated_exterior_estimates he s).2 w
    (subset_closure (by show w ∈ ball (0 : ℂ) 1; rw [mem_ball_zero_iff]; linarith)) hw0
  have hR : recipChart (e.inv s) w ≠ 0 := recipChart_ne_zero (rd he s) (zero_mem_trace e s) hwp
  have hF : value (e.inv s (pt w)) = (recipChart (e.inv s) w)⁻¹ := by
    rw [recipChart_eq (rd he s) hwp, inv_inv]; rfl
  rw [hF] at h1
  set R := recipChart (e.inv s) w
  have hE : (0 : ℝ) < Real.exp s := Real.exp_pos s
  have hEc : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hE.ne'
  have hEn : ‖(Real.exp s : ℂ)‖ = Real.exp s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE]
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hG : normG e s w = Real.exp s * R := rfl
  have hG0 : normG e s w ≠ 0 := mul_ne_zero hEc hR
  -- `|w/G - 1| ≤ 5 |w|`
  have h2 : ‖w - normG e s w‖ ≤ 5 * ‖w‖ * ‖normG e s w‖ := by
    have e1 : w - normG e s w = (R⁻¹ - (Real.exp s : ℂ) / w) * (w * R) := by
      rw [hG]; field_simp
    rw [e1, norm_mul]
    refine (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)).trans (le_of_eq ?_)
    rw [hG, norm_mul, norm_mul, hEn]; ring
  have h3 : ‖normG e s w‖ ≤ 2 * ‖w‖ := by
    have := norm_sub_norm_le (normG e s w) w
    rw [norm_sub_rev] at this
    have h4 : 5 * ‖w‖ * ‖normG e s w‖ ≤ 1 / 2 * ‖normG e s w‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  rw [norm_sub_rev]
  refine h2.trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 5 * ‖w‖)]

theorem normG_deriv (he : e.generated) (s : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1 / 20) :
    ‖deriv (normG e s) w - 1‖ ≤ 40 * ‖w‖ := by
  have hd := differentiableOn_normG he s
  have hda : ∀ {v : ℂ}, ‖v‖ < 1 → DifferentiableAt ℂ (normG e s) v := fun {v} hv =>
    hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hv))
  by_cases hw0 : w = 0
  · have hE := deriv_chartRecip (rd he s)
    have h1 : deriv (normG e s) 0 = 1 := by
      have : deriv (normG e s) 0 = (Real.exp s : ℂ) * deriv (recipChart (e.inv s)) 0 :=
        deriv_const_mul_field _
      rw [this, show deriv (recipChart (e.inv s)) 0 = (Real.exp (-s) : ℂ) from hE, exp_mul_exp_neg]
    rw [hw0, h1, sub_self, norm_zero, mul_zero]
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hdd : ∀ v ∈ closedBall w ‖w‖, ‖v‖ ≤ 2 * ‖w‖ := fun v hv => by
    have := norm_le_norm_add_norm_sub' v w
    rw [mem_closedBall, dist_eq_norm] at hv
    linarith [norm_sub_rev v w]
  have h1 : ‖deriv (fun v => normG e s v - v) w‖ ≤ 10 * (2 * ‖w‖) ^ 2 / ‖w‖ := by
    refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hwn ?_ fun v hv => ?_
    · refine DifferentiableOn.diffContOnCl fun v hv => ?_
      rw [closure_ball _ hwn.ne'] at hv
      exact ((hda (by linarith [hdd v hv])).sub differentiableAt_id).differentiableWithinAt
    · have hv2 := hdd v (sphere_subset_closedBall hv)
      refine (normG_near he s (by linarith)).trans ?_
      gcongr
  have h2 : deriv (fun v => normG e s v - v) w = deriv (normG e s) w - 1 :=
    ((hda (show ‖w‖ < 1 by linarith)).hasDerivAt.sub (hasDerivAt_id w)).deriv
  rw [h2] at h1
  refine h1.trans (le_of_eq ?_)
  field_simp; ring

/-- Differences of the normalized chart. -/
theorem normG_sub (he : e.generated) (s : ℝ) {δ : ℝ} (hδ : δ ≤ 1 / 20) {w w' : ℂ}
    (hw : ‖w‖ ≤ δ) (hw' : ‖w'‖ ≤ δ) :
    ‖(normG e s w - normG e s w') - (w - w')‖ ≤ 40 * δ * ‖w - w'‖ := by
  have hd := differentiableOn_normG he s
  have h := (convex_closedBall (0 : ℂ) δ).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ)
    (f := fun v => normG e s v - v) (C := 40 * δ) (x := w') (y := w)
    (fun v hv => ((hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2
      (by have := mem_closedBall_zero_iff.1 hv; linarith)))).sub differentiableAt_id))
    (fun v hv => ?_) (mem_closedBall_zero_iff.2 hw') (mem_closedBall_zero_iff.2 hw)
  · rw [show normG e s w - normG e s w' - (w - w') = normG e s w - w - (normG e s w' - w') by ring]
    exact h
  · have hv1 := mem_closedBall_zero_iff.1 hv
    have h2 : deriv (fun v => normG e s v - v) v = deriv (normG e s) v - 1 :=
      ((hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2
        (show ‖v‖ < 1 by linarith)))).hasDerivAt.sub (hasDerivAt_id v)).deriv
    rw [h2]
    refine (normG_deriv he s (by linarith)).trans ?_
    linarith

/-! ## The chart far from the hull -/

theorem far_coord (he : e.generated) {s : ℝ} {z : ℂ} (hz : 10 * Real.exp s ≤ ‖z‖) :
    z ∈ e.exterior s ∧ 0 < ‖e.jCoord s z‖ ∧ ‖e.jCoord s z‖ ≤ 2 * Real.exp s / ‖z‖ ∧
      normG e s (e.jCoord s z) = Real.exp s / z := by
  have hE : (0 : ℝ) < Real.exp s := Real.exp_pos s
  have hz0 : 0 < ‖z‖ := by linarith
  have hx : z ∈ e.exterior s := norm_exterior he (by linarith)
  have hw := jCoord_mem (rd he s) hx
  have hc := chart_jCoord (rd he s) hx
  set w := e.jCoord s z
  have hw0 : w ≠ 0 := hw.2
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have h1 := (KoebeAreaBound.generated_exterior_estimates he s).2 w (subset_closure hw.1) hw0
  rw [show value (e.inv s (pt w)) = z from hc] at h1
  have h2 : ‖z‖ ≤ 5 * Real.exp s + Real.exp s / ‖w‖ := by
    have h3 := norm_le_norm_sub_add z ((Real.exp s : ℂ) / w)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE] at h3
    linarith
  have h4 : ‖z‖ / 2 ≤ Real.exp s / ‖w‖ := by linarith
  refine ⟨hx, hwn, ?_, ?_⟩
  · rw [le_div_iff₀ hwn] at h4
    rw [le_div_iff₀ hz0]; linarith
  · rw [normG, recipChart_eq (rd he s) hw, hc, div_eq_mul_inv]

/-- Differences of the chart, compared with the differences of `e^s / z`. -/
theorem far_diff (he : e.generated) {s ρ : ℝ} (hρ : 0 < ρ) (hs : 160 * Real.exp s ≤ ρ) {z z' : ℂ}
    (hz : ρ ≤ ‖z‖) (hz' : ρ ≤ ‖z'‖) (hne : z ≠ z') :
    |Real.log ‖e.jCoord s z - e.jCoord s z'‖ -
      (s + Real.log ‖z - z'‖ - Real.log ‖z‖ - Real.log ‖z'‖)| ≤ 120 * Real.exp s / ρ := by
  have hE : (0 : ℝ) < Real.exp s := Real.exp_pos s
  obtain ⟨hx, hw0, hw, hG⟩ := far_coord he (show 10 * Real.exp s ≤ ‖z‖ by linarith)
  obtain ⟨hx', hw0', hw', hG'⟩ := far_coord he (show 10 * Real.exp s ≤ ‖z'‖ by linarith)
  set w := e.jCoord s z
  set w' := e.jCoord s z'
  have hzn : 0 < ‖z‖ := hρ.trans_le hz
  have hzn' : 0 < ‖z'‖ := hρ.trans_le hz'
  set δ := 2 * Real.exp s / ρ with hδdef
  have hδ : δ ≤ 1 / 80 := by rw [hδdef, div_le_iff₀ hρ]; linarith
  have hwδ : ‖w‖ ≤ δ := hw.trans (div_le_div_of_nonneg_left (by positivity) hρ hz)
  have hwδ' : ‖w'‖ ≤ δ := hw'.trans (div_le_div_of_nonneg_left (by positivity) hρ hz')
  have hww : w ≠ w' := fun h => hne (by
    have h1 := chart_jCoord (rd he s) hx
    have h2 := chart_jCoord (rd he s) hx'
    rw [← h1, ← h2]; exact congrArg _ h)
  have hd : w - w' ≠ 0 := sub_ne_zero.2 hww
  have hdn : 0 < ‖w - w'‖ := norm_pos_iff.2 hd
  have h1 := normG_sub he s (by linarith : δ ≤ 1 / 20) hwδ hwδ'
  set Δ := normG e s w - normG e s w' with hΔ
  have hq : ‖Δ / (w - w') - 1‖ ≤ 40 * δ := by
    rw [div_sub_one hd, norm_div, div_le_iff₀ hdn]; exact h1
  have hlog := Complex.norm_log_one_add_half_le_self (z := Δ / (w - w') - 1) (by linarith)
  rw [add_sub_cancel] at hlog
  have hre : |Real.log ‖Δ / (w - w')‖| ≤ 60 * δ := by
    rw [← Complex.log_re]
    exact (Complex.abs_re_le_norm _).trans (hlog.trans (by linarith))
  have hz0 : z ≠ 0 := norm_pos_iff.1 hzn
  have hz0' : z' ≠ 0 := norm_pos_iff.1 hzn'
  have hΔe : Δ = Real.exp s * ((z' - z) / (z * z')) := by
    rw [hΔ, hG, hG']; field_simp
  have hzz : 0 < ‖z - z'‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hΔn : Real.log ‖Δ‖ = s + Real.log ‖z - z'‖ - Real.log ‖z‖ - Real.log ‖z'‖ := by
    rw [hΔe, norm_mul, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE,
      norm_sub_rev z' z, Real.log_mul hE.ne' (by positivity), Real.log_exp,
      Real.log_div hzz.ne' (by positivity), Real.log_mul hzn.ne' hzn'.ne']
    ring
  have hΔ0 : 0 < ‖Δ‖ := by
    rw [hΔe]
    exact norm_pos_iff.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 hE.ne')
      (div_ne_zero (sub_ne_zero.2 hne.symm) (mul_ne_zero hz0 hz0')))
  rw [← hΔn, abs_sub_comm]
  rw [norm_div, Real.log_div hΔ0.ne' hdn.ne'] at hre
  refine hre.trans (le_of_eq ?_)
  rw [hδdef]; ring

end IGBlueprint.Lib.N21_3Fin
