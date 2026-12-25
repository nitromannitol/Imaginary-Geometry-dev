import MoT.S03A1BH

/-!
# A1b, part J: the rings

In the bulk the ring is the mollified circle of radius 6; its potential is `log 6` on the ball of radius 5. At the edge the profile must
stay in the upper half-plane: the ring is cut off below the height `ζ`, and `ζ` is chosen so small (it depends on the scale) that the
potential of the even part is constant up to `e^{-s}`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open IGBlueprint.Lib.N76_1CircleRead IGBlueprint.Lib.N76_1Fin
open scoped NNReal ENNReal Real

namespace MoT.S03A1B

def rg : ℂ → ℝ := circleKernel 1 (0, 6)

theorem rg_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) rg := circleKernel_smooth one_pos _
theorem rg_nonneg (z : ℂ) : 0 ≤ rg z := circleKernel_nonneg one_pos _ _

theorem rg_le {z : ℂ} (h : rg z ≠ 0) : ‖z‖ ≤ 7 := by
  have := circleKernel_support one_pos ((0 : ℂ), (6 : ℝ)) (subset_tsupport _ h)
  rw [mem_closedBall_zero_iff] at this
  refine this.trans ?_
  norm_num [abs_of_pos]

theorem rg_ge {z : ℂ} (h : rg z ≠ 0) : 5 ≤ ‖z‖ := by
  by_contra hn
  refine h ?_
  unfold rg circleKernel
  rw [Real.circleAverage_def]
  have : ∀ θ : ℝ, scaledBump 1 (z - circleMap 0 6 θ) = 0 := fun θ => by
    refine scaledBump_zero one_pos ?_
    have h1 : ‖circleMap 0 6 θ‖ = 6 := by simp [circleMap]
    have h2 := norm_sub_norm_le (circleMap 0 6 θ) z
    rw [norm_sub_rev] at h2
    linarith [not_le.1 hn]
  simp [this]

theorem rg_star (z : ℂ) : rg (star z) = rg z := by
  by_cases hz : z = 0
  · simp [hz]
  have hz' : star z ≠ 0 := by simpa using hz
  let a : Circle := ⟨star z / z, by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_div, norm_star, div_self (norm_ne_zero_iff.2 hz)]⟩
  have h : (a : ℂ) * z = star z := div_mul_cancel₀ _ hz
  rw [← h]; exact IGBlueprint.Lib.N76_1CenteredCircles.circleKernel_centered_rotate 1 6 a z

theorem rg_dns : Dns rg :=
  ⟨rg_smooth.continuous, rg_nonneg, IGBlueprint.Lib.N76_1CenteredCircles.circleKernel_integral one_pos _,
    fun _ h => (rg_le h).trans (by norm_num)⟩

theorem rg_lp {x : ℂ} (hx : ‖x‖ ≤ 3) : lp rg x = Real.log 6 := by
  have h := integral_kernel_log one_pos (0 : ℂ) (r := 6) (by norm_num) x
  have e : lp rg x = ∫ y, circleKernel 1 (0, 6) y * Real.log ‖x - y‖ := integral_congr_ae (ae_of_all _ fun w => mul_comm _ _)
  rw [e, h]
  have : ∀ᵐ u ∂beta, Real.log (max 6 ‖(0 : ℂ) - (x - (1 : ℝ) • u)‖) = Real.log 6 := by
    filter_upwards [IGBlueprint.Lib.N76_1BumpScale.unit_bump_ae] with u hu
    rw [max_eq_left]
    rw [zero_sub, norm_neg, one_smul]
    linarith [norm_sub_le x u]
  rw [integral_congr_ae this]; simp

theorem ring_bulk (s : ℝ) : Ring 0 rg s :=
  ⟨Real.log 6, fun x hx => by rw [rg_lp hx, zero_mul, add_zero, sub_self, abs_zero]; exact (Real.exp_pos _).le⟩

/-! ## The ring at the edge -/

/-- The cutoff at height `1/(n+1)`. -/
def ct (n : ℕ) (w : ℂ) : ℝ := Real.smoothTransition (((n : ℝ) + 1) * w.im - 1)

theorem ct_smooth (n : ℕ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ct n) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul Complex.imCLM.contDiff).sub contDiff_const)

theorem ct_nonneg (n : ℕ) (w : ℂ) : 0 ≤ ct n w := Real.smoothTransition.nonneg _
theorem ct_le (n : ℕ) (w : ℂ) : ct n w ≤ 1 := Real.smoothTransition.le_one _

theorem ct_im {n : ℕ} {w : ℂ} (h : ct n w ≠ 0) : ((n : ℝ) + 1)⁻¹ ≤ w.im := by
  by_contra hn
  refine h (Real.smoothTransition.zero_of_nonpos ?_)
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have := mul_lt_mul_of_pos_left (not_le.1 hn) hp
  rw [mul_inv_cancel₀ hp.ne'] at this; linarith

theorem ct_lim {w : ℂ} (h : w.im ≠ 0) : Tendsto (fun n => ct n w + ct n (star w)) atTop (𝓝 1) := by
  have key : ∀ w : ℂ, 0 < w.im → ∀ᶠ n in atTop, ct n w + ct n (star w) = 1 := fun w hw => by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / w.im)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h0 : (N : ℝ) ≤ n := Nat.cast_le.2 hn
    have h1 : 2 / w.im < (n : ℝ) + 1 := hN.trans_le (by linarith)
    rw [div_lt_iff₀ hw] at h1
    have a1 : ct n w = 1 := Real.smoothTransition.one_of_one_le (by linarith)
    have a2 : ct n (star w) = 0 := Real.smoothTransition.zero_of_nonpos (by
      have : (star w).im = -w.im := rfl
      rw [this]; nlinarith)
    rw [a1, a2, add_zero]
  rcases lt_or_gt_of_ne h with h1 | h1
  · have := key (star w) (show 0 < -w.im by linarith)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [this] with n hn
    rw [star_star] at hn; rw [add_comm]; exact hn.symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [key w h1] with n hn using hn.symm

def dl (n : ℕ) : ℝ := ∫ w, rg w * |ct n w + ct n (star w) - 1|

theorem ct_meas (n : ℕ) : Continuous fun w => ct n w + ct n (star w) - 1 :=
  (((ct_smooth n).continuous).add ((ct_smooth n).continuous.comp continuous_star)).sub continuous_const

theorem ct_abs (n : ℕ) (w : ℂ) : |ct n w + ct n (star w) - 1| ≤ 1 := by
  rw [abs_le]; constructor <;> linarith [ct_nonneg n w, ct_nonneg n (star w), ct_le n w, ct_le n (star w)]

theorem dl_int (n : ℕ) : Integrable fun w => rg w * |ct n w + ct n (star w) - 1| :=
  rg_dns.int.mono' (rg_dns.cont.mul (ct_meas n).abs).measurable.aestronglyMeasurable (ae_of_all _ fun w => by
    rw [Real.norm_of_nonneg (mul_nonneg (rg_nonneg w) (abs_nonneg _))]
    exact mul_le_of_le_one_right (rg_nonneg w) (ct_abs n w))

theorem dl_lim : Tendsto dl atTop (𝓝 0) := by
  have h0 : ∀ᵐ w : ℂ, w.im ≠ 0 := by
    have : (volume : Measure ℂ) {w | w.im = 0} = 0 := by
      have h := MeasureTheory.Measure.addHaar_submodule (volume : Measure ℂ) (LinearMap.ker Complex.imLm) (by
        intro h
        have : Complex.I ∈ LinearMap.ker Complex.imLm := by rw [h]; trivial
        simp at this)
      exact h
    exact measure_eq_zero_iff_ae_notMem.1 this
  have h := tendsto_integral_of_dominated_convergence (μ := (volume : Measure ℂ)) (F := fun n w => rg w * |ct n w + ct n (star w) - 1|)
    (f := fun _ => 0) rg (fun n => (dl_int n).aestronglyMeasurable) rg_dns.int (fun n => ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (mul_nonneg (rg_nonneg w) (abs_nonneg _))]
      exact mul_le_of_le_one_right (rg_nonneg w) (ct_abs n w)) (by
      filter_upwards [h0] with w hw
      have := ((ct_lim hw).sub_const 1).abs.const_mul (rg w)
      simpa using this)
  rw [integral_zero] at h; exact h

theorem ring_edge : ∃ B, 0 ≤ B ∧ ∀ s, ∃ χ : ℂ → ℝ, ∃ ζ > 0, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ Prof B χ ∧
    (∀ z, χ z ≠ 0 → ζ ≤ z.im ∧ ‖z‖ ≤ 7) ∧ Ring 1 χ s := by
  obtain ⟨B, hB, pB⟩ := rg_dns.prof
  refine ⟨4 * B, by positivity, fun s => ?_⟩
  have hs := Real.exp_pos (-s)
  obtain ⟨n, hn⟩ := (dl_lim.eventually (gt_mem_nhds (show 0 < min (1 / 2) (Real.exp (-s) / 72) by positivity))).exists
  have hn1 : dl n ≤ 1 / 2 := hn.le.trans (min_le_left _ _)
  have hn2 : 72 * dl n ≤ Real.exp (-s) := by have := hn.le.trans (min_le_right _ _); linarith
  have iB : ∀ f : ℂ → ℝ, Continuous f → (∀ w, 0 ≤ f w) → (∀ w, f w ≤ 1) → Integrable fun w => rg w * f w := fun f hf h0 h1 =>
    rg_dns.int.mono' (rg_dns.cont.mul hf).measurable.aestronglyMeasurable (ae_of_all _ fun w => by
      rw [Real.norm_of_nonneg (mul_nonneg (rg_nonneg w) (h0 w))]
      exact mul_le_of_le_one_right (rg_nonneg w) (h1 w))
  have cs : Continuous fun w => ct n (star w) := (ct_smooth n).continuous.comp continuous_star
  have i1 := iB (ct n) (ct_smooth n).continuous (ct_nonneg n) (ct_le n)
  have i2 := iB (fun w => ct n (star w)) cs (fun w => ct_nonneg n _) (fun w => ct_le n _)
  set m := ∫ w, rg w * ct n w with hm
  have m2 : ∫ w, rg w * ct n (star w) = m := by
    rw [hm, ← MoT.S03F1.integral_star]; simp only [rg_star, star_star]
  have e2 : 2 * m - 1 = ∫ w, rg w * (ct n w + ct n (star w) - 1) := by
    have h1 := integral_sub (i1.add i2) rg_dns.int
    have h2 := integral_add i1 i2
    simp only [Pi.add_apply] at h1 h2
    rw [h2, m2, rg_dns.mass] at h1
    rw [two_mul, ← h1]; exact integral_congr_ae (ae_of_all _ fun w => by ring)
  have hd : |2 * m - 1| ≤ dl n := by
    rw [e2, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (ae_of_all _ fun w => ?_)))
    simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (rg_nonneg w)]
  have hm4 : 1 / 4 ≤ m := by linarith [(abs_le.1 hd).1]
  have hm0 : 0 < m := by linarith
  have hmi : m⁻¹ ≤ 4 := by rw [inv_le_comm₀ hm0 (by norm_num)]; linarith
  set χ : ℂ → ℝ := fun w => rg w * ct n w * m⁻¹ with hχ
  have cχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ := (rg_smooth.mul (ct_smooth n)).mul contDiff_const
  have hne : ∀ z, χ z ≠ 0 → ((n : ℝ) + 1)⁻¹ ≤ z.im ∧ ‖z‖ ≤ 7 := fun z hz => by
    have h1 := left_ne_zero_of_mul hz
    exact ⟨ct_im (right_ne_zero_of_mul h1), rg_le (left_ne_zero_of_mul h1)⟩
  have dχ : Dns χ := ⟨cχ.continuous, fun z => mul_nonneg (mul_nonneg (rg_nonneg z) (ct_nonneg n z)) (inv_nonneg.2 hm0.le), by
    rw [hχ, integral_mul_const, ← hm, mul_inv_cancel₀ hm0.ne'], fun z hz => (hne z hz).2.trans (by norm_num)⟩
  refine ⟨χ, _, by positivity, cχ, ⟨dχ, fun x hx => ?_⟩, hne, ⟨2 * Real.log 6, fun x hx => ?_⟩⟩
  · obtain ⟨M, -, hb⟩ := dχ.log_aux
    obtain ⟨M', -, hb'⟩ := rg_dns.log_aux
    have h1 : ∫ w, |Real.log ‖x - w‖| * χ w ≤ ∫ w, 4 * (|Real.log ‖x - w‖| * rg w) :=
      integral_mono (hb x).1 ((hb' x).1.const_mul 4) fun w => by
        have h2 : rg w * ct n w * m⁻¹ ≤ rg w * 1 * 4 := mul_le_mul (mul_le_mul_of_nonneg_left (ct_le n w) (rg_nonneg w)) hmi
          (inv_nonneg.2 hm0.le) (by linarith [rg_nonneg w])
        have h3 := mul_le_mul_of_nonneg_left h2 (abs_nonneg (Real.log ‖x - w‖))
        show |Real.log ‖x - w‖| * (rg w * ct n w * m⁻¹) ≤ _
        linarith
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (pB.pot x hx) (by norm_num))
  · have j1 := dχ.int_log x
    have j2 := dχ.star.int_log x
    have j3 := (rg_dns.int_log x).const_mul 2
    have e : lp χ x + 1 * lp (fun z => χ (star z)) x - 2 * Real.log 6 =
        ∫ w, Real.log ‖x - w‖ * (rg w * (((ct n w + ct n (star w) - 1) + (1 - 2 * m)) * m⁻¹)) := by
      rw [← rg_lp hx, one_mul]
      unfold lp
      rw [← integral_const_mul]
      have h1 := integral_sub (j1.add j2) j3
      have h2 := integral_add j1 j2
      simp only [Pi.add_apply] at h1 h2
      rw [← h2, ← h1]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [hχ, rg_star]
      field_simp; ring
    rw [e, ← Real.norm_eq_abs]
    have h1 : Integrable fun w => 36 * (rg w * |ct n w + ct n (star w) - 1| + rg w * dl n) :=
      ((dl_int n).add (rg_dns.int.mul_const _)).const_mul 36
    refine (norm_integral_le_of_norm_le h1 (ae_of_all _ fun w => ?_)).trans ?_
    · by_cases hw : rg w = 0
      · simp [hw]
      have l1 : 2 ≤ ‖x - w‖ := by
        have := norm_sub_norm_le w x
        rw [norm_sub_rev] at this; linarith [rg_ge hw]
      have l2 : ‖x - w‖ ≤ 10 := (norm_sub_le _ _).trans (by linarith [rg_le hw])
      have l3 : |Real.log ‖x - w‖| ≤ 9 := by
        rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
        exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have l4 : |((ct n w + ct n (star w) - 1) + (1 - 2 * m)) * m⁻¹| ≤ (|ct n w + ct n (star w) - 1| + dl n) * 4 := by
        rw [abs_mul, abs_of_pos (inv_pos.2 hm0)]
        refine mul_le_mul ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) hmi (inv_nonneg.2 hm0.le)
          (add_nonneg (abs_nonneg _) ((abs_nonneg _).trans hd))
        rw [abs_sub_comm]; exact hd
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (rg_nonneg w), Real.norm_eq_abs]
      have := mul_le_mul l3 (mul_le_mul_of_nonneg_left l4 (rg_nonneg w)) (mul_nonneg (rg_nonneg w) (abs_nonneg _)) (by norm_num)
      linarith
    · rw [integral_const_mul]
      have h2 := integral_add (dl_int n) (rg_dns.int.mul_const (dl n))
      rw [h2, integral_mul_const, rg_dns.mass]
      show 36 * (dl n + 1 * dl n) ≤ _
      linarith

end MoT.S03A1B
