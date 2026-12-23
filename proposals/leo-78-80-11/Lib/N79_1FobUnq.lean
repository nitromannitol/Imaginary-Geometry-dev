import IGBlueprint.Lib.N79_1FobTxt
import IGBlueprint.Lib.N72_0FinLtc
import IGBlueprint.Lib.N53_3FinLog
import IGBlueprint.Lib.N80_1GreenUnique

/-!
# Node 79.1, second line: a mean is fixed by its boundary values

`eq_of_same`: a function which is harmonic on the domain of a radial path, grows at most like the logarithm of the distance to the boundary, and has the boundary values of
the survivor mean at all prime ends but finitely many, is the survivor mean.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N79_1Fob

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N72_0Fin.Ltc

variable {r : Radial} {t : ℝ≥0}

/-- The inverse chart at the time `t` is normalized. -/
theorem inv_norm {W : Angle} (hc : Continuous W) (hg : diskGenerated W t) : normalizedDisk (Us W t) t (Fs W t) := by
  have hW : ContinuousOn (fun s : ℝ => W s.toNNReal) (Icc 0 (t : ℝ)) := (hc.comp continuous_real_toNNReal).continuousOn
  have ho : IsOpen (radialDomain W t) := by
    rw [← hg.2.2.1.image_eq]
    exact QuantumZipper.CA.isOpen_image_of_injOn' isOpen_ball hg.2.1 hg.2.2.1.injOn
  have hp : points (Us W t) = radialDomain W t := ho.interior_eq
  have hd := radialInv_hasDerivAt_zero hW
  have h1 : deriv (radialInv W t) 0 = ((Real.exp (-(t:ℝ)) : ℝ) : ℂ) := by rw [hd.deriv]; push_cast; rfl
  have hn : N34_5Fin.Nm (points (Us W t)) (radialInv W t) := by
    refine ⟨⟨hg.2.1, by rw [hp]; exact hg.2.2.1⟩, radialInv_zero hW, ?_⟩
    rw [h1, Complex.zero_lt_real]; exact Real.exp_pos _
  have h2 := hn.chart
  have h3 : -Real.log ‖deriv (radialInv W t) 0‖ = (t : ℝ) := by
    rw [h1, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp, neg_neg]
  rw [h3] at h2; exact h2

/-- The mean of a word is bounded. -/
theorem word_bdd (a : CircleWord) (q C : ℝ) : ∃ B, ∀ z, |a.harmonic q C z| ≤ B := by
  refine ⟨|C - (a.w + (∑ i, a.ρ i * a.v i) / 2) / Real.sqrt q| + |2 / Real.sqrt q| * π + ∑ i, |a.ρ i / Real.sqrt q| * π, fun z => ?_⟩
  unfold CircleWord.harmonic
  refine (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl ?_)) ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi _) (abs_nonneg _)

theorem surv_grow (hc : Continuous r.W) (hg : diskGenerated r.W t) (a : CircleWord) (q C : ℝ) :
    ∃ B, 0 ≤ B ∧ ∀ w ∈ D, |r.survivorMean a q 0 C t (r.inv t w)| ≤ B * (1 - Real.log (1 - ‖w‖)) := by
  obtain ⟨B, hB⟩ := word_bdd (r.atCut a t) q C
  obtain ⟨C1, h1, h1'⟩ := N53_3Fin.ratio_grow (inv_norm hc hg)
  obtain ⟨C2, h2, h2'⟩ := N53_3Fin.deriv_grow (inv_norm hc hg)
  have hW : ContinuousOn (fun s : ℝ => r.W s.toNNReal) (Icc 0 (t : ℝ)) := (hc.comp continuous_real_toNNReal).continuousOn
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  refine ⟨B + |a.strength q| * C1 + |chi q| * C2, by positivity, fun w hw => ?_⟩
  have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 hw
  have hl : 1 ≤ 1 - Real.log (1 - ‖w‖) := by linarith [Real.log_nonpos (show 0 ≤ 1 - ‖w‖ by linarith) (by linarith [norm_nonneg w])]
  have e1 : r.g t (r.inv t w) = w := (RadGen.invOn_radial hW).1 hw
  have e2 := N21_1Pair.radial_logRatio_inverse_cancel hc t hw
  have e3 := N21_1Pair.radial_logDeriv_inverse_cancel hc t hw
  have b1 : |(logRatio D (r.inv t) (-(t : ℝ)) w).im| ≤ _ := (Complex.abs_im_le_norm _).trans (h1' w hw)
  have b2 : |(logDeriv D (r.inv t) (-(t : ℝ)) w).im| ≤ _ := (Complex.abs_im_le_norm _).trans (h2' w hw)
  unfold Radial.survivorMean
  simp only [e1, e2, e3, Complex.neg_im, zero_mul, add_zero]
  refine (abs_sub _ _).trans ?_
  have k1 := abs_add_le ((r.atCut a t).harmonic q C w) (a.strength q * -(logRatio D (r.inv t) (-(t : ℝ)) w).im)
  rw [abs_mul, abs_neg] at k1
  rw [abs_mul, abs_neg]
  have k2 := mul_le_mul_of_nonneg_left b1 (abs_nonneg (a.strength q))
  have k3 := mul_le_mul_of_nonneg_left b2 (abs_nonneg (chi q))
  have k4 : B ≤ B * (1 - Real.log (1 - ‖w‖)) := le_mul_of_one_le_right hB0 hl
  linarith [hB w]

/-! ### The chart of the circle -/

/-- The chart of the disc at the point `cis a`. -/
def ech (a : ℝ) (w : ℂ) : ℂ := cis a * Complex.exp (Complex.I * w)

theorem ech_norm (a : ℝ) (w : ℂ) : ‖ech a w‖ = Real.exp (-w.im) := by
  unfold ech cis
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_exp]
  simp

theorem ech_mem {a : ℝ} {w : ℂ} (hw : w ∈ H) : ech a w ∈ D := by
  have : 0 < w.im := hw
  rw [IGBlueprint.D, mem_ball_zero_iff, ech_norm, Real.exp_lt_one_iff]
  linarith

theorem ech_real (a x : ℝ) : ech a (x : ℂ) = cis (a + x) := by
  unfold ech cis
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem ech_cont (a : ℝ) : Continuous (ech a) := by unfold ech; fun_prop

theorem ech_tendsto (a x : ℝ) : Tendsto (ech a) (𝓝[H] (x : ℂ)) (𝓝[D] cis (a + x)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · rw [← ech_real]; exact ((ech_cont a).tendsto _).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with w hw using ech_mem hw

theorem ech_injOn (a : ℝ) : InjOn (ech a) (halfDisk 1) := by
  intro u hu v hv h
  have h1 : Complex.exp (Complex.I * u) = Complex.exp (Complex.I * v) :=
    mul_left_cancel₀ (show cis a ≠ 0 from Complex.exp_ne_zero _) h
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have h2 : u - v = n * (2 * π) := by
    have : Complex.I * (u - v - n * (2 * π)) = 0 := by linear_combination hn
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h Complex.I_ne_zero
    · linear_combination h
  have h3 : ‖u - v‖ < 2 := by
    have := norm_sub_le u v
    have a1 := mem_ball_zero_iff.1 hu.2
    have a2 := mem_ball_zero_iff.1 hv.2
    linarith
  have h4 : n = 0 := by
    by_contra h0
    have h5 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    rw [h2, show ((n : ℂ) * (2 * π)) = ((n * (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos Real.two_pi_pos] at h3
    nlinarith [Real.pi_gt_three]
  rw [h4] at h2
  simpa [sub_eq_zero] using h2

theorem ech_back (a : ℝ) {F : ℂ → ℝ} (h : Tendsto (F ∘ ech a) (𝓝[H] ((0 : ℝ) : ℂ)) (𝓝 0)) : Tendsto F (𝓝[D] cis a) (𝓝 0) := by
  have hne : cis a ≠ 0 := Complex.exp_ne_zero _
  set L : ℂ → ℂ := fun z => -Complex.I * Complex.log (z / cis a) with hL
  have h1 : ContinuousAt L (cis a) := by
    refine continuousAt_const.mul (ContinuousAt.clog (by fun_prop) ?_)
    rw [div_self hne]; exact Complex.one_mem_slitPlane
  have h0 : L (cis a) = ((0 : ℝ) : ℂ) := by simp [hL, div_self hne]
  have hz : ∀ᶠ z in 𝓝[D] cis a, z ≠ 0 := mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds hne)
  have h2 : Tendsto L (𝓝[D] cis a) (𝓝[H] ((0 : ℝ) : ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by rw [← h0]; exact h1.tendsto.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin, hz] with z hzD hz0
    have e : (L z).im = -Real.log ‖z‖ := by
      have hn : ‖cis a‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I a
      simp [hL, Complex.log_re, hn]
    show 0 < (L z).im
    rw [e]
    linarith [Real.log_neg (norm_pos_iff.2 hz0) (mem_ball_zero_iff.1 hzD)]
  refine (h.comp h2).congr' ?_
  filter_upwards [hz] with z hz0
  have e : ech a (L z) = z := by
    show cis a * Complex.exp (Complex.I * (-Complex.I * Complex.log (z / cis a))) = z
    rw [show Complex.I * (-Complex.I * Complex.log (z / cis a)) = Complex.log (z / cis a) by linear_combination (-Complex.log (z / cis a)) * Complex.I_mul_I,
      Complex.exp_log (div_ne_zero hz0 hne), mul_div_cancel₀ _ hne]
  show F (ech a (L z)) = F z
  rw [e]

end IGBlueprint.Lib.N79_1Fob
