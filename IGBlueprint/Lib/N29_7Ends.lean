import IGBlueprint.Lib.N29_7Defs
import IGBlueprint.Lib.N42_1WordField
import IGBlueprint.Lib.KoebeScaling
import IGBlueprint.Lib.KoebeAreaBound
import IGBlueprint.S26Reflection
import QuantumZipper.Proofs.Complex.BasicsUnivalent

/-! Node 29.7: the harmonic mean on the slit domain has no charge at the two
ends of a lens. The only input from complex analysis is that the lift map
composed with the exponential is univalent and omits zero, so that its
logarithm, the logarithm of its derivative and the argument grow at most
logarithmically at the boundary. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N29_7

/-- The logarithmic weight of the boundary distance. -/
def ell (z : ℂ) : ℝ := max 0 (-Real.log z.im)

lemma ell_nonneg (z : ℂ) : 0 ≤ ell z := le_max_left _ _

lemma ball_im_subset_H {z : ℂ} : ball z z.im ⊆ H := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  have h := abs_im_le_norm (w - z)
  rw [sub_im] at h
  have := neg_abs_le (w.im - z.im)
  show 0 < w.im
  linarith

lemma isOpen_H' : IsOpen (H : Set ℂ) := QuantumZipper.isOpen_H

/-- Quarter theorem on the largest disk in the half plane. -/
lemma quarter_H {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g H) (hi : InjOn g H)
    {z : ℂ} (hz : z ∈ H) :
    ball (g z) (z.im * ‖deriv g z‖ / 4) ⊆ g '' ball z z.im :=
  IGBlueprint.Lib.KoebeScaling.ball_subset_image_quarter_disk hz
    (hd.mono ball_im_subset_H) (hi.mono ball_im_subset_H)

/-- Second coefficient bound on the largest disk in the half plane. -/
lemma second_H {g : ℂ → ℂ} (hd : DifferentiableOn ℂ g H) (hi : InjOn g H)
    {z : ℂ} (hz : z ∈ H) :
    ‖deriv (deriv g) z / deriv g z‖ ≤ 4 / z.im := by
  have hy : 0 < z.im := hz
  have hyc : (z.im : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
  have hg' : deriv g z ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_H' hd hi hz
  set e : ℂ → ℂ := fun w => z + (z.im : ℂ) * w with he
  have hmaps : MapsTo e (ball 0 1) (ball z z.im) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    rw [mem_ball, dist_eq_norm, he]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hy]
    exact mul_lt_of_lt_one_right hy hw
  have hmapsH : MapsTo e (ball 0 1) H := fun w hw => ball_im_subset_H (hmaps hw)
  have hede : ∀ w, HasDerivAt e (z.im : ℂ) w := fun w => by
    have h := ((hasDerivAt_id w).const_mul (z.im : ℂ)).const_add z
    rw [mul_one] at h
    exact h
  set F : ℂ → ℂ := fun w => (g (e w) - g z) / ((z.im : ℂ) * deriv g z) with hF
  have hgd : ∀ w ∈ H, HasDerivAt g (deriv g w) w := fun w hw =>
    (hd.differentiableAt (isOpen_H'.mem_nhds hw)).hasDerivAt
  have hFder : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt F (deriv g (e w) / deriv g z) w := by
    intro w hw
    have h := (((hgd _ (hmapsH hw)).comp w (hede w)).sub_const (g z)).div_const
      ((z.im : ℂ) * deriv g z)
    refine h.congr_deriv ?_
    rw [mul_comm (deriv g (e w)), mul_div_mul_left _ _ hyc]
  have hFd : DifferentiableOn ℂ F (ball 0 1) := fun w hw =>
    (hFder w hw).differentiableAt.differentiableWithinAt
  have hFi : InjOn F (ball 0 1) := by
    intro w hw w' hw' h
    have h1 : g (e w) = g (e w') := by
      have := (div_left_inj' (mul_ne_zero hyc hg')).1 h
      exact sub_left_inj.1 this
    have h2 := hi (hmapsH hw) (hmapsH hw') h1
    exact mul_left_cancel₀ hyc (add_left_cancel h2)
  have he0 : e 0 = z := by simp [he]
  have hF0 : F 0 = 0 := by simp [hF, he0]
  have hF1 : deriv F 0 = 1 := by
    rw [(hFder 0 (mem_ball_self one_pos)).deriv, he0, div_self hg']
  have h2 := IGBlueprint.Lib.KoebeBieberbach.secondCoeffBound_of_exterior
    IGBlueprint.Lib.KoebeAreaBound.norm_first_exterior_coefficient_le_one F hFd hFi hF0 hF1
  have hdd : deriv (deriv F) 0 = deriv (deriv g) z * (z.im : ℂ) / deriv g z := by
    have hev : deriv F =ᶠ[𝓝 0] fun w => deriv g (e w) / deriv g z := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with w hw
      exact (hFder w hw).deriv
    rw [hev.deriv_eq]
    have hdg : DifferentiableAt ℂ (deriv g) (e 0) := by
      rw [he0]
      exact ((hd.analyticAt (isOpen_H'.mem_nhds hz)).deriv).differentiableAt
    have h := ((hdg.hasDerivAt.comp 0 (hede 0)).div_const (deriv g z)).deriv
    rw [he0] at h
    exact h
  rw [hdd, mul_div_right_comm, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hy] at h2
  rwa [le_div_iff₀ hy]

/-- Derivative bounds for a logarithm of a univalent map. -/
lemma log_bounds {L : ℂ → ℂ} (hd : DifferentiableOn ℂ L H)
    (hi : InjOn (fun z => Complex.exp (L z)) H) {z : ℂ} (hz : z ∈ H) :
    deriv L z ≠ 0 ∧ ‖deriv L z‖ ≤ 4 / z.im ∧
      ‖deriv (deriv L) z / deriv L z‖ ≤ 8 / z.im := by
  have hy : 0 < z.im := hz
  set g : ℂ → ℂ := fun z => Complex.exp (L z) with hg
  have hgd : DifferentiableOn ℂ g H := hd.cexp
  have hLd : ∀ w ∈ H, HasDerivAt L (deriv L w) w := fun w hw =>
    (hd.differentiableAt (isOpen_H'.mem_nhds hw)).hasDerivAt
  have hg1 : ∀ w ∈ H, HasDerivAt g (g w * deriv L w) w := fun w hw => (hLd w hw).cexp
  have hg' : deriv g z ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_H' hgd hi hz
  rw [(hg1 z hz).deriv] at hg'
  have hL0 : deriv L z ≠ 0 := right_ne_zero_of_mul hg'
  have h4 : ‖deriv L z‖ ≤ 4 / z.im := by
    have h0 : (0 : ℂ) ∉ ball (g z) (z.im * ‖deriv g z‖ / 4) := by
      intro h
      obtain ⟨w, _, hw⟩ := quarter_H hgd hi hz h
      exact Complex.exp_ne_zero _ hw
    rw [mem_ball, dist_zero_left, not_lt, (hg1 z hz).deriv, norm_mul] at h0
    have hn : 0 < ‖g z‖ := norm_pos_iff.2 (Complex.exp_ne_zero _)
    rw [le_div_iff₀ hy]
    have : ‖g z‖ * (z.im * ‖deriv L z‖) ≤ ‖g z‖ * 4 := by nlinarith [h0]
    rw [mul_comm]
    exact le_of_mul_le_mul_left this hn
  refine ⟨hL0, h4, ?_⟩
  have h2 := second_H hgd hi hz
  have hLL : DifferentiableAt ℂ (deriv L) z :=
    ((hd.analyticAt (isOpen_H'.mem_nhds hz)).deriv).differentiableAt
  have hdd : deriv (deriv g) z = g z * deriv L z * deriv L z + g z * deriv (deriv L) z := by
    have hev : deriv g =ᶠ[𝓝 z] fun w => g w * deriv L w := by
      filter_upwards [isOpen_H'.mem_nhds hz] with w hw
      exact (hg1 w hw).deriv
    rw [hev.deriv_eq]
    exact ((hg1 z hz).mul hLL.hasDerivAt).deriv
  have hq : deriv (deriv g) z / deriv g z = deriv L z + deriv (deriv L) z / deriv L z := by
    have hgz : g z ≠ 0 := Complex.exp_ne_zero _
    rw [hdd, (hg1 z hz).deriv]
    field_simp
  rw [hq] at h2
  have h3 := norm_sub_le (deriv L z + deriv (deriv L) z / deriv L z) (deriv L z)
  rw [add_sub_cancel_left] at h3
  have : (8 : ℝ) / z.im = 4 / z.im + 4 / z.im := by ring
  linarith

/-- A real function whose derivative is at most `C / y` grows at most
logarithmically in every half disk. -/
lemma log_growth {G : ℂ → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ z ∈ H, ∃ G' : ℂ →L[ℝ] ℝ, HasFDerivAt G G' z ∧ ‖G'‖ ≤ C / z.im)
    {u : ℝ} (hu : 0 < u) : ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ halfDisk u, |G z| ≤ K * (1 + ell z) := by
  refine ⟨|G (u * I)| + C + C * |Real.log u| + C, by positivity, fun z hz => ?_⟩
  have hy : 0 < z.im := hz.1
  have hn : ‖z‖ < u := mem_ball_zero_iff.1 hz.2
  have hyu : z.im ≤ u := ((le_abs_self _).trans (abs_im_le_norm z)).trans hn.le
  have hxu : |z.re| ≤ u := (abs_re_le_norm z).trans hn.le
  choose! G' hG' hGn using hG
  have hbound : ∀ w ∈ H, ∀ v : ℂ, ‖v‖ = 1 → |G' w v| ≤ C / w.im := by
    intro w hw v hv
    have := (G' w).le_opNorm v
    rw [hv, mul_one, Real.norm_eq_abs] at this
    exact this.trans (hGn w hw)
  -- the vertical segment
  have hpath : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (z.re : ℂ) + t * I) I t := fun t => by
    have := ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (z.re : ℂ)
    simpa using this
  have hmem : ∀ t : ℝ, 0 < t → (z.re : ℂ) + t * I ∈ H := fun t ht => by
    show 0 < ((z.re : ℂ) + t * I).im
    simpa using ht
  have him : ∀ t : ℝ, ((z.re : ℂ) + t * I).im = t := fun t => by simp
  have hφ : ∀ t : ℝ, 0 < t → HasDerivAt (fun t : ℝ => G ((z.re : ℂ) + t * I))
      (G' ((z.re : ℂ) + t * I) I) t := fun t ht =>
    (hG' _ (hmem t ht)).comp_hasDerivAt t (hpath t)
  have hb : ∀ t : ℝ, 0 < t → |G' ((z.re : ℂ) + t * I) I| ≤ C / t := fun t ht => by
    have := hbound _ (hmem t ht) I Complex.norm_I
    rwa [him] at this
  have hpos : ∀ t ∈ Icc z.im u, 0 < t := fun t ht => hy.trans_le ht.1
  have hmono : ∀ s : ℝ, |s| = 1 →
      MonotoneOn (fun t : ℝ => s * G ((z.re : ℂ) + t * I) + C * Real.log t) (Icc z.im u) := by
    intro s hs
    have hder : ∀ t ∈ Icc z.im u, HasDerivAt
        (fun t : ℝ => s * G ((z.re : ℂ) + t * I) + C * Real.log t)
        (s * G' ((z.re : ℂ) + t * I) I + C * t⁻¹) t := fun t ht =>
      ((hφ t (hpos t ht)).const_mul s).add ((Real.hasDerivAt_log (hpos t ht).ne').const_mul C)
    refine monotoneOn_of_hasDerivWithinAt_nonneg
      (f' := fun t => s * G' ((z.re : ℂ) + t * I) I + C * t⁻¹) (convex_Icc _ _)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hder t (interior_subset ht)).hasDerivWithinAt) (fun t ht => ?_)
    have h := hb t (hpos t (interior_subset ht))
    have h' : |s * G' ((z.re : ℂ) + t * I) I| ≤ C / t := by rwa [abs_mul, hs, one_mul]
    have := (abs_le.1 h').1
    rw [div_eq_mul_inv] at this
    linarith
  have huI : u ∈ Icc z.im u := ⟨hyu, le_rfl⟩
  have hyI : z.im ∈ Icc z.im u := ⟨le_rfl, hyu⟩
  have hv : |G ((z.re : ℂ) + u * I) - G ((z.re : ℂ) + z.im * I)| ≤
      C * (Real.log u - Real.log z.im) := by
    have h1 := hmono 1 abs_one hyI huI hyu
    have h2 := hmono (-1) (by norm_num) hyI huI hyu
    dsimp only at h1 h2
    rw [abs_le]
    constructor <;> linarith
  have hz' : (z.re : ℂ) + z.im * I = z := re_add_im z
  rw [hz'] at hv
  -- the horizontal segment
  have hh : |G ((z.re : ℂ) + u * I) - G (u * I)| ≤ C := by
    have hmemu : ∀ t : ℝ, (t : ℂ) + u * I ∈ H := fun t => by
      show 0 < ((t : ℂ) + u * I).im
      simpa using hu
    have hψ : ∀ t ∈ (univ : Set ℝ), HasDerivWithinAt (fun t : ℝ => G ((t : ℂ) + u * I))
        (G' ((t : ℂ) + u * I) 1) univ t := fun t _ => by
      have hp : HasDerivAt (fun t : ℝ => (t : ℂ) + u * I) 1 t := by
        simpa using (hasDerivAt_id t).ofReal_comp.add_const ((u : ℂ) * I)
      exact ((hG' _ (hmemu t)).comp_hasDerivAt t hp).hasDerivWithinAt
    have hb1 : ∀ t ∈ (univ : Set ℝ), ‖G' ((t : ℂ) + u * I) 1‖ ≤ C / u := fun t _ => by
      have := hbound _ (hmemu t) 1 norm_one
      simpa using this
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le hψ hb1
      (mem_univ 0) (mem_univ z.re)
    simp only [Real.norm_eq_abs, sub_zero, ofReal_zero, zero_add] at h
    calc _ ≤ C / u * |z.re| := h
      _ ≤ C / u * u := by gcongr
      _ = C := div_mul_cancel₀ C hu.ne'
  have hl : -Real.log z.im ≤ ell z := le_max_right _ _
  have hlu : Real.log u ≤ |Real.log u| := le_abs_self _
  have h1 := abs_sub_abs_le_abs_sub (G z) (G ((z.re : ℂ) + u * I))
  have h2 := abs_sub_abs_le_abs_sub (G ((z.re : ℂ) + u * I)) (G (u * I))
  rw [abs_sub_comm] at hv
  have hCl : C * (Real.log u - Real.log z.im) ≤ C * (|Real.log u| + ell z) :=
    mul_le_mul_of_nonneg_left (by linarith) hC
  have hKl : 0 ≤ (|G (u * I)| + C + C * |Real.log u|) * ell z :=
    mul_nonneg (by positivity) (ell_nonneg z)
  nlinarith [ell_nonneg z]

lemma fderiv_re_of {h : ℂ → ℂ} {h' z : ℂ} (hh : HasDerivAt h h' z) :
    ∃ F : ℂ →L[ℝ] ℝ, HasFDerivAt (fun w => (h w).re) F z ∧ ‖F‖ ≤ ‖h'‖ := by
  refine ⟨_, reCLM.hasFDerivAt.comp z (hh.hasFDerivAt.restrictScalars ℝ), ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  change |(w * h').re| ≤ ‖h'‖ * ‖w‖
  exact (abs_re_le_norm _).trans_eq (by rw [norm_mul, mul_comm])

lemma fderiv_im_of {h : ℂ → ℂ} {h' z : ℂ} (hh : HasDerivAt h h' z) :
    ∃ F : ℂ →L[ℝ] ℝ, HasFDerivAt (fun w => (h w).im) F z ∧ ‖F‖ ≤ ‖h'‖ := by
  refine ⟨_, imCLM.hasFDerivAt.comp z (hh.hasFDerivAt.restrictScalars ℝ), ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun w => ?_
  change |(w * h').im| ≤ ‖h'‖ * ‖w‖
  exact (abs_im_le_norm _).trans_eq (by rw [norm_mul, mul_comm])

/-- A continuous argument of the derivative of `L`. -/
def ArgLift (L : ℂ → ℂ) (a : ℂ → ℝ) : Prop :=
  ContinuousOn a H ∧ ∀ z ∈ H, Complex.exp (a z * I) = deriv L z / ‖deriv L z‖

lemma exp_im_log {w : ℂ} (hw : w ≠ 0) : Complex.exp ((Complex.log w).im * I) = w / ‖w‖ := by
  have h := Complex.norm_mul_exp_arg_mul_I w
  rw [Complex.log_im, eq_div_iff (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)), mul_comm]
  exact h

lemma unit_div {w w0 : ℂ} (hw : w ≠ 0) (hw0 : w0 ≠ 0) :
    w0 / (‖w0‖ : ℂ) * ((w / w0) / (‖w / w0‖ : ℂ)) = w / ‖w‖ := by
  have h1 : (‖w0‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0)
  have h2 : (‖w‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)
  rw [norm_div, ofReal_div]
  field_simp

/-- Locally a continuous argument is the imaginary part of a logarithm. -/
lemma ArgLift.local_eq {L : ℂ → ℂ} {a : ℂ → ℝ} (ha : ArgLift L a)
    (hd : DifferentiableOn ℂ L H) (h0 : ∀ z ∈ H, deriv L z ≠ 0) {z0 : ℂ} (hz0 : z0 ∈ H) :
    a =ᶠ[𝓝 z0] fun z => a z0 + (Complex.log (deriv L z / deriv L z0)).im := by
  have hH := isOpen_H'.mem_nhds hz0
  have hdL : ContinuousAt (deriv L) z0 := (hd.analyticAt hH).deriv.continuousAt
  have hq : ContinuousAt (fun z => deriv L z / deriv L z0) z0 := hdL.div_const _
  have hslit : deriv L z0 / deriv L z0 ∈ slitPlane := by
    rw [div_self (h0 z0 hz0)]; exact one_mem_slitPlane
  have hb : ContinuousAt (fun z => a z0 + (Complex.log (deriv L z / deriv L z0)).im) z0 :=
    continuousAt_const.add (continuous_im.continuousAt.comp (hq.clog hslit))
  have hac : ContinuousAt a z0 := ha.1.continuousAt hH
  have hd0 : ContinuousAt
      (fun z => a z - (a z0 + (Complex.log (deriv L z / deriv L z0)).im)) z0 := hac.sub hb
  have hz00 : a z0 - (a z0 + (Complex.log (deriv L z0 / deriv L z0)).im) = 0 := by
    rw [div_self (h0 z0 hz0)]; simp
  have hsmall : ∀ᶠ z in 𝓝 z0,
      |a z - (a z0 + (Complex.log (deriv L z / deriv L z0)).im)| < 2 * π := by
    have := hd0.abs.tendsto
    rw [hz00, abs_zero] at this
    exact this.eventually_lt_const (by positivity)
  filter_upwards [hsmall, hH] with z hz hzH
  have h1 : Complex.exp (a z * I) =
      Complex.exp (((a z0 + (Complex.log (deriv L z / deriv L z0)).im : ℝ) : ℂ) * I) := by
    rw [ofReal_add, add_mul, Complex.exp_add,
      exp_im_log (div_ne_zero (h0 z hzH) (h0 z0 hz0)), ha.2 z hzH, ha.2 z0 hz0,
      unit_div (h0 z hzH) (h0 z0 hz0)]
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  have hn' : a z - (a z0 + (Complex.log (deriv L z / deriv L z0)).im) = n * (2 * π) := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  rw [hn', abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at hz
  have hn0 : n = 0 := by
    have h2 : |(n : ℝ)| < 1 := (mul_lt_iff_lt_one_left (by positivity : (0:ℝ) < 2 * π)).1 hz
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  rw [hn0, Int.cast_zero, zero_mul, sub_eq_zero] at hn'
  exact hn'

/-- Logarithmic growth of the logarithm, of the log derivative and of the argument. -/
lemma chart_growth {L : ℂ → ℂ} {a : ℂ → ℝ} (hd : DifferentiableOn ℂ L H)
    (hi : InjOn (fun z => Complex.exp (L z)) H) (ha : ArgLift L a) {u : ℝ} (hu : 0 < u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ halfDisk u,
      |(L z).re| ≤ K * (1 + ell z) ∧ |(L z).im| ≤ K * (1 + ell z) ∧
      |Real.log ‖deriv L z‖| ≤ K * (1 + ell z) ∧ |a z| ≤ K * (1 + ell z) := by
  have h0 : ∀ z ∈ H, deriv L z ≠ 0 := fun z hz => (log_bounds hd hi hz).1
  have hLd : ∀ w ∈ H, HasDerivAt L (deriv L w) w := fun w hw =>
    (hd.differentiableAt (isOpen_H'.mem_nhds hw)).hasDerivAt
  have hlog : ∀ z0 ∈ H, HasDerivAt (fun z => Complex.log (deriv L z / deriv L z0))
      (deriv (deriv L) z0 / deriv L z0) z0 := by
    intro z0 hz0
    have h1 : HasDerivAt (deriv L) (deriv (deriv L) z0) z0 :=
      ((hd.analyticAt (isOpen_H'.mem_nhds hz0)).deriv).differentiableAt.hasDerivAt
    have h2 := (h1.div_const (deriv L z0)).clog
      (by rw [div_self (h0 z0 hz0)]; exact one_mem_slitPlane)
    rwa [div_self (h0 z0 hz0), div_one] at h2
  obtain ⟨K1, hK1, h1⟩ := log_growth (G := fun z => (L z).re) (C := 8) (by norm_num)
    (fun z hz => by
      obtain ⟨F, hF, hn⟩ := fderiv_re_of (hLd z hz)
      refine ⟨F, hF, hn.trans ((log_bounds hd hi hz).2.1.trans ?_)⟩
      have hy : 0 < z.im := hz
      gcongr
      norm_num) hu
  obtain ⟨K2, hK2, h2⟩ := log_growth (G := fun z => (L z).im) (C := 8) (by norm_num)
    (fun z hz => by
      obtain ⟨F, hF, hn⟩ := fderiv_im_of (hLd z hz)
      refine ⟨F, hF, hn.trans ((log_bounds hd hi hz).2.1.trans ?_)⟩
      have hy : 0 < z.im := hz
      gcongr
      norm_num) hu
  obtain ⟨K3, hK3, h3⟩ := log_growth (G := fun z => Real.log ‖deriv L z‖) (C := 8)
    (by norm_num) (fun z0 hz0 => by
      obtain ⟨F, hF, hn⟩ := fderiv_re_of (hlog z0 hz0)
      refine ⟨F, ?_, hn.trans (log_bounds hd hi hz0).2.2⟩
      refine (hF.add_const (Real.log ‖deriv L z0‖)).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_H'.mem_nhds hz0] with z hz
      rw [Complex.log_re, norm_div, Real.log_div (norm_ne_zero_iff.2 (h0 z hz))
        (norm_ne_zero_iff.2 (h0 z0 hz0)), sub_add_cancel]) hu
  obtain ⟨K4, hK4, h4⟩ := log_growth (G := a) (C := 8) (by norm_num) (fun z0 hz0 => by
      obtain ⟨F, hF, hn⟩ := fderiv_im_of (hlog z0 hz0)
      refine ⟨F, ?_, hn.trans (log_bounds hd hi hz0).2.2⟩
      refine (hF.const_add (a z0)).congr_of_eventuallyEq ?_
      exact ha.local_eq hd h0 hz0) hu
  refine ⟨K1 + K2 + K3 + K4, by positivity, fun z hz => ?_⟩
  have hl : 0 ≤ 1 + ell z := by linarith [ell_nonneg z]
  refine ⟨(h1 z hz).trans ?_, (h2 z hz).trans ?_, (h3 z hz).trans ?_, (h4 z hz).trans ?_⟩ <;>
    exact mul_le_mul_of_nonneg_right (by linarith) hl

/-- Growth of `m` along a univalent exponential chart. -/
lemma mean_growth {S : Set ℂ} {m : ℂ → ℝ} (hm : Growth S m) (hS : (0 : ℂ) ∉ S)
    {L : ℂ → ℂ} {a : ℂ → ℝ} (hd : DifferentiableOn ℂ L H)
    (hi : InjOn (fun z => Complex.exp (L z)) H)
    (hmaps : MapsTo (fun z => Complex.exp (L z)) H S) (ha : ArgLift L a) {u : ℝ} (hu : 0 < u) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z ∈ halfDisk u,
      |m (Complex.exp (L z))| ≤ K * (1 + ell z) ∧ |(L z).re| ≤ K * (1 + ell z) ∧
      |(L z).im| ≤ K * (1 + ell z) ∧ |a z| ≤ K * (1 + ell z) := by
  obtain ⟨K, hK, h⟩ := chart_growth hd hi ha hu
  obtain ⟨C, hC, hg⟩ := hm
  set M : ℝ := 2 + 2 * K + 2 * Real.log 4 with hM
  have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM0 : 0 ≤ M := by positivity
  refine ⟨K + C * (2 + M / Real.log 2), by positivity, fun z hz => ?_⟩
  obtain ⟨hre, him, hder, harg⟩ := h z hz
  have hzH : z ∈ H := hz.1
  have hy : 0 < z.im := hz.1
  have hl : 0 ≤ ell z := ell_nonneg z
  have hbig : K * (1 + ell z) ≤ (K + C * (2 + M / Real.log 2)) * (1 + ell z) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by linarith)
  refine ⟨?_, hre.trans hbig, him.trans hbig, harg.trans hbig⟩
  set T : ℝ := ell z + 2 * (K * (1 + ell z)) + 2 * Real.log 4 + 1 with hT
  set n : ℕ := ⌈T / Real.log 2⌉₊ with hn
  have hT0 : 0 ≤ T := by
    have : 0 ≤ K * (1 + ell z) := mul_nonneg hK (by linarith)
    linarith
  have h2n : Real.exp T ≤ (2:ℝ) ^ n := by
    have h1 : T ≤ n * Real.log 2 := (div_le_iff₀ hlog2).1 (Nat.le_ceil _)
    calc Real.exp T ≤ Real.exp (n * Real.log 2) := Real.exp_le_exp.2 h1
      _ = (2:ℝ) ^ n := by rw [Real.exp_nat_mul, Real.exp_log two_pos]
  set g : ℂ → ℂ := fun z => Complex.exp (L z) with hgdef
  have hmemS : g z ∈ S := hmaps hzH
  have hnorm : ‖g z‖ ≤ (2:ℝ) ^ n := by
    refine le_trans ?_ h2n
    rw [hgdef]
    dsimp only
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have := (abs_le.1 hre).2
    linarith
  have hclear : 4 / (2:ℝ) ^ n < infDist (g z) Sᶜ := by
    have hLd : HasDerivAt L (deriv L z) z :=
      (hd.differentiableAt (isOpen_H'.mem_nhds hzH)).hasDerivAt
    have hg1 : deriv g z = g z * deriv L z := hLd.cexp.deriv
    have hr : z.im * ‖deriv g z‖ / 4 ≤ infDist (g z) Sᶜ := by
      refine (le_infDist ⟨0, hS⟩).2 fun w hw => ?_
      by_contra hlt
      rw [not_le, dist_comm] at hlt
      obtain ⟨x, hx, hxw⟩ := quarter_H (g := g) hd.cexp hi hzH (mem_ball.2 hlt)
      exact hw (hxw ▸ hmaps (ball_im_subset_H hx))
    refine lt_of_lt_of_le ?_ hr
    have hL0 : 0 < ‖deriv L z‖ := norm_pos_iff.2 (log_bounds hd hi hzH).1
    have hval : z.im * ‖deriv g z‖ / 4 =
        Real.exp (Real.log z.im + (L z).re + Real.log ‖deriv L z‖ - Real.log 4) := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hy, Real.exp_log hL0,
        Real.exp_log (by norm_num : (0:ℝ) < 4), hg1, norm_mul, hgdef]
      dsimp only
      rw [Complex.norm_exp]
      ring
    have h4n : 4 / (2:ℝ) ^ n ≤ Real.exp (Real.log 4 - T) := by
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0:ℝ) < 4)]
      exact div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos _) h2n
    rw [hval]
    refine lt_of_le_of_lt h4n (Real.exp_lt_exp.2 ?_)
    have h1 : -ell z ≤ Real.log z.im := neg_le.1 (le_max_right _ _)
    have h2 := (abs_le.1 hre).1
    have h3 := (abs_le.1 hder).1
    linarith
  have hmz := hg n (g z) hmemS hnorm hclear
  refine hmz.trans ?_
  have hnle : (n : ℝ) ≤ T / Real.log 2 + 1 :=
    (Nat.ceil_lt_add_one (div_nonneg hT0 hlog2.le)).le
  have hTM : T ≤ M * (1 + ell z) := by
    have h1 : 0 ≤ (1 + 2 * Real.log 4) * ell z := mul_nonneg (by linarith) hl
    rw [hT, hM]
    nlinarith
  have hdiv : T / Real.log 2 ≤ M / Real.log 2 * (1 + ell z) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hTM hlog2.le
  have h5 : 1 + (n:ℝ) ≤ (2 + M / Real.log 2) * (1 + ell z) := by
    nlinarith
  calc C * (1 + (n:ℝ)) ≤ C * ((2 + M / Real.log 2) * (1 + ell z)) :=
        mul_le_mul_of_nonneg_left h5 hC.le
    _ = C * (2 + M / Real.log 2) * (1 + ell z) := by ring
    _ ≤ (K + C * (2 + M / Real.log 2)) * (1 + ell z) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) (by linarith)

/-- The argument of a lens is a continuous argument of the derivative of its lift. -/
lemma lens_argLift (l : Lens) (hturn : PairLift (closure H \ {0}) l.liftMap l.turn)
    (hd : DifferentiableOn ℂ l.liftMap H) (h0 : ∀ z ∈ H, deriv l.liftMap z ≠ 0) :
    ArgLift l.liftMap l.argument := by
  set L := l.liftMap with hL
  have hHU : (H : Set ℂ) ⊆ closure H \ {0} := fun z hz =>
    ⟨subset_closure hz, fun h => by
      have : z = 0 := h
      have hz' : 0 < z.im := hz
      rw [this] at hz'
      simp at hz'⟩
  have key : ∀ z0 ∈ H, ContinuousAt l.argument z0 ∧
      Complex.exp (l.argument z0 * I) = deriv L z0 / ‖deriv L z0‖ := by
    intro z0 hz0
    set d0 := deriv L z0 with hd0
    have hd00 : d0 ≠ 0 := h0 z0 hz0
    have hstrict : HasStrictDerivAt L d0 z0 :=
      (hd.analyticAt (isOpen_H'.mem_nhds hz0)).hasStrictDerivAt
    set q : ℂ × ℂ → ℂ := fun p => (L p.2 - L p.1) / (p.2 - p.1) with hq
    have hnear : ∀ᶠ p in 𝓝 (z0, z0), p.1 ≠ p.2 → ‖q p / d0 - 1‖ < 1 / 2 := by
      have h := hstrict.hasStrictFDerivAt.isLittleO.def
        (show (0:ℝ) < ‖d0‖ / 4 by have := norm_pos_iff.2 hd00; positivity)
      filter_upwards [h] with p hp hne
      have hsub : p.1 - p.2 ≠ 0 := sub_ne_zero.2 hne
      have e : q p / d0 - 1 = (L p.1 - L p.2 - (p.1 - p.2) * d0) / ((p.1 - p.2) * d0) := by
        have hsub' : p.2 - p.1 ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
        rw [hq]
        dsimp only
        field_simp
        ring
      have hp' : ‖L p.1 - L p.2 - (p.1 - p.2) * d0‖ ≤ ‖d0‖ / 4 * ‖p.1 - p.2‖ := by
        simpa [mul_comm, smul_eq_mul] using hp
      have hpos : 0 < ‖p.1 - p.2‖ * ‖d0‖ :=
        mul_pos (norm_pos_iff.2 hsub) (norm_pos_iff.2 hd00)
      rw [e, norm_div, norm_mul, div_lt_iff₀ hpos]
      nlinarith
    obtain ⟨ρ, hρ, hρs⟩ : ∃ ρ > 0, ball z0 ρ ⊆ H ∧
        ∀ z ∈ ball z0 ρ, ∀ w ∈ ball z0 ρ, z ≠ w → ‖q (z, w) / d0 - 1‖ < 1 / 2 := by
      obtain ⟨r1, hr1, h1⟩ := Metric.isOpen_iff.1 isOpen_H' z0 hz0
      obtain ⟨r2, hr2, h2⟩ := Metric.eventually_nhds_iff.1 hnear
      refine ⟨min r1 r2, lt_min hr1 hr2, (ball_subset_ball (min_le_left _ _)).trans h1,
        fun z hz w hw hne => h2 (y := (z, w)) ?_ hne⟩
      rw [Prod.dist_eq]
      exact max_lt (hz.trans_le (min_le_right _ _)) (hw.trans_le (min_le_right _ _))
    have hslit : ∀ x : ℂ, ‖x - 1‖ ≤ 1 / 2 → x ∈ slitPlane := by
      intro x hx
      refine Or.inl ?_
      have h1 := (abs_re_le_norm (x - 1)).trans hx
      rw [sub_re, one_re] at h1
      have := (abs_le.1 h1).1
      linarith
    set θ : ℂ → ℂ → ℝ := fun z w => l.turn z w - Complex.arg (q (z, w) / d0) with hθ
    -- the values of θ lie in one coset of the full turns
    have hθexp : ∀ z ∈ ball z0 ρ, ∀ w ∈ ball z0 ρ, z ≠ w →
        Complex.exp (θ z w * I) = d0 / ‖d0‖ := by
      intro z hz w hw hne
      obtain ⟨⟨hq0, hqe⟩, _⟩ := hturn.2 z (hHU (hρs.1 hz)) w (hHU (hρs.1 hw)) hne
      change q (z, w) ≠ 0 at hq0
      change q (z, w) = (‖q (z, w)‖ : ℂ) * Complex.exp (l.turn z w * I) at hqe
      have hn : (‖q (z, w)‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hq0)
      have h1 : Complex.exp (l.turn z w * I) = q (z, w) / ‖q (z, w)‖ := by
        rw [eq_div_iff hn, mul_comm]
        exact hqe.symm
      have h2 : Complex.exp (Complex.arg (q (z, w) / d0) * I) =
          (q (z, w) / d0) / ‖q (z, w) / d0‖ := by
        rw [← Complex.log_im]
        exact exp_im_log (div_ne_zero hq0 hd00)
      have hu := unit_div hq0 hd00
      have hx : (q (z, w) / d0) / (‖q (z, w) / d0‖ : ℂ) ≠ 0 :=
        div_ne_zero (div_ne_zero hq0 hd00)
          (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (div_ne_zero hq0 hd00)))
      rw [hθ]
      dsimp only
      rw [ofReal_sub, sub_mul, Complex.exp_sub, h1, h2, ← hu, mul_div_cancel_right₀ _ hx]
    have hθc : ∀ z ∈ ball z0 ρ, ∀ w ∈ ball z0 ρ, z ≠ w →
        ContinuousAt (Function.uncurry θ) (z, w) := by
      intro z hz w hw hne
      have hopen : IsOpen {p : ℂ × ℂ | p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ p.2} :=
        (isOpen_H'.preimage continuous_fst).inter
          ((isOpen_H'.preimage continuous_snd).inter
            (isClosed_eq continuous_fst continuous_snd).isOpen_compl)
      have ht : ContinuousAt (Function.uncurry l.turn) (z, w) :=
        (hturn.1.mono fun p hp => ⟨hHU hp.1, hHU hp.2.1, hp.2.2⟩).continuousAt
          (hopen.mem_nhds ⟨hρs.1 hz, hρs.1 hw, hne⟩)
      have hLc : ∀ x ∈ H, ContinuousAt L x := fun x hx =>
        hd.continuousOn.continuousAt (isOpen_H'.mem_nhds hx)
      have h1 : ContinuousAt (fun p : ℂ × ℂ => L p.1) (z, w) :=
        ContinuousAt.comp (f := Prod.fst) (x := (z, w)) (hLc z (hρs.1 hz))
          continuous_fst.continuousAt
      have h2 : ContinuousAt (fun p : ℂ × ℂ => L p.2) (z, w) :=
        ContinuousAt.comp (f := Prod.snd) (x := (z, w)) (hLc w (hρs.1 hw))
          continuous_snd.continuousAt
      have hqc : ContinuousAt (fun p => q p / d0) (z, w) :=
        ((h2.sub h1).div (continuous_snd.sub continuous_fst).continuousAt
          (sub_ne_zero.2 hne.symm)).div_const _
      exact ht.sub (ContinuousAt.comp (f := fun p => q p / d0) (x := (z, w))
        (continuousAt_arg (hslit _ (hρs.2 z hz w hw hne).le)) hqc)
    have hdisc : ∀ x y : ℝ, Complex.exp (x * I) = d0 / ‖d0‖ → Complex.exp (y * I) = d0 / ‖d0‖ →
        |x - y| < 2 * π → x = y := by
      intro x y hx hy hxy
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (hx.trans hy.symm)
      have hn' : x - y = n * (2 * π) := by
        have := congrArg Complex.im hn
        simp at this
        linarith
      rw [hn', abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π)] at hxy
      have h2 : |(n : ℝ)| < 1 :=
        (mul_lt_iff_lt_one_left (by positivity : (0:ℝ) < 2 * π)).1 hxy
      have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
      rw [hn0, Int.cast_zero, zero_mul, sub_eq_zero] at hn'
      exact hn'
    -- for a fixed first point θ does not depend on the second one nearby
    have hconst : ∀ z ∈ ball z0 ρ, ∀ r : ℝ, ball z r ⊆ ball z0 ρ →
        ∀ w1 ∈ ball z r, w1 ≠ z → ∀ w2 ∈ ball z r, w2 ≠ z → θ z w1 = θ z w2 := by
      intro z hz r hr w1 hw1 hne1 w2 hw2 hne2
      have hpre : IsPreconnected (ball z r \ {z}) := by
        have himg : ball z r \ {z} =
            (fun p : ℝ × ℂ => z + p.1 * p.2) '' (Ioo 0 r ×ˢ sphere (0:ℂ) 1) := by
          ext w
          constructor
          · rintro ⟨hw, hne⟩
            have hn : 0 < ‖w - z‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
            have hnc : (‖w - z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hn.ne'
            refine ⟨(‖w - z‖, (w - z) / ‖w - z‖), ⟨⟨hn, ?_⟩, ?_⟩, ?_⟩
            · rwa [mem_ball, dist_eq_norm] at hw
            · simp [norm_div, hn.ne']
            · change z + (‖w - z‖ : ℂ) * ((w - z) / ‖w - z‖) = w
              rw [mul_div_cancel₀ _ hnc]
              ring
          · rintro ⟨⟨t, e⟩, ⟨ht, he⟩, rfl⟩
            have he' : ‖e‖ = 1 := mem_sphere_zero_iff_norm.1 he
            have hn : ‖(t : ℂ) * e‖ = t := by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1, he', mul_one]
            refine ⟨?_, fun h => ?_⟩
            · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
              exact ht.2
            · have h' : (t : ℂ) * e = 0 := add_eq_left.1 h
              rw [h', norm_zero] at hn
              exact ht.1.ne hn
        rw [himg]
        refine (isPreconnected_Ioo.prod (isPreconnected_sphere ?_ 0 1)).image _ ?_
        · rw [Complex.rank_real_complex]; norm_num
        · exact (continuous_const.add
            ((continuous_ofReal.comp continuous_fst).mul continuous_snd)).continuousOn
      have hc : ContinuousOn (θ z) (ball z r \ {z}) := fun w hw => by
        have h := ContinuousAt.comp (f := fun w => (z, w)) (x := w)
          (hθc z hz w (hr hw.1) (Ne.symm hw.2))
          (continuous_const.prodMk continuous_id).continuousAt
        exact h.continuousWithinAt
      have hloc : IsLocallyConstant ((ball z r \ {z}).restrict (θ z)) := by
        rw [IsLocallyConstant.iff_eventually_eq]
        intro x
        have hcx : ContinuousAt ((ball z r \ {z}).restrict (θ z)) x :=
          (continuousOn_iff_continuous_restrict.1 hc).continuousAt
        have hb := hcx.tendsto (ball_mem_nhds _ (show (0:ℝ) < 2 * π by positivity))
        filter_upwards [hb] with y hy
        refine hdisc _ _ (hθexp z hz _ (hr y.2.1) (Ne.symm y.2.2))
          (hθexp z hz _ (hr x.2.1) (Ne.symm x.2.2)) ?_
        rw [mem_preimage, mem_ball, Real.dist_eq] at hy
        exact hy
      have : PreconnectedSpace (ball z r \ {z} : Set ℂ) :=
        isPreconnected_iff_preconnectedSpace.1 hpre
      exact hloc.apply_eq_of_preconnectedSpace ⟨w1, hw1, hne1⟩ ⟨w2, hw2, hne2⟩
    set w1 : ℂ := z0 + (ρ / 2 : ℝ) with hw1
    have hw1d : dist w1 z0 = ρ / 2 := by
      rw [hw1, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
    have hw1b : w1 ∈ ball z0 ρ := mem_ball.2 (by rw [hw1d]; linarith)
    have hrep : ∀ z ∈ ball z0 (ρ / 4),
        l.argument z = θ z w1 + Complex.arg (deriv L z / d0) := by
      intro z hz
      rw [mem_ball] at hz
      have hzb : z ∈ ball z0 ρ := mem_ball.2 (by linarith)
      have hzH : z ∈ H := hρs.1 hzb
      set r := ρ - dist z z0 with hr
      have hr0 : 0 < r := by rw [hr]; linarith
      have hsub : ball z r ⊆ ball z0 ρ := fun w hw => by
        rw [mem_ball] at hw ⊢
        have := dist_triangle w z z0
        linarith
      have hw1r : w1 ∈ ball z r := by
        rw [mem_ball]
        have := dist_triangle w1 z0 z
        rw [dist_comm z0 z] at this
        linarith
      have hw1z : w1 ≠ z := fun h => by
        rw [← h, hw1d] at hz
        linarith
      have hsl : Tendsto (fun w => q (z, w) / d0) (𝓝[≠] z) (𝓝 (deriv L z / d0)) := by
        have h := (hd.differentiableAt (isOpen_H'.mem_nhds hzH)).hasDerivAt
        have h' := hasDerivAt_iff_tendsto_slope.1 h
        refine (h'.div_const d0).congr fun w => ?_
        rw [slope_def_field]
      have hlim : ‖deriv L z / d0 - 1‖ ≤ 1 / 2 := by
        refine le_of_tendsto (hsl.sub_const 1).norm ?_
        filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds z hr0), self_mem_nhdsWithin] with w hw hne
        exact (hρs.2 z hzb w (hsub hw) (Ne.symm hne)).le
      have ht : Tendsto (l.turn z) (𝓝[≠] z) (𝓝 (θ z w1 + Complex.arg (deriv L z / d0))) := by
        have h := ((continuousAt_arg (hslit _ hlim)).tendsto.comp hsl).const_add (θ z w1)
        refine h.congr' ?_
        filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds z hr0), self_mem_nhdsWithin] with w hw hne
        have h1 := hconst z hzb r hsub w1 hw1r hw1z w hw hne
        rw [h1]
        simp only [hθ, Function.comp_apply, sub_add_cancel]
      exact ht.limUnder_eq
    have hz0b : z0 ∈ ball z0 (ρ / 4) := mem_ball_self (by positivity)
    have hz0w1 : z0 ≠ w1 := fun h => by
      rw [← h, dist_self] at hw1d
      linarith
    constructor
    · have h1 : ContinuousAt (fun z => θ z w1) z0 :=
        ContinuousAt.comp (f := fun z => (z, w1)) (x := z0)
          (hθc z0 (mem_ball_self hρ) w1 hw1b hz0w1)
          (continuous_id.prodMk continuous_const).continuousAt
      have h2 : ContinuousAt (fun z => Complex.arg (deriv L z / d0)) z0 := by
        have h3 : ContinuousAt (fun z => deriv L z / d0) z0 :=
          ((hd.analyticAt (isOpen_H'.mem_nhds hz0)).deriv.continuousAt).div_const _
        refine ContinuousAt.comp (f := fun z => deriv L z / d0) (x := z0)
          (continuousAt_arg ?_) h3
        rw [← hd0, div_self hd00]
        exact one_mem_slitPlane
      refine (h1.add h2).congr ?_
      filter_upwards [ball_mem_nhds z0 (show 0 < ρ / 4 by positivity)] with z hz
      exact (hrep z hz).symm
    · rw [hrep z0 hz0b, ofReal_add, add_mul, Complex.exp_add,
        hθexp z0 (mem_ball_self hρ) w1 hw1b hz0w1, ← hd0, div_self hd00, Complex.arg_one]
      simp
  exact ⟨fun z hz => (key z hz).1.continuousWithinAt, fun z hz => (key z hz).2⟩

theorem removeEnds {p : Seed} {u v : ℝ} {a : Ray} {m : ℂ → ℝ} (hp : p.good) (hk : p.q < 4)
    (hr : RoomData p u v a) (hm : Harmonic (Slit p u a) m)
    (hs : Survives p u a m) (hb : Growth (Slit p u a) m) :
    ∀ l : Lens, l.based p u a → EqOn (Pulled p v l m) (coneHeights p ((v-u)*p.σ)).mean H := by
  intro l hl
  obtain ⟨hopen, hbij, hrest⟩ := hr
  have hbdry := (hrest l hl).2 m hm hs
  obtain ⟨⟨hvalid, hcomp, _⟩, _⟩ := hl
  obtain ⟨huni, _, _, _, hturn⟩ := hvalid
  set L := l.liftMap with hL
  set S := Slit p u a with hS
  set G := (sheets p u a 0).gapRegion (sheets p u a 1) with hG
  have hsub : points l.dom ⊆ G := by
    obtain ⟨z, _, hz⟩ := hcomp
    rw [hz]
    exact connectedComponentIn_subset _ _
  have hdiff : DifferentiableOn ℂ L H := fun z hz =>
    (huni.2.2.2.2 z ⟨z, hz, rfl⟩ (OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hmapsP : ∀ z ∈ H, L z ∈ points l.dom := by
    intro z hz
    obtain ⟨w, hw, h⟩ := huni.2.2.1.mapsTo ⟨z, hz, rfl⟩
    have h' : w = L z := OnePoint.coe_injective h
    exact h' ▸ hw
  have hinjL : InjOn L H := by
    intro z hz w hw h
    have h' := huni.2.2.1.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ (congrArg (fun x => pt x) h)
    exact OnePoint.coe_injective h'
  have hinj : InjOn (fun z => Complex.exp (L z)) H := fun z hz w hw h =>
    hinjL hz hw (hbij.injOn (hsub (hmapsP z hz)) (hsub (hmapsP w hw)) h)
  have hmaps : MapsTo (fun z => Complex.exp (L z)) H S := fun z hz =>
    hbij.mapsTo (hsub (hmapsP z hz))
  have h0S : (0 : ℂ) ∉ S := fun h => h (mem_insert _ _)
  have h0 : ∀ z ∈ H, deriv L z ≠ 0 := fun z hz => (log_bounds hdiff hinj hz).1
  have hA : ArgLift L l.argument := lens_argLift l hturn hdiff h0
  set d := (v-u)*p.σ with hdd
  set b := coneHeights p d with hbdef
  have hbv : b.valid := by
    intro y hy
    have hy0 : y ≠ 0 := by simpa [hbdef, coneHeights] using hy
    rcases lt_or_gt_of_ne hy0 with h | h
    · filter_upwards [eventually_lt_nhds h] with x hx
      simp [hbdef, coneHeights, hx, h]
    · filter_upwards [eventually_gt_nhds h] with x hx
      simp [hbdef, coneHeights, not_lt.2 hx.le, not_lt.2 h.le]
  have hmean := IGBlueprint.Lib.N42_1WordField.steps_mean_spec hbv
  set f : ℂ → ℝ := fun z => Pulled p v l m z - b.mean z with hf
  have hPh : InnerProductSpace.HarmonicOnNhd (Pulled p v l m) H := by
    intro z hz
    have hLa : AnalyticAt ℂ L z := hdiff.analyticAt (isOpen_H'.mem_nhds hz)
    have h1 : InnerProductSpace.HarmonicAt (fun z => m (Complex.exp (L z))) z :=
      LQGMetric.harmonicOnNhd_comp_holo hopen isOpen_H' hm hdiff.cexp hmaps z hz
    have h2 : InnerProductSpace.HarmonicAt l.argument z := by
      have h3 : AnalyticAt ℂ (fun w => Complex.log (deriv L w / deriv L z)) z :=
        (hLa.deriv.div_const (c := deriv L z)).clog
          (by rw [div_self (h0 z hz)]; exact one_mem_slitPlane)
      have h4 := (InnerProductSpace.harmonicAt_const (x := z) (l.argument z)).add h3.harmonicAt_im
      exact (InnerProductSpace.harmonicAt_congr_nhds
        (hA.local_eq hdiff h0 hz)).2 h4
    have h := ((((h1.add (InnerProductSpace.harmonicAt_const (x := z) (v * p.σ))).sub
      (hLa.harmonicAt_im.const_smul (c := p.A + p.σ))).sub
      (hLa.harmonicAt_re.const_smul (c := p.b))).sub (h2.const_smul (c := p.σ)))
    exact h
  have hfh : InnerProductSpace.HarmonicOnNhd f H := fun z hz => (hPh z hz).sub (hmean.1 z hz)
  have hf0 : ∀ x : ℝ, x ≠ 0 → Tendsto f (𝓝[H] (x : ℂ)) (𝓝 0) := by
    intro x hx
    have h1 := hmean.2.2 x (by simpa [hbdef, coneHeights] using hx)
    have h2 := (hbdry x hx).sub h1
    rwa [sub_self] at h2
  -- the chart at infinity
  set ι : ℂ → ℂ := fun z => -z⁻¹ with hι
  have hne : ∀ z ∈ H, z ≠ 0 := fun z hz h => by
    have hz' : 0 < z.im := hz
    rw [h] at hz'
    simp at hz'
  have hιH : MapsTo ι H H := by
    intro z hz
    have hz' : 0 < z.im := hz
    show 0 < (-z⁻¹).im
    rw [neg_im, inv_im, neg_div, neg_neg]
    exact div_pos hz' (normSq_pos.2 (hne z hz))
  have hιι : ∀ z, ι (ι z) = z := fun z => by simp [hι, inv_neg]
  have hιd : ∀ z ∈ H, HasDerivAt ι ((z ^ 2)⁻¹) z := fun z hz => by
    have := (hasDerivAt_inv (hne z hz)).neg
    rwa [neg_neg] at this
  have hιD : DifferentiableOn ℂ ι H := fun z hz => (hιd z hz).differentiableAt.differentiableWithinAt
  set L' : ℂ → ℂ := fun z => L (ι z) with hL'
  set a' : ℂ → ℝ := fun z => l.argument (ι z) - 2 * Complex.arg z with ha'
  have hdiff' : DifferentiableOn ℂ L' H := hdiff.comp hιD hιH
  have hinj' : InjOn (fun z => Complex.exp (L' z)) H := by
    intro z hz w hw h
    have h' := hinj (hιH hz) (hιH hw) h
    rw [← hιι z, ← hιι w, h']
  have hmaps' : MapsTo (fun z => Complex.exp (L' z)) H S := fun z hz => hmaps (hιH hz)
  have hA' : ArgLift L' a' := by
    refine ⟨?_, fun z hz => ?_⟩
    · refine (hA.1.comp hιD.continuousOn hιH).sub (continuousOn_const.mul fun z hz => ?_)
      exact (continuousAt_arg (Or.inr (ne_of_gt hz))).continuousWithinAt
    · have hz0 := hne z hz
      have hder : deriv L' z = deriv L (ι z) * (z ^ 2)⁻¹ :=
        ((hdiff.differentiableAt (isOpen_H'.mem_nhds (hιH hz))).hasDerivAt.comp z
          (hιd z hz)).deriv
      have hn : (‖z‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz0)
      have harg : Complex.exp (Complex.arg z * I) = z / ‖z‖ := by
        rw [← Complex.log_im]
        exact exp_im_log hz0
      have h1 : Complex.exp (a' z * I) =
          Complex.exp (l.argument (ι z) * I) / Complex.exp (Complex.arg z * I) ^ 2 := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_sub, ha']
        congr 1
        push_cast
        ring
      have hd1 : (‖deriv L (ι z)‖ : ℂ) ≠ 0 :=
        ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h0 _ (hιH hz)))
      rw [h1, hA.2 _ (hιH hz), harg, hder, norm_mul, norm_inv, norm_pow, ofReal_mul,
        ofReal_inv, ofReal_pow]
      field_simp
  -- bounds in both charts
  obtain ⟨M, hM⟩ := hmean.2.1
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM I (show 0 < I.im by simp))
  have hchart : ∀ (Λ : ℂ → ℂ) (α : ℂ → ℝ), DifferentiableOn ℂ Λ H →
      InjOn (fun z => Complex.exp (Λ z)) H → MapsTo (fun z => Complex.exp (Λ z)) H S →
      ArgLift Λ α → ∀ (F : ℂ → ℝ) (E : ℝ), 0 ≤ E →
      (∀ z ∈ H, |F z| ≤ |m (Complex.exp (Λ z))| + |(p.A + p.σ)| * |(Λ z).im| +
        |p.b| * |(Λ z).re| + |p.σ| * |α z| + E) → chartBound F 1 := by
    intro Λ α h1 h2 h3 h4 F E hE hF w hw
    obtain ⟨K, hK, h⟩ := mean_growth hb h0S h1 h2 h3 h4 hw.1
    refine ⟨K + |p.A + p.σ| * K + |p.b| * K + |p.σ| * K + E + 1, by positivity, fun z hz => ?_⟩
    obtain ⟨k1, k2, k3, k4⟩ := h z hz
    have hl : 0 ≤ ell z := ell_nonneg z
    change |F z| ≤ _ * (1 + ell z)
    have e1 := mul_le_mul_of_nonneg_left k3 (abs_nonneg (p.A + p.σ))
    have e2 := mul_le_mul_of_nonneg_left k2 (abs_nonneg p.b)
    have e3 := mul_le_mul_of_nonneg_left k4 (abs_nonneg p.σ)
    have e4 : 0 ≤ E * ell z := mul_nonneg hE hl
    refine (hF z hz.1).trans ?_
    nlinarith
  have hPb : ∀ z, |Pulled p v l m z - b.mean z| ≤ |m (Complex.exp (L z))| +
      |v * p.σ| + |p.A + p.σ| * |(L z).im| + |p.b| * |(L z).re| + |p.σ| * |l.argument z| +
      |b.mean z| := by
    intro z
    change |m (Complex.exp (L z)) + v * p.σ - (p.A + p.σ) * (L z).im - p.b * (L z).re -
      p.σ * l.argument z - b.mean z| ≤ _
    rw [← abs_mul, ← abs_mul, ← abs_mul]
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    exact abs_add_le _ _
  have hchart0 : chartBound f 1 := by
    refine hchart L l.argument hdiff hinj hmaps hA f (|v * p.σ| + M) (by positivity)
      fun z hz => ?_
    have h1 := hPb z
    have h2 := hM z hz
    change |Pulled p v l m z - b.mean z| ≤ _
    linarith
  have hchart1 : chartBound (fun z => f (ι z)) 1 := by
    refine hchart L' a' hdiff' hinj' hmaps' hA' _ (|v * p.σ| + M + |p.σ| * (2 * π))
      (by positivity) fun z hz => ?_
    have h1 := hPb (ι z)
    have h2 := hM (ι z) (hιH hz)
    have h3 : |l.argument (ι z)| ≤ |a' z| + 2 * π := by
      have h4 : l.argument (ι z) = a' z + 2 * Complex.arg z := by simp [ha']
      rw [h4]
      refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
      rw [abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left (Complex.abs_arg_le_pi z) two_pos.le
    have h5 := mul_le_mul_of_nonneg_left h3 (abs_nonneg p.σ)
    change |Pulled p v l m (ι z) - b.mean (ι z)| ≤ |m (Complex.exp (L (ι z)))| +
      |p.A + p.σ| * |(L (ι z)).im| + |p.b| * |(L (ι z)).re| + |p.σ| * |a' z| + _
    rw [mul_add] at h5
    linarith
  have hhd : (halfDisk 1 : Set ℂ) ⊆ H := fun z hz => hz.1
  have hat0 : Tendsto f (𝓝[H] ((0:ℝ) : ℂ)) (𝓝 0) :=
    (IGBlueprint.n26_2.2 1 one_pos f (fun z hz => hfh z (hhd hz)) hchart0 0
      (by norm_num) (fun x _ hx => hf0 x hx)).1
  have hinf : Tendsto (fun z => f (ι z)) (𝓝[H] ((0:ℝ) : ℂ)) (𝓝 0) := by
    have hh : InnerProductSpace.HarmonicOnNhd (f ∘ ι) H :=
      LQGMetric.harmonicOnNhd_comp_holo isOpen_H' isOpen_H' hfh hιD hιH
    refine (IGBlueprint.n26_2.2 1 one_pos (fun z => f (ι z)) (fun z hz => hh z (hhd hz)) hchart1 0
      (by norm_num) (fun x _ hx => ?_)).1
    have hx' : (-x⁻¹ : ℝ) ≠ 0 := neg_ne_zero.2 (inv_ne_zero hx)
    have htι : Tendsto ι (𝓝[H] (x : ℂ)) (𝓝[H] ((-x⁻¹ : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hc : ContinuousAt ι (x : ℂ) := (continuousAt_inv₀ (ofReal_ne_zero.2 hx)).neg
        have he : ι (x : ℂ) = ((-x⁻¹ : ℝ) : ℂ) := by simp [hι]
        exact he ▸ hc.continuousWithinAt.tendsto
      · exact eventually_mem_nhdsWithin.mono fun z hz => hιH hz
    exact (hf0 _ hx').comp htι
  have hall : ∀ x : ℝ, Tendsto f (𝓝[H] (x : ℂ)) (𝓝 0) := fun x => by
    rcases eq_or_ne x 0 with h | h
    · rw [h]; exact hat0
    · exact hf0 x h
  have hbounded : ∃ C : ℝ, ∀ z ∈ H, |f z| ≤ C := by
    obtain ⟨ε, hε, hεf⟩ := Metric.tendsto_nhdsWithin_nhds.1 hinf 1 one_pos
    set K : Set ℂ := closedBall 0 (1 / ε) ∩ {z | 0 ≤ z.im} with hK
    have hKc : IsCompact K :=
      (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_im)
    have hKb : ∃ B : ℝ, ∀ z ∈ K, z ∈ H → |f z| ≤ B := by
      refine hKc.induction_on (p := fun s => ∃ B : ℝ, ∀ z ∈ s, z ∈ H → |f z| ≤ B)
        ⟨0, by simp⟩ (fun s t hst ⟨B, hB⟩ => ⟨B, fun z hz => hB z (hst hz)⟩)
        (fun s t ⟨B, hB⟩ ⟨B', hB'⟩ => ⟨max B B', fun z hz hzH => ?_⟩) (fun w hw => ?_)
      · rcases hz with hz | hz
        · exact (hB z hz hzH).trans (le_max_left _ _)
        · exact (hB' z hz hzH).trans (le_max_right _ _)
      · rcases (show (0:ℝ) ≤ w.im from hw.2).lt_or_eq with h | h
        · have hc : ContinuousAt f w := (hfh w h).1.continuousAt
          have he : ∀ᶠ z in 𝓝 w, |f z| < |f w| + 1 :=
            hc.abs.tendsto.eventually_lt_const (lt_add_one _)
          exact ⟨{z | |f z| < |f w| + 1}, nhdsWithin_le_nhds he, |f w| + 1,
            fun z hz _ => le_of_lt hz⟩
        · have hwr : (w.re : ℂ) = w := by
            apply Complex.ext
            · simp
            · simp [← h]
          have ht := hall w.re
          rw [hwr] at ht
          have he : ∀ᶠ z in 𝓝[H] w, |f z| < 1 := by
            have h1 := ht.abs
            rw [abs_zero] at h1
            exact h1.eventually_lt_const one_pos
          rw [eventually_nhdsWithin_iff] at he
          exact ⟨{z | z ∈ H → |f z| < 1}, nhdsWithin_le_nhds he, 1,
            fun z hz hzH => le_of_lt (hz hzH)⟩
    obtain ⟨B, hB⟩ := hKb
    refine ⟨max B 1, fun z hz => ?_⟩
    by_cases hzK : ‖z‖ ≤ 1 / ε
    · exact (hB z ⟨mem_closedBall_zero_iff.2 hzK, show (0:ℝ) ≤ z.im from le_of_lt hz⟩ hz).trans (le_max_left _ _)
    · rw [not_le] at hzK
      have hz0 : 0 < ‖z‖ := norm_pos_iff.2 (hne z hz)
      have hsmall : dist (ι z) ((0:ℝ) : ℂ) < ε := by
        rw [ofReal_zero, dist_zero_right, hι]
        dsimp only
        rw [norm_neg, norm_inv]
        rw [div_lt_iff₀ hε] at hzK
        rw [inv_lt_iff_one_lt_mul₀ hz0, mul_comm]
        exact hzK
      have := hεf (hιH hz) hsmall
      rw [hιι, Real.dist_eq, sub_zero] at this
      exact this.le.trans (le_max_right _ _)
  have hzero : InteractingSLE.IsPiecewiseConstantBoundaryData (fun _ => (0:ℝ)) ∅ :=
    fun _ _ => Eventually.of_forall fun _ => rfl
  obtain ⟨U, _, huniq⟩ :=
    InteractingSLE.PiecewiseConstant.existsUnique_isBoundedHarmonicExtension hzero
  have h1 := huniq f ⟨hfh, hbounded, fun x _ => hall x⟩
  have h2 := huniq (fun _ => 0) ⟨fun z _ => InnerProductSpace.harmonicAt_const (x := z) (0:ℝ),
    ⟨0, fun _ _ => by simp⟩, fun _ _ => tendsto_const_nhds⟩
  intro z hz
  have h3 : f z = 0 := (h1 hz).trans (h2 hz).symm
  exact sub_eq_zero.1 h3

end IGBlueprint.Lib.N29_7
