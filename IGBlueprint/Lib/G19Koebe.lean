import IGBlueprint.Lib.KoebeScaling
import QuantumZipper.Proofs.Complex.KoebeDistortion
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N29_7Defs

/-!
# Complete lines, bounded components: a power bound for the mean minus `σ arg f'`

For a conformal map `f` of the half plane onto a bounded domain, a field with logarithmic growth
composed with `f`, minus `σ` times a continuous argument of `f'`, is at most a power
`(Im w / (1 + |w|²))^(-1/2)`.  This is the a priori bound needed by `bdd_of_boundary`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex

namespace IGBlueprint.Lib.G19

open IGBlueprint QuantumZipper.CA.Koebe

/-- The universal bound of `Im w |f''/f'|`. -/
def koebeSlope : ℝ := 16 * koebeGrowthConst

theorem koebeSlope_nonneg : 0 ≤ koebeSlope := by
  have : (1 : ℝ) ≤ Real.exp 144 := Real.one_le_exp (by norm_num)
  unfold koebeSlope koebeGrowthConst; linarith

theorem ball_im_subset_H {w : ℂ} : ball w w.im ⊆ IGBlueprint.H := by
  intro z hz
  have h1 := abs_im_le_norm (z - w)
  have h2 : ‖z - w‖ < w.im := by rwa [mem_ball, dist_eq_norm] at hz
  rw [sub_im] at h1
  show 0 < z.im
  linarith [(abs_le.1 h1).1]

theorem isOpen_H' : IsOpen IGBlueprint.H := isOpen_lt continuous_const continuous_im

/-- A continuous logarithm of `f'` has derivative `f''/f'`, of size at most `koebeSlope / Im`. -/
theorem log_deriv_bound {f β : ℂ → ℂ} (hfd : DifferentiableOn ℂ f IGBlueprint.H)
    (hfi : InjOn f IGBlueprint.H) (hβ : ContinuousOn β IGBlueprint.H)
    (he : ∀ w ∈ IGBlueprint.H, Complex.exp (β w) = deriv f w) {w : ℂ} (hw : w ∈ IGBlueprint.H) :
    HasDerivAt β (deriv (deriv f) w / deriv f w) w ∧
      ‖deriv (deriv f) w / deriv f w‖ ≤ koebeSlope / w.im := by
  have hw0 : 0 < w.im := hw
  have hf' : AnalyticOnNhd ℂ (deriv f) IGBlueprint.H := (hfd.analyticOnNhd isOpen_H').deriv
  have hne : ∀ z ∈ IGBlueprint.H, deriv f z ≠ 0 := fun z hz => by
    rw [← he z hz]; exact Complex.exp_ne_zero _
  have hd2 : HasDerivAt (deriv f) (deriv (deriv f) w) w := (hf' w hw).differentiableAt.hasDerivAt
  have hβw : ContinuousAt β w := hβ.continuousAt (isOpen_H'.mem_nhds hw)
  constructor
  · have h1 : HasDerivAt (fun z => β w + Complex.log (deriv f z / deriv f w))
        (deriv (deriv f) w / deriv f w) w := by
      have h2 := (hd2.div_const (deriv f w)).clog (by rw [div_self (hne w hw)]; exact one_mem_slitPlane)
      rw [div_self (hne w hw), div_one] at h2
      exact h2.const_add _
    refine h1.congr_of_eventuallyEq ?_
    have h3 : ∀ᶠ z in 𝓝 w, ‖β z - β w‖ < 1 := by
      have : Tendsto (fun z => ‖β z - β w‖) (𝓝 w) (𝓝 ‖β w - β w‖) := (hβw.sub_const (β w)).norm
      rw [sub_self, norm_zero] at this
      exact this.eventually (gt_mem_nhds one_pos)
    filter_upwards [h3, isOpen_H'.mem_nhds hw] with z hz hzH
    have h4 : deriv f z / deriv f w = Complex.exp (β z - β w) := by
      rw [Complex.exp_sub, he z hzH, he w hw]
    have h5 : |(β z - β w).im| < Real.pi :=
      lt_of_le_of_lt (abs_im_le_norm _) (hz.trans (by linarith [Real.pi_gt_three]))
    rw [h4, Complex.log_exp (abs_lt.1 h5).1 (abs_lt.1 h5).2.le]
    ring
  · have hsub : closedBall w (w.im / 2) ⊆ ball w w.im := closedBall_subset_ball (by linarith)
    have hC : ∀ z ∈ sphere w (w.im / 2), ‖deriv f z‖ ≤ 8 * koebeGrowthConst * ‖deriv f w‖ := by
      intro z hz
      exact norm_deriv_le_of_dist_le_half (hfd.mono ball_im_subset_H) (hfi.mono ball_im_subset_H)
        hw0 (le_of_eq (mem_sphere.1 hz))
    have h1 : ‖deriv (deriv f) w‖ ≤ 8 * koebeGrowthConst * ‖deriv f w‖ / (w.im / 2) := by
      refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by linarith) ?_ hC
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball w (by linarith : w.im / 2 ≠ 0)]
      exact fun z hz => (hf' z (ball_im_subset_H (hsub hz))).differentiableAt.differentiableWithinAt
    have h2 : 0 < ‖deriv f w‖ := norm_pos_iff.2 (hne w hw)
    rw [norm_div, div_le_iff₀ h2]
    refine h1.trans (le_of_eq ?_)
    unfold koebeSlope
    field_simp
    ring

/-- The vertical segment. -/
theorem norm_sub_vertical {β β' : ℂ → ℂ} {K : ℝ}
    (hd : ∀ w ∈ IGBlueprint.H, HasDerivAt β (β' w) w)
    (hn : ∀ w ∈ IGBlueprint.H, ‖β' w‖ ≤ K / w.im) (x : ℝ) {y₁ y₂ : ℝ} (h1 : 0 < y₁)
    (h12 : y₁ ≤ y₂) :
    ‖β (x + y₂ * I) - β (x + y₁ * I)‖ ≤ K * (Real.log y₂ - Real.log y₁) := by
  have hmem : ∀ y : ℝ, 0 < y → (x : ℂ) + y * I ∈ IGBlueprint.H := fun y hy => by
    show 0 < ((x : ℂ) + y * I).im
    simpa using hy
  have hγ : ∀ y : ℝ, 0 < y → HasDerivAt (fun t : ℝ => β (x + t * I) - β (x + y₁ * I))
      (β' (x + y * I) * I) y := by
    intro y hy
    have h2 : HasDerivAt (fun t : ℝ => (x : ℂ) + t * I) I y := by
      have h := (((hasDerivAt_id y).ofReal_comp).mul_const I).const_add (x : ℂ)
      simpa using h
    exact ((hd _ (hmem y hy)).comp y h2).sub_const _
  have hpos : ∀ y ∈ Icc y₁ y₂, 0 < y := fun y hy => lt_of_lt_of_le h1 hy.1
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary'
    (f := fun t : ℝ => β (x + t * I) - β (x + y₁ * I)) (f' := fun t => β' (x + t * I) * I)
    (B := fun t => K * (Real.log t - Real.log y₁)) (B' := fun t => K / t) (a := y₁) (b := y₂)
    (fun y hy => (hγ y (hpos y hy)).continuousAt.continuousWithinAt)
    (fun y hy => (hγ y (hpos y (Ico_subset_Icc_self hy))).hasDerivWithinAt)
    (by simp) ?_ ?_ ?_ (right_mem_Icc.2 h12)
  · exact fun y hy => (continuousAt_const.mul ((Real.continuousAt_log (hpos y hy).ne').sub
      continuousAt_const)).continuousWithinAt
  · intro y hy
    have hy0 := hpos y (Ico_subset_Icc_self hy)
    have h := ((Real.hasDerivAt_log hy0.ne').sub_const (Real.log y₁)).const_mul K
    rw [div_eq_mul_inv]
    exact h.hasDerivWithinAt
  · intro y hy
    have hy0 := hpos y (Ico_subset_Icc_self hy)
    have h2 := hn _ (hmem y hy0)
    have h3 : ((x : ℂ) + y * I).im = y := by simp
    rw [h3] at h2
    rwa [norm_mul, Complex.norm_I, mul_one]

/-- A function on the half plane with derivative at most `K / Im` grows at most logarithmically. -/
theorem norm_sub_I_le {β β' : ℂ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ w ∈ IGBlueprint.H, HasDerivAt β (β' w) w)
    (hn : ∀ w ∈ IGBlueprint.H, ‖β' w‖ ≤ K / w.im) {w : ℂ} (hw : w ∈ IGBlueprint.H) :
    ‖β w - β I‖ ≤ K * (Real.log ((1 + ‖w‖ ^ 2) / w.im) + 1) := by
  have hv : 0 < w.im := hw
  set h : ℝ := max (max 1 |w.re|) w.im with hh
  have h1 : (1 : ℝ) ≤ h := (le_max_left _ _).trans (le_max_left _ _)
  have h0 : 0 < h := lt_of_lt_of_le one_pos h1
  have hx : |w.re| ≤ h := (le_max_right _ _).trans (le_max_left _ _)
  have hvh : w.im ≤ h := le_max_right _ _
  -- up
  have e1 := norm_sub_vertical hd hn 0 one_pos h1
  simp only [Complex.ofReal_zero, zero_add, Complex.ofReal_one, one_mul, Real.log_one, sub_zero] at e1
  -- down
  have e3 := norm_sub_vertical hd hn w.re hv hvh
  rw [Complex.re_add_im] at e3
  -- across
  have e2 : ‖β (w.re + h * I) - β (h * I)‖ ≤ K := by
    set S : Set ℂ := {z | z.im = h} with hS
    have hSc : Convex ℝ S := convex_hyperplane Complex.imLm.isLinear h
    have hsub : ∀ z ∈ S, z ∈ IGBlueprint.H := fun z hz => by
      show 0 < z.im
      rw [show z.im = h from hz]; exact h0
    have h2 := hSc.norm_image_sub_le_of_norm_hasDerivWithin_le (f := β) (f' := β') (C := K / h)
      (fun z hz => (hd z (hsub z hz)).hasDerivWithinAt)
      (fun z hz => by have := hn z (hsub z hz); rwa [show z.im = h from hz] at this)
      (x := (h : ℂ) * I) (y := (w.re : ℂ) + h * I) (by simp [hS]) (by simp [hS])
    refine h2.trans ?_
    rw [add_sub_cancel_right, Complex.norm_real, Real.norm_eq_abs]
    calc K / h * |w.re| ≤ K / h * h := mul_le_mul_of_nonneg_left hx (div_nonneg hK h0.le)
      _ = K := div_mul_cancel₀ _ h0.ne'
  have hsq : h ^ 2 ≤ 1 + ‖w‖ ^ 2 := by
    have hn2 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rcases max_choice (max 1 |w.re|) w.im with h' | h'
    · rcases max_choice 1 |w.re| with h'' | h''
      · rw [hh, h', h'', hn2]; nlinarith [sq_nonneg w.re, sq_nonneg w.im]
      · rw [hh, h', h'', hn2, sq_abs]; nlinarith [sq_nonneg w.im]
    · rw [hh, h', hn2]; nlinarith [sq_nonneg w.re]
  have hlog : 2 * Real.log h ≤ Real.log (1 + ‖w‖ ^ 2) := by
    have := Real.log_le_log (by positivity) hsq
    rwa [Real.log_pow] at this
  have htot : ‖β w - β I‖ ≤ ‖β (h * I) - β I‖ + ‖β (w.re + h * I) - β (h * I)‖
      + ‖β (w.re + h * I) - β w‖ := by
    have : β w - β I = (β (h * I) - β I) + (β (w.re + h * I) - β (h * I))
        - (β (w.re + h * I) - β w) := by ring
    rw [this]
    exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  have hfin : Real.log ((1 + ‖w‖ ^ 2) / w.im) = Real.log (1 + ‖w‖ ^ 2) - Real.log w.im :=
    Real.log_div (by positivity) hv.ne'
  rw [hfin]
  refine htot.trans ((add_le_add (add_le_add e1 e2) e3).trans ?_)
  have := mul_le_mul_of_nonneg_left hlog hK
  nlinarith

/-- **The a priori bound.** -/
theorem power_bound {f : ℂ → ℂ} (hfd : DifferentiableOn ℂ f IGBlueprint.H)
    (hfi : InjOn f IGBlueprint.H) {a : ℂ → ℝ} (hac : ContinuousOn a IGBlueprint.H)
    (had : ∀ w ∈ IGBlueprint.H, deriv f w = ‖deriv f w‖ * Complex.exp (a w * I))
    (hbd : Bornology.IsBounded (f '' IGBlueprint.H)) {S : Set ℂ} (hfS : f '' IGBlueprint.H ⊆ S)
    (hS : Sᶜ.Nonempty) {m : ℂ → ℝ} (hm : IGBlueprint.Lib.N29_7.Growth S m) (σ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ IGBlueprint.H,
      |m (f w) - σ * a w| ≤ C * (w.im / (1 + ‖w‖ ^ 2)) ^ (-(1 / 2 : ℝ)) := by
  obtain ⟨Cm, hCm, hmb⟩ := hm
  obtain ⟨R, hR⟩ := hbd.exists_norm_le
  have hne : ∀ w ∈ IGBlueprint.H, deriv f w ≠ 0 := fun w hw =>
    Lib.N79_1Ring.deriv_ne_zero_of_injOn isOpen_H' hfd hfi hw
  set β : ℂ → ℂ := fun w => (Real.log ‖deriv f w‖ : ℂ) + a w * I with hβ
  have he : ∀ w ∈ IGBlueprint.H, Complex.exp (β w) = deriv f w := by
    intro w hw
    have h3 : 0 < ‖deriv f w‖ := norm_pos_iff.2 (hne w hw)
    rw [hβ]
    simp only [Complex.exp_add]
    rw [← Complex.ofReal_exp, Real.exp_log h3, ← had w hw]
  have hderivc : ContinuousOn (deriv f) IGBlueprint.H :=
    (hfd.analyticOnNhd isOpen_H').deriv.continuousOn
  have hβc : ContinuousOn β IGBlueprint.H := by
    refine ContinuousOn.add ?_ ((continuous_ofReal.comp_continuousOn hac).mul continuousOn_const)
    exact continuous_ofReal.comp_continuousOn
      (hderivc.norm.log fun w hw => (norm_pos_iff.2 (hne w hw)).ne')
  set K := koebeSlope with hKd
  have hK : 0 ≤ K := koebeSlope_nonneg
  have hpath : ∀ w ∈ IGBlueprint.H, ‖β w - β I‖ ≤ K * (Real.log ((1 + ‖w‖ ^ 2) / w.im) + 1) :=
    fun w hw => norm_sub_I_le hK
      (β' := fun z => deriv (deriv f) z / deriv f z)
      (fun z hz => (log_deriv_bound hfd hfi hβc he hz).1)
      (fun z hz => (log_deriv_bound hfd hfi hβc he hz).2) hw
  have hI : I ∈ IGBlueprint.H := by show 0 < I.im; simp
  set c : ℝ := ‖deriv f I‖ / 4 with hc
  have hc0 : 0 < c := by have := norm_pos_iff.2 (hne I hI); positivity
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  set B : ℝ := (K + 1) / Real.log 2 with hB
  set A : ℝ := |Real.log (4 / c) + K| / Real.log 2 + |R| + 2 with hA
  have hB0 : 0 ≤ B := div_nonneg (by linarith) hl2.le
  have hA0 : 0 ≤ A := by
    have := div_nonneg (abs_nonneg (Real.log (4 / c) + K)) hl2.le
    have := abs_nonneg R
    linarith
  set A' : ℝ := Cm * (1 + A) + |σ| * (|a I| + K) with hA'
  set B' : ℝ := Cm * B + |σ| * K with hB'
  have hA'0 : 0 ≤ A' := by
    have := abs_nonneg (a I); have := abs_nonneg σ
    have : 0 ≤ Cm * (1 + A) := mul_nonneg hCm.le (by linarith)
    have : 0 ≤ |σ| * (|a I| + K) := mul_nonneg (abs_nonneg _) (by positivity)
    linarith
  have hB'0 : 0 ≤ B' := add_nonneg (mul_nonneg hCm.le hB0) (mul_nonneg (abs_nonneg _) hK)
  refine ⟨A' + 2 * B', by linarith, fun w hw => ?_⟩
  have hv : 0 < w.im := hw
  set L : ℝ := Real.log ((1 + ‖w‖ ^ 2) / w.im) with hL
  set ρ : ℝ := w.im / (1 + ‖w‖ ^ 2) with hρ
  have hρ0 : 0 < ρ := div_pos hv (by positivity)
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one (by positivity)]
    have h1 := (le_abs_self w.im).trans (abs_im_le_norm w)
    nlinarith [sq_nonneg (‖w‖ - 1)]
  have hLρ : L = Real.log ρ⁻¹ := by rw [hL, hρ, inv_div]
  have hL0 : 0 ≤ L := by
    rw [hLρ]; exact Real.log_nonneg ((one_le_inv₀ hρ0).2 hρ1)
  have hβd := hpath w hw
  rw [← hL] at hβd
  have haw : |a w - a I| ≤ K * (L + 1) := by
    refine le_trans ?_ hβd
    have : (β w - β I).im = a w - a I := by simp [hβ]
    rw [← this]; exact abs_im_le_norm _
  have hfw : Real.log ‖deriv f I‖ - K * (L + 1) ≤ Real.log ‖deriv f w‖ := by
    have h1 : |(β w - β I).re| ≤ K * (L + 1) := (abs_re_le_norm _).trans hβd
    have : (β w - β I).re = Real.log ‖deriv f w‖ - Real.log ‖deriv f I‖ := by simp [hβ]
    rw [this] at h1
    linarith [(abs_le.1 h1).1]
  -- the distance from the boundary
  set d : ℝ := Metric.infDist (f w) Sᶜ with hd
  have hdq : w.im * ‖deriv f w‖ / 4 ≤ d := by
    rw [hd, Metric.le_infDist hS]
    intro y hy
    by_contra hcon
    push Not at hcon
    have hy' : y ∈ ball (f w) (w.im * ‖deriv f w‖ / 4) := by rwa [mem_ball, dist_comm]
    have h2 := Lib.KoebeScaling.ball_subset_image_quarter_disk hv (hfd.mono ball_im_subset_H)
      (hfi.mono ball_im_subset_H) hy'
    exact hy (hfS (image_mono ball_im_subset_H h2))
  have hdlow : c * Real.exp (-(K + 1) * L - K) ≤ d := by
    refine le_trans ?_ hdq
    have h1 : Real.exp (-L) ≤ w.im := by
      rw [hLρ, Real.log_inv, neg_neg, Real.exp_log hρ0, hρ]
      exact div_le_self hv.le (by have := sq_nonneg ‖w‖; linarith)
    have h2 : ‖deriv f I‖ * Real.exp (-(K * (L + 1))) ≤ ‖deriv f w‖ := by
      have h3 := Real.exp_le_exp.2 hfw
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (norm_pos_iff.2 (hne I hI)),
        Real.exp_log (norm_pos_iff.2 (hne w hw))] at h3
      exact h3
    have h4 : c * Real.exp (-(K + 1) * L - K)
        = Real.exp (-L) * (‖deriv f I‖ * Real.exp (-(K * (L + 1)))) / 4 := by
      rw [hc, show -(K + 1) * L - K = -L + -(K * (L + 1)) by ring, Real.exp_add]; ring
    rw [h4]
    have h5 := mul_le_mul h1 h2 (by positivity) hv.le
    linarith
  have hd0 : 0 < d := lt_of_lt_of_le (mul_pos hc0 (Real.exp_pos _)) hdlow
  -- the dyadic scale
  set n : ℕ := ⌈max (Real.log (4 / d) / Real.log 2) |R|⌉₊ + 1 with hn
  have hn1 : max (Real.log (4 / d) / Real.log 2) |R| + 1 ≤ (n : ℝ) := by
    rw [hn]; push_cast; linarith [Nat.le_ceil (max (Real.log (4 / d) / Real.log 2) |R|)]
  have hzn : ‖f w‖ ≤ 2 ^ n := by
    have h1 : ‖f w‖ ≤ |R| := (hR _ (mem_image_of_mem f hw)).trans (le_abs_self R)
    have h2 : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self).le
    linarith [le_max_right (Real.log (4 / d) / Real.log 2) |R|]
  have hdn : 4 / 2 ^ n < d := by
    have h1 : Real.log (4 / d) / Real.log 2 < n := by
      linarith [le_max_left (Real.log (4 / d) / Real.log 2) |R|]
    rw [div_lt_iff₀ hl2, ← Real.log_pow] at h1
    have h2 : 4 / d < 2 ^ n := (Real.log_lt_log_iff (by positivity) (by positivity)).1 h1
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hd0] at h2
    linarith
  have hmz := hmb n (f w) (hfS (mem_image_of_mem f hw)) hzn hdn
  have hnle : (n : ℝ) ≤ A + B * L := by
    have h1 : (n : ℝ) ≤ max (Real.log (4 / d) / Real.log 2) |R| + 2 := by
      rw [hn]; push_cast
      have h0 : 0 ≤ max (Real.log (4 / d) / Real.log 2) |R| := (abs_nonneg R).trans (le_max_right _ _)
      linarith [Nat.ceil_lt_add_one h0]
    have h2 : Real.log (4 / d) ≤ (Real.log (4 / c) + K) + (K + 1) * L := by
      have h3 := Real.log_le_log (mul_pos hc0 (Real.exp_pos _)) hdlow
      rw [Real.log_mul hc0.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
      rw [Real.log_div (by norm_num) hd0.ne', Real.log_div (by norm_num) hc0.ne']
      linarith
    have h4 : Real.log (4 / d) / Real.log 2 ≤ |Real.log (4 / c) + K| / Real.log 2 + B * L := by
      rw [hB, div_mul_eq_mul_div, ← add_div, div_le_div_iff_of_pos_right hl2]
      linarith [le_abs_self (Real.log (4 / c) + K)]
    have h5 : max (Real.log (4 / d) / Real.log 2) |R|
        ≤ |Real.log (4 / c) + K| / Real.log 2 + B * L + |R| := by
      have h6 := div_nonneg (abs_nonneg (Real.log (4 / c) + K)) hl2.le
      have h7 := mul_nonneg hB0 hL0
      exact max_le (by linarith [abs_nonneg R]) (by linarith)
    rw [hA]; linarith
  have hsum : |m (f w) - σ * a w| ≤ A' + B' * L := by
    have h1 : |m (f w)| ≤ Cm * (1 + A + B * L) :=
      hmz.trans (mul_le_mul_of_nonneg_left (by linarith) hCm.le)
    have h2 : |a w| ≤ |a I| + K * (L + 1) := by
      have := abs_sub_abs_le_abs_sub (a w) (a I)
      linarith
    have h3 : |σ * a w| ≤ |σ| * (|a I| + K * (L + 1)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    refine (abs_sub _ _).trans ((add_le_add h1 h3).trans (le_of_eq ?_))
    rw [hA', hB']; ring
  set P : ℝ := ρ ^ (-(1 / 2 : ℝ)) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hρ0 hρ1 (by norm_num)
  have hLP : L ≤ 2 * P := by
    have h1 := Real.log_le_rpow_div (inv_nonneg.2 hρ0.le) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.inv_rpow hρ0.le, ← Real.rpow_neg hρ0.le] at h1
    rw [hLρ, hP]; linarith
  refine hsum.trans ?_
  have h1 := mul_le_mul_of_nonneg_left hLP hB'0
  have h2 := mul_le_mul_of_nonneg_left hP1 hA'0
  nlinarith

end IGBlueprint.Lib.G19
