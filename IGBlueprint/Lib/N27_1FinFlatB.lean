import IGBlueprint.Lib.N27_1FinFlat

/-!
# Node 27.1: composition and inversion of flat charts, and the real Möbius charts
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

theorem FlatAt.comp {f g : ℂ → ℂ} {x r x' r' : ℝ} (hg : FlatAt g x' r') (hf : FlatAt f x r)
    (hm : MapsTo f (ball (x : ℂ) r) (ball (x' : ℂ) r')) : FlatAt (g ∘ f) x r := by
  refine ⟨hg.diff.comp hf.diff hm, hg.inj.comp hf.inj hm, fun z hz h => hg.up _ (hm hz) (hf.up z hz h),
    fun z hz h => hg.real _ (hm hz) (hf.real z hz h),
    fun z hz h => hg.down _ (hm hz) (hf.down z hz h), fun t ht => ?_⟩
  have h0 : (f t).im = 0 := hf.real t ht (Complex.ofReal_im t)
  have h1 : f t = ((f t).re : ℂ) := Complex.ext rfl h0
  have hft := hm ht
  have hd1 := hf.diff.differentiableAt (isOpen_ball.mem_nhds ht)
  have hd2 := hg.diff.differentiableAt (isOpen_ball.mem_nhds hft)
  rw [show deriv (g ∘ f) (t : ℂ) = deriv g (f t) * deriv f t from deriv_comp _ hd2 hd1]
  have h2 := hf.pos t ht
  have h3 := hg.pos (f t).re (by rw [← h1]; exact hft)
  rw [← h1] at h3
  rw [Complex.mul_im, Complex.mul_re, h2.1, h3.1]
  constructor
  · ring
  · rw [mul_zero, sub_zero]; exact mul_pos h3.2 h2.2

theorem FlatAt.value {f : ℂ → ℂ} {x r : ℝ} (hf : FlatAt f x r) (hr : 0 < r) :
    f x = ((f x).re : ℂ) :=
  Complex.ext rfl (hf.real x (mem_ball_self hr) (Complex.ofReal_im x))

theorem FlatAt.inverse {g : ℂ → ℂ} {x r : ℝ} (hg : FlatAt g x r) (hr : 0 < r) :
    ∃ r' > 0, ∃ k : ℂ → ℂ, FlatAt k (g x).re r' ∧ MapsTo k (ball ((g x).re : ℂ) r') (ball (x : ℂ) r) ∧
      (∀ u ∈ ball ((g x).re : ℂ) r', g (k u) = u) ∧ k (g x) = x := by
  let e := QuantumZipper.CA.univalentOPH isOpen_ball hg.diff hg.inj
  have hsrc : e.source = ball (x : ℂ) r := rfl
  have htar : e.target = g '' ball (x : ℂ) r := rfl
  have hx : (x : ℂ) ∈ e.source := mem_ball_self hr
  have hgx : g x ∈ e.target := e.map_source hx
  have ho : IsOpen e.target := e.open_target
  obtain ⟨r', hr', hb⟩ := Metric.isOpen_iff.1 ho (g x) hgx
  rw [hg.value hr] at hb
  have hsym := QuantumZipper.CA.differentiableOn_univalentOPH_symm isOpen_ball hg.diff hg.inj
  have hmaps : MapsTo e.symm (ball ((g x).re : ℂ) r') (ball (x : ℂ) r) := fun u hu =>
    e.map_target (hb hu)
  have hinv : ∀ u ∈ ball ((g x).re : ℂ) r', g (e.symm u) = u := fun u hu => e.right_inv (hb hu)
  have hdiff : DifferentiableOn ℂ e.symm (ball ((g x).re : ℂ) r') := hsym.mono hb
  refine ⟨r', hr', e.symm, ⟨hdiff, fun u hu v hv h => ?_, ?_, ?_, ?_, ?_⟩, hmaps, hinv,
    e.left_inv hx⟩
  · rw [← hinv u hu, ← hinv v hv, h]
  · intro u hu h
    rcases lt_trichotomy (e.symm u).im 0 with h1 | h1 | h1
    · have := hg.down _ (hmaps hu) h1; rw [hinv u hu] at this; exact absurd h this.not_gt
    · have := hg.real _ (hmaps hu) h1; rw [hinv u hu] at this; exact absurd h this.not_gt
    · exact h1
  · intro u hu h
    rcases lt_trichotomy (e.symm u).im 0 with h1 | h1 | h1
    · have := hg.down _ (hmaps hu) h1; rw [hinv u hu] at this; exact absurd h this.ne
    · exact h1
    · have := hg.up _ (hmaps hu) h1; rw [hinv u hu] at this; exact absurd h this.ne'
  · intro u hu h
    rcases lt_trichotomy (e.symm u).im 0 with h1 | h1 | h1
    · exact h1
    · have := hg.real _ (hmaps hu) h1; rw [hinv u hu] at this; exact absurd h this.not_lt
    · have := hg.up _ (hmaps hu) h1; rw [hinv u hu] at this; exact absurd h this.not_gt
  · intro t ht
    have hk0 : (e.symm t).im = 0 := by
      rcases lt_trichotomy (e.symm t).im 0 with h1 | h1 | h1
      · have := hg.down _ (hmaps ht) h1; rw [hinv t ht] at this; simp at this
      · exact h1
      · have := hg.up _ (hmaps ht) h1; rw [hinv t ht] at this; simp at this
    have hk : e.symm t = ((e.symm t).re : ℂ) := Complex.ext rfl hk0
    have hp := hg.pos (e.symm t).re (by rw [← hk]; exact hmaps ht)
    rw [← hk] at hp
    have hd1 := hdiff.differentiableAt (isOpen_ball.mem_nhds ht)
    have hd2 := hg.diff.differentiableAt (isOpen_ball.mem_nhds (hmaps ht))
    have h1 : deriv g (e.symm t) * deriv e.symm t = 1 := by
      have h2 := (hd2.hasDerivAt.comp (t : ℂ) hd1.hasDerivAt).deriv
      rw [← h2]
      have h3 : g ∘ e.symm =ᶠ[𝓝 (t : ℂ)] id := by
        filter_upwards [isOpen_ball.mem_nhds ht] with u hu using hinv u hu
      rw [h3.deriv_eq, deriv_id]
    set a := deriv g (e.symm t)
    set b := deriv e.symm (t : ℂ)
    have h2 := congrArg Complex.re h1
    have h3 := congrArg Complex.im h1
    rw [Complex.mul_re, hp.1, zero_mul, sub_zero, Complex.one_re] at h2
    rw [Complex.mul_im, hp.1, zero_mul, add_zero, Complex.one_im] at h3
    refine ⟨(mul_eq_zero.1 h3).resolve_left hp.2.ne', ?_⟩
    by_contra h4
    have := mul_nonpos_of_nonneg_of_nonpos hp.2.le (not_lt.1 h4)
    linarith

/-- An analytic chart with the right signs is flat. -/
theorem flat_of_analytic {g : ℂ → ℂ} {x r : ℝ} (hr : 0 < r) (hd : DifferentiableOn ℂ g (ball (x : ℂ) r))
    (hi : InjOn g (H ∩ ball (x : ℂ) r)) (hup : MapsTo g (H ∩ ball (x : ℂ) r) H)
    (h0 : ∀ t : ℝ, (t : ℂ) ∈ ball (x : ℂ) r → (g t).im = 0) : FlatAt g x r := by
  obtain ⟨G, hG, hGe⟩ := exists_flat_ext hr (hd.mono inter_subset_right) hi hup fun t ht => by
    have h1 : ContinuousAt g t := hd.continuousOn.continuousAt (isOpen_ball.mem_nhds ht)
    have h2 := ((Complex.continuous_im.tendsto _).comp h1.tendsto).mono_left
      (nhdsWithin_le_nhds (s := ball (x : ℂ) r ∩ H))
    rw [h0 t ht] at h2
    exact h2
  let z₀ : ℂ := x + (r / 2 : ℝ) * Complex.I
  have hz₀ : z₀ ∈ H ∩ ball (x : ℂ) r := by
    constructor
    · show 0 < z₀.im
      simp [z₀]; linarith
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  have hEq : EqOn G g (ball (x : ℂ) r) := by
    refine (hG.diff.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (hd.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected hz₀.2 ?_
    exact eventuallyEq_of_mem ((isOpen_H.inter isOpen_ball).mem_nhds hz₀) hGe
  refine ⟨hd, hG.inj.congr hEq, fun z hz h => ?_, fun z hz h => ?_, fun z hz h => ?_, fun t ht => ?_⟩
  · rw [← hEq hz]; exact hG.up z hz h
  · rw [← hEq hz]; exact hG.real z hz h
  · rw [← hEq hz]; exact hG.down z hz h
  · rw [← (hEq.eventuallyEq_of_mem (isOpen_ball.mem_nhds ht)).deriv_eq]; exact hG.pos t ht

/-! ### Möbius maps from the disk to the half-plane -/

/-- The conformal map of the unit disk onto `H` with pole at `cis θ`. -/
def mob (θ : ℝ) (w : ℂ) : ℂ := Complex.I * (1 + cis (-θ) * w) / (1 - cis (-θ) * w)

/-- its inverse -/
def mobI (θ : ℝ) (z : ℂ) : ℂ := cis θ * ((z - Complex.I) / (z + Complex.I))

theorem norm_cis (θ : ℝ) : ‖cis θ‖ = 1 := by unfold cis; exact Complex.norm_exp_ofReal_mul_I θ

theorem cis_mul_neg (θ : ℝ) : cis θ * cis (-θ) = 1 := by
  unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf; simp

theorem im_mob {θ : ℝ} {w : ℂ} (hw : 1 - cis (-θ) * w ≠ 0) :
    (mob θ w).im = (1 - ‖w‖ ^ 2) / Complex.normSq (1 - cis (-θ) * w) := by
  have h1 : ‖cis (-θ) * w‖ = ‖w‖ := by rw [norm_mul, norm_cis, one_mul]
  unfold mob
  set v := cis (-θ) * w
  have h2 : ‖w‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
    rw [← h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have h3 : Complex.normSq (1 - v) ≠ 0 := by rwa [Ne, Complex.normSq_eq_zero]
  rw [h2, Complex.div_im]
  field_simp
  simp only [Complex.mul_im, Complex.mul_re, Complex.I_im, Complex.I_re, Complex.add_re,
    Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

theorem mob_denom {θ : ℝ} {w : ℂ} (hw : ‖w‖ < 1) : 1 - cis (-θ) * w ≠ 0 := fun h => by
  have h1 : cis (-θ) * w = 1 := (sub_eq_zero.1 h).symm
  have h2 := congrArg norm h1
  rw [norm_mul, norm_cis, one_mul, norm_one] at h2
  exact absurd h2 hw.ne

theorem mob_mem {θ : ℝ} {w : ℂ} (hw : ‖w‖ < 1) : mob θ w ∈ H := by
  show 0 < (mob θ w).im
  rw [im_mob (mob_denom hw)]
  have := norm_nonneg w
  exact div_pos (by nlinarith) (Complex.normSq_pos.2 (mob_denom hw))

theorem mobI_mob {θ : ℝ} {w : ℂ} (hw : 1 - cis (-θ) * w ≠ 0) : mobI θ (mob θ w) = w := by
  unfold mobI mob
  set v := cis (-θ) * w with hv
  have h1 : Complex.I * (1 + v) / (1 - v) - Complex.I = 2 * Complex.I * v / (1 - v) := by
    field_simp; ring
  have h2 : Complex.I * (1 + v) / (1 - v) + Complex.I = 2 * Complex.I / (1 - v) := by
    field_simp; ring
  rw [h1, h2, div_div_div_cancel_right₀ hw, mul_div_cancel_left₀ _ (by simp : (2 * Complex.I : ℂ) ≠ 0),
    hv, ← mul_assoc, cis_mul_neg, one_mul]

theorem norm_mobI {θ : ℝ} {z : ℂ} (hz : z ∈ H) : ‖mobI θ z‖ < 1 := by
  have hz' : 0 < z.im := hz
  unfold mobI
  rw [norm_mul, norm_cis, one_mul, norm_div]
  have h1 : 0 < ‖z + Complex.I‖ := norm_pos_iff.2 fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  rw [div_lt_one h1]
  have h2 : ‖z - Complex.I‖ ^ 2 < ‖z + Complex.I‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re,
      Complex.I_im]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 h1.le h2

theorem mob_mobI {θ : ℝ} {z : ℂ} (hz : z ∈ H) : mob θ (mobI θ z) = z := by
  have hz' : 0 < z.im := hz
  have h1 : z + Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h; simp at this; linarith
  unfold mob mobI
  rw [← mul_assoc, mul_comm (cis (-θ)), cis_mul_neg, one_mul]
  have h2 : 1 + (z - Complex.I) / (z + Complex.I) = 2 * z / (z + Complex.I) := by
    field_simp; ring
  have h3 : 1 - (z - Complex.I) / (z + Complex.I) = 2 * Complex.I / (z + Complex.I) := by
    field_simp; ring
  rw [h2, h3, mul_div_assoc', div_div_div_cancel_right₀ h1, mul_comm (2 : ℂ) Complex.I,
    show Complex.I * (2 * z) = (Complex.I * 2) * z by ring,
    mul_div_cancel_left₀ _ (by simp : (Complex.I * 2 : ℂ) ≠ 0)]

/-- The Möbius map in the angular coordinate. -/
def ang (θ : ℝ) (ζ : ℂ) : ℂ := mob θ (E ζ)

theorem ang_real {θ t : ℝ} (h : t - θ ∈ Ioo (-(2 * π)) 0) :
    ang θ t = ((-(Real.cos ((t - θ) / 2) / Real.sin ((t - θ) / 2)) : ℝ) : ℂ) := by
  have hs : Real.sin ((t - θ) / 2) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [h.2]) (by linarith [h.1])
  set β := (t - θ) / 2 with hβ
  have h1 : cis (-θ) * E t = Complex.exp ((2 * β : ℝ) * Complex.I) := by
    rw [E_ofReal]; unfold cis; rw [← Complex.exp_add]; congr 1; rw [hβ]; push_cast; ring
  unfold ang mob
  rw [h1]
  have h2 : Complex.exp ((2 * β : ℝ) * Complex.I) =
      Complex.exp (β * Complex.I) * Complex.exp (β * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h3 : Complex.exp ((β : ℂ) * Complex.I) = (Real.cos β : ℂ) + (Real.sin β : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have h4 : (Real.cos β : ℂ) ^ 2 + (Real.sin β : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq β
  have h5 : Complex.exp ((β : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hs' : (Real.sin β : ℂ) ≠ 0 := by exact_mod_cast hs.ne
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have e1 : 1 + Complex.exp ((2 * β : ℝ) * Complex.I) =
      2 * Real.cos β * Complex.exp ((β : ℂ) * Complex.I) := by
    rw [h2, h3]; linear_combination -h4 + (Real.sin β : ℂ) ^ 2 * hI
  have e2 : 1 - Complex.exp ((2 * β : ℝ) * Complex.I) =
      -2 * Complex.I * Real.sin β * Complex.exp ((β : ℂ) * Complex.I) := by
    rw [h2, h3]; linear_combination -h4 + (Real.sin β : ℂ) ^ 2 * hI
  rw [e1, e2]
  push_cast
  field_simp

theorem ang_mono {θ s t : ℝ} (hs : s - θ ∈ Ioo (-(2 * π)) 0) (ht : t - θ ∈ Ioo (-(2 * π)) 0)
    (hst : s < t) : (ang θ s).re < (ang θ t).re := by
  rw [ang_real hs, ang_real ht, Complex.ofReal_re, Complex.ofReal_re]
  have h1 : Real.sin ((s - θ) / 2) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hs.2]) (by linarith [hs.1])
  have h2 : Real.sin ((t - θ) / 2) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [ht.2]) (by linarith [ht.1])
  have h3 : 0 < Real.sin ((t - θ) / 2 - (s - θ) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hs.1, ht.2])
  rw [Real.sin_sub] at h3
  have h4 := mul_pos_of_neg_of_neg h1 h2
  rw [neg_lt_neg_iff, ← sub_pos]
  have h5 : Real.cos ((s - θ) / 2) / Real.sin ((s - θ) / 2) -
      Real.cos ((t - θ) / 2) / Real.sin ((t - θ) / 2) =
      (Real.sin ((t - θ) / 2) * Real.cos ((s - θ) / 2) -
        Real.cos ((t - θ) / 2) * Real.sin ((s - θ) / 2)) /
        (Real.sin ((s - θ) / 2) * Real.sin ((t - θ) / 2)) := by
    field_simp [h1.ne, h2.ne]
  rw [h5]
  exact div_pos h3 h4

end IGBlueprint.Lib.N27_1Fin
