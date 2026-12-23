import IGBlueprint.Lib.N11_4GateDefs
import IGBlueprint.Lib.N17_2Comp

/-!
# Node 11.4: gates which are half annuli in the chart

In the chart of the alternative chord a gate can be taken to be a half annulus about a real point
`p`, with radius `ρ`: it is a conformal rectangle for every free length, its rails lie on the real
line, and the derivative bound of `clearW` follows from a physical clearance of its middle point:
a disc of radius `r` about that point in the region, with `δ ‖F‖ ≤ π r / 2` (`semiGate_clearW`).
The sign `ε = ±1` says whether the negative end of the rectangle is inside or outside.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex Metric SupercriticalConformalCovariance

namespace IGBlueprint
namespace Lib.N11_4

/-- **Clearance bounds the derivative from below** (Schwarz lemma for the inverse): a conformal map
of the upper half plane whose image contains the disc of radius `r` about `F w` has
`r ≤ 2 (Im w) ‖F' w‖`. -/
theorem clearance_le {F : ℂ → ℂ} {D : Set ℂ} (hF : IsConformalBijection F QuantumZipper.H D)
    {w : ℂ} (hw : w ∈ QuantumZipper.H) {r : ℝ} (hr : 0 < r) (hb : ball (F w) r ⊆ D) :
    r ≤ 2 * w.im * ‖deriv F w‖ := by
  have hwim : 0 < w.im := hw
  have hG := InteractingSLE.isConformalBijection_invFunOn N1_1.isOpen_H hF
  obtain ⟨hGd, hGm, -, -⟩ := hG
  obtain ⟨hFd, hFm, hFi, -⟩ := hF
  set G := Function.invFunOn F QuantumZipper.H with hGdef
  set v := F w with hv
  have hGv : G v = w := hFi.leftInvOn_invFunOn hw
  have hGmaps : MapsTo G (ball v r) QuantumZipper.H := fun z hz => hGm (hb hz)
  have hGdiff : DifferentiableOn ℂ G (ball v r) := hGd.mono hb
  have hne : ∀ z ∈ QuantumZipper.H, z - (starRingEnd ℂ) w ≠ 0 := by
    intro z hz h
    have := congrArg Complex.im (sub_eq_zero.1 h)
    rw [conj_im] at this
    have hz' : 0 < z.im := hz
    linarith
  set φ : ℂ → ℂ := fun z => (z - w) / (z - (starRingEnd ℂ) w) with hφ
  have hφd : ∀ z ∈ QuantumZipper.H, DifferentiableAt ℂ φ z := fun z hz =>
    (differentiableAt_id.sub_const w).div (differentiableAt_id.sub_const _) (hne z hz)
  have hφm : ∀ z ∈ QuantumZipper.H, φ z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    have hz' : 0 < z.im := hz
    rw [mem_ball_zero_iff, hφ]
    show ‖(z - w) / (z - (starRingEnd ℂ) w)‖ < 1
    rw [norm_div, div_lt_one (norm_pos_iff.2 (hne z hz))]
    have h : ‖z - w‖ ^ 2 < ‖z - (starRingEnd ℂ) w‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
      simp only [sub_re, sub_im, conj_re, conj_im]
      nlinarith [mul_pos hz' hwim]
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h
  have hhd : DifferentiableOn ℂ (φ ∘ G) (ball v r) := fun z hz =>
    ((hφd _ (hGmaps hz)).comp z
      (hGdiff.differentiableAt (isOpen_ball.mem_nhds hz))).differentiableWithinAt
  have h0 : (φ ∘ G) v = 0 := by
    show φ (G v) = 0
    rw [hGv, hφ]
    simp
  have hsch : ‖deriv (φ ∘ G) v‖ ≤ 1 / r := by
    refine Complex.norm_deriv_le_div_of_mapsTo_ball hhd (fun z hz => ?_) hr
    rw [h0]
    exact ball_subset_closedBall (hφm _ (hGmaps hz))
  have hGat : DifferentiableAt ℂ G v :=
    hGdiff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self hr))
  have hFat : DifferentiableAt ℂ F w := hFd.differentiableAt (N1_1.isOpen_H.mem_nhds hw)
  have hmul : deriv G v * deriv F w = 1 := by
    have h1 : HasDerivAt (G ∘ F) (deriv G v * deriv F w) w :=
      hGat.hasDerivAt.comp w hFat.hasDerivAt
    have h2 : (G ∘ F) =ᶠ[𝓝 w] id := by
      filter_upwards [N1_1.isOpen_H.mem_nhds hw] with y hy
      exact hFi.leftInvOn_invFunOn hy
    exact h1.unique ((hasDerivAt_id w).congr_of_eventuallyEq h2)
  have hwc : w - (starRingEnd ℂ) w = (2 * w.im : ℝ) * I := by
    apply Complex.ext <;> simp [conj_re, conj_im] <;> ring
  have hφw : HasDerivAt φ (1 / (w - (starRingEnd ℂ) w)) w := by
    have h := ((hasDerivAt_id w).sub_const w).div
      ((hasDerivAt_id w).sub_const ((starRingEnd ℂ) w)) (hne w hw)
    refine h.congr_deriv ?_
    have := hne w hw
    simp only [id_eq, sub_self, zero_mul, sub_zero, one_mul]
    field_simp
  have hchain : deriv (φ ∘ G) v = 1 / (w - (starRingEnd ℂ) w) * deriv G v := by
    have h := (hGv ▸ hφw : HasDerivAt φ (1 / (w - (starRingEnd ℂ) w)) (G v))
    exact (h.comp v hGat.hasDerivAt).deriv
  have hnorm : ‖deriv (φ ∘ G) v‖ = 1 / (2 * w.im * ‖deriv F w‖) := by
    have hG' : ‖deriv G v‖ = 1 / ‖deriv F w‖ := by
      have h := congrArg norm hmul
      rw [norm_mul, norm_one] at h
      have hF0 : ‖deriv F w‖ ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact zero_ne_one h
      exact (eq_div_iff hF0).2 h
    rw [hchain, norm_mul, hG', norm_div, norm_one, hwc, norm_mul, norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [div_mul_div_comm, one_mul]
  have hF0 : 0 < ‖deriv F w‖ := by
    refine norm_pos_iff.2 fun h => ?_
    rw [h, mul_zero] at hmul
    exact zero_ne_one hmul
  rw [hnorm] at hsch
  exact (one_div_le_one_div (mul_pos (by linarith) hF0) hr).1 hsch

/-- The half annulus about `p` with radius `ρ`; `ε = 1` has the negative end inside. -/
def semiGate (p ρ ε a : ℝ) : Gate := fun z =>
  pt ((p : ℂ) + ((ε * ρ : ℝ) : ℂ) *
    Complex.exp (((ε * Real.pi : ℝ) : ℂ) * (((a * z.re : ℝ) : ℂ) + (z.im : ℂ) * I)))

/-- The point of the gate, before `pt`. -/
def semiPt (p ρ ε a : ℝ) (z : ℂ) : ℂ :=
  (p : ℂ) + ((ε * ρ : ℝ) : ℂ) *
    Complex.exp (((ε * Real.pi : ℝ) : ℂ) * (((a * z.re : ℝ) : ℂ) + (z.im : ℂ) * I))

theorem semiGate_eq (p ρ ε a : ℝ) (z : ℂ) : semiGate p ρ ε a z = pt (semiPt p ρ ε a z) := rfl

variable {p ρ ε a : ℝ}

theorem semiPt_re (hε : ε = 1 ∨ ε = -1) (z : ℂ) :
    (semiPt p ρ ε a z).re =
      p + ε * ρ * Real.exp (ε * Real.pi * (a * z.re)) * Real.cos (Real.pi * z.im) := by
  have hc : Real.cos (ε * Real.pi * z.im) = Real.cos (Real.pi * z.im) := by
    rcases hε with rfl | rfl
    · rw [one_mul]
    · rw [neg_one_mul, neg_mul, Real.cos_neg]
  rw [semiPt, add_re, re_ofReal_mul, Complex.exp_re, ofReal_re]
  simp only [re_ofReal_mul, im_ofReal_mul, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
    I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_add, sub_self]
  rw [hc]
  ring

theorem semiPt_im (hε : ε = 1 ∨ ε = -1) (z : ℂ) :
    (semiPt p ρ ε a z).im =
      ρ * Real.exp (ε * Real.pi * (a * z.re)) * Real.sin (Real.pi * z.im) := by
  have hs : ε * Real.sin (ε * Real.pi * z.im) = Real.sin (Real.pi * z.im) := by
    rcases hε with rfl | rfl
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, neg_mul, Real.sin_neg, neg_neg]
  rw [semiPt, add_im, im_ofReal_mul, Complex.exp_im, ofReal_im, zero_add]
  simp only [re_ofReal_mul, im_ofReal_mul, add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im,
    I_re, I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one, zero_add, sub_self]
  rw [← hs]
  ring

/-- The distance from the centre. -/
theorem norm_semiPt_sub (hε : ε = 1 ∨ ε = -1) (hρ : 0 ≤ ρ) (z : ℂ) :
    ‖semiPt p ρ ε a z - p‖ = ρ * Real.exp (ε * Real.pi * (a * z.re)) := by
  have h1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
  rw [semiPt, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, h1,
    one_mul, abs_of_nonneg hρ, Complex.norm_exp]
  congr 2
  simp only [re_ofReal_mul, add_re, ofReal_re, mul_re, I_re, ofReal_im, I_im, mul_zero,
    zero_mul, sub_zero, add_zero]

theorem continuous_semiGate : Continuous (semiGate p ρ ε a) := by
  refine OnePoint.continuous_coe.comp ?_
  fun_prop

theorem injOn_semiGate (hε : ε = 1 ∨ ε = -1) (hρ : 0 < ρ) (ha : 0 < a) :
    InjOn (semiGate p ρ ε a) withRails := by
  intro z hz w hw h
  have hε0 : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have h1 : semiPt p ρ ε a z = semiPt p ρ ε a w := OnePoint.coe_injective h
  have h2 := mul_left_cancel₀ (ofReal_ne_zero.2 (mul_ne_zero hε0 hρ.ne')) (add_left_cancel h1)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
  have him := congrArg Complex.im hk
  have e2 : ((k : ℂ) * (2 * (Real.pi : ℂ) * I)).im = k * (2 * Real.pi) := by
    simp [mul_im]
  rw [add_im, e2] at him
  simp only [im_ofReal_mul, add_im, ofReal_im, mul_im, I_re, I_im, mul_zero, mul_one, zero_add,
    add_zero, ofReal_re] at him
  have hk0 : k = 0 := by
    have hpi := Real.pi_pos
    have hd : |z.im - w.im| ≤ 1 :=
      abs_sub_le_iff.2 ⟨by linarith [hz.2.2, hw.2.1], by linarith [hw.2.2, hz.2.1]⟩
    have h3 : ε * (z.im - w.im) = 2 * k := by
      have h4 : Real.pi * (ε * (z.im - w.im)) = Real.pi * (2 * k) := by
        linear_combination him
      exact mul_left_cancel₀ hpi.ne' h4
    have h5 : |(2 * k : ℝ)| ≤ 1 := by
      have h1e : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
      rw [← h3, abs_mul, h1e, one_mul]
      exact hd
    rw [abs_le] at h5
    have h6 : (-1 : ℤ) ≤ 2 * k := by exact_mod_cast h5.1
    have h7 : 2 * k ≤ 1 := by exact_mod_cast h5.2
    omega
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
  have h8 := mul_left_cancel₀
    (ofReal_ne_zero.2 (mul_ne_zero hε0 Real.pi_pos.ne')) hk
  have hre := congrArg Complex.re h8
  have him' := congrArg Complex.im h8
  simp only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im, mul_zero, mul_one,
    zero_mul, sub_zero, add_zero, zero_add] at hre him'
  exact Complex.ext (mul_left_cancel₀ ha.ne' hre) him'

/-- **A half annulus in the chart with a physical clearance is a gate.** -/
theorem semiGate_clearW {d : ChordData} (hd : d.good) {δ : ℝ} (hδ : 0 < δ)
    (hε : ε = 1 ∨ ε = -1) (hρ : 0 < ρ) (ha : a ∈ Icc (min δ 1) 1)
    (h0 : |p| ∉ Icc (ρ * Real.exp (-(4 * Real.pi * a))) (ρ * Real.exp (4 * Real.pi * a)))
    (hm : ∀ x ∈ d.w.marks,
      |x - p| ∉ Icc (ρ * Real.exp (-(4 * Real.pi * a))) (ρ * Real.exp (4 * Real.pi * a)))
    {r : ℝ} (hr : 0 < r)
    (hb : ∀ v ∈ ball (value (d.f (pt ((p : ℂ) + (ρ : ℂ) * I)))) r, pt v ∈ d.region)
    (hcl : δ * ‖value (d.f (pt ((p : ℂ) + (ρ : ℂ) * I)))‖ ≤ Real.pi * r / 2) :
    clearW (semiGate p ρ ε a) d δ := by
  have ha0 : 0 < a := lt_of_lt_of_le (lt_min hδ one_pos) ha.1
  have hpi := Real.pi_pos
  have hrect : MapsTo (semiGate p ρ ε a) rect half := by
    intro z hz
    refine mem_image_of_mem pt ?_
    show 0 < (semiPt p ρ ε a z).im
    rw [semiPt_im hε]
    refine mul_pos (mul_pos hρ (Real.exp_pos _)) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
    · exact mul_pos hpi hz.2.1
    · calc Real.pi * z.im < Real.pi * 1 := mul_lt_mul_of_pos_left hz.2.2 hpi
        _ = Real.pi := mul_one _
  -- the exponent of `semiGate` after the stretch
  have hstr : ∀ z : ℂ, semiPt p ρ ε a (stretch a z) =
      (p : ℂ) + ((ε * ρ : ℝ) : ℂ) * Complex.exp (((ε * Real.pi : ℝ) : ℂ) * z) := by
    intro z
    have e : (((a * (stretch a z).re : ℝ)) : ℂ) + ((stretch a z).im : ℂ) * I = z := by
      show (((a * (z.re / a) : ℝ)) : ℂ) + (z.im : ℂ) * I = z
      rw [mul_div_cancel₀ _ ha0.ne']
      exact re_add_im z
    rw [semiPt, e]
  refine ⟨continuous_semiGate.continuousOn, injOn_semiGate hε hρ ha0, hrect, ?_, a, ha, ?_, ?_⟩
  · rintro z ⟨hz, hzr⟩
    have him : z.im = 0 ∨ z.im = 1 := by
      by_contra h
      rw [not_or] at h
      exact hzr ⟨hz.1, lt_of_le_of_ne hz.2.1 (Ne.symm h.1), lt_of_le_of_ne hz.2.2 h.2⟩
    have hsin : Real.sin (Real.pi * z.im) = 0 := by
      rcases him with h | h <;> simp [h]
    have hreal : semiGate p ρ ε a z = realPt (semiPt p ρ ε a z).re := by
      show pt (semiPt p ρ ε a z) = pt (((semiPt p ρ ε a z).re : ℝ) : ℂ)
      refine congrArg pt (Complex.ext (by simp) ?_)
      rw [ofReal_im, semiPt_im hε, hsin, mul_zero]
    set x := (semiPt p ρ ε a z).re with hx
    have hdist : |x - p| ∈
        Icc (ρ * Real.exp (-(4 * Real.pi * a))) (ρ * Real.exp (4 * Real.pi * a)) := by
      have him0 : (semiPt p ρ ε a z).im = 0 := by rw [semiPt_im hε, hsin, mul_zero]
      have h1 : |x - p| = ‖semiPt p ρ ε a z - p‖ := by
        have e : semiPt p ρ ε a z - p = ((x - p : ℝ) : ℂ) := by
          apply Complex.ext
          · rw [sub_re, ofReal_re, ofReal_re, hx]
          · rw [sub_im, ofReal_im, ofReal_im, him0, sub_zero]
        rw [e, Complex.norm_real, Real.norm_eq_abs]
      rw [h1, norm_semiPt_sub hε hρ.le]
      have h2 : -4 ≤ ε * z.re ∧ ε * z.re ≤ 4 := by
        have := abs_lt.1 hz.1
        rcases hε with rfl | rfl <;> constructor <;> linarith [this.1, this.2]
      have h3 := mul_pos hpi ha0
      constructor <;> refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hρ.le <;>
        nlinarith [h2.1, h2.2]
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, zero_sub, abs_neg] at hdist
      exact h0 hdist
    obtain ⟨s, hs⟩ : ∃ s : Side, x ∈ s.ray := by
      rcases lt_or_gt_of_ne hx0 with h | h
      · refine ⟨Side.left, ?_⟩
        show 0 < Side.left.sign * x
        simp [Side.sign, Side.select]
        linarith
      · refine ⟨Side.right, ?_⟩
        show 0 < Side.right.sign * x
        simp [Side.sign, Side.select]
        linarith
    exact ⟨s, x, hs, hreal, fun h => hm x h hdist⟩
  · have e : (value ∘ semiGate p ρ ε a ∘ stretch a) =
        fun z => (p : ℂ) + ((ε * ρ : ℝ) : ℂ) * Complex.exp (((ε * Real.pi : ℝ) : ℂ) * z) :=
      funext fun z => hstr z
    rw [e]
    exact Differentiable.differentiableOn (by fun_prop)
  · have hwc : (p : ℂ) + (ρ : ℂ) * I ∈ QuantumZipper.H := by
      show 0 < ((p : ℂ) + (ρ : ℂ) * I).im
      simpa using hρ
    have hbij := hd.2.1.1.2.2.1
    have hne : ∀ z ∈ QuantumZipper.H, d.f (pt z) ≠ pole := fun z hz h =>
      N17_2Comp.pole_not_mem_half (h ▸ hd.2.2 (hbij.mapsTo (mem_image_of_mem pt hz)))
    have hpv : ∀ q : Sph, q ≠ pole → pt (value q) = q := by
      intro q hq
      induction q using OnePoint.rec with
      | infty => exact absurd rfl hq
      | coe z => rfl
    have hF : IsConformalBijection (localCoord d.f) QuantumZipper.H
        {w | pt w ∈ d.region} := by
      refine ⟨fun z hz => (hd.2.1.1.2.2.2.2 z (mem_image_of_mem pt hz)
        (hne z hz)).differentiableWithinAt, ?_, ?_, ?_⟩
      · intro z hz
        show pt (value (d.f (pt z))) ∈ d.region
        rw [hpv _ (hne z hz)]
        exact hbij.mapsTo (mem_image_of_mem pt hz)
      · intro z hz w hw h
        have h' : d.f (pt z) = d.f (pt w) := by
          rw [← hpv _ (hne z hz), ← hpv _ (hne w hw)]
          exact congrArg pt h
        exact OnePoint.coe_injective
          (hbij.injOn (mem_image_of_mem pt hz) (mem_image_of_mem pt hw) h')
      · intro w hw
        obtain ⟨u, ⟨z, hz, rfl⟩, e⟩ := hbij.surjOn hw
        exact ⟨z, hz, show value (d.f (pt z)) = w by rw [e]; rfl⟩
    have hcl' := clearance_le hF hwc hr (fun v hv => hb v hv)
    have him : ((p : ℂ) + (ρ : ℂ) * I).im = ρ := by simp
    rw [him] at hcl'
    -- the centre of the rectangle goes to the top of the half circle
    have hexp : Complex.exp (((ε * Real.pi : ℝ) : ℂ) * rCenter) = (ε : ℂ) * I := by
      rcases hε with rfl | rfl
      · have e : (((1 * Real.pi : ℝ)) : ℂ) * rCenter = (Real.pi : ℂ) / 2 * I := by
          unfold rCenter
          push_cast
          ring
        rw [e, Complex.exp_pi_div_two_mul_I]
        simp
      · have e : (((-1 * Real.pi : ℝ)) : ℂ) * rCenter = -((Real.pi : ℂ) / 2 * I) := by
          unfold rCenter
          push_cast
          ring
        rw [e, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
        simp
    have hε2 : (ε : ℂ) * (ε : ℂ) = 1 := by
      rcases hε with rfl | rfl <;> norm_num
    have hmid : (p : ℂ) + ((ε * ρ : ℝ) : ℂ) * Complex.exp (((ε * Real.pi : ℝ) : ℂ) * rCenter) =
        (p : ℂ) + (ρ : ℂ) * I := by
      rw [hexp]
      push_cast
      linear_combination (ρ : ℂ) * I * hε2
    have eF : (value ∘ d.f ∘ semiGate p ρ ε a ∘ stretch a) = fun z => localCoord d.f
        ((p : ℂ) + ((ε * ρ : ℝ) : ℂ) * Complex.exp (((ε * Real.pi : ℝ) : ℂ) * z)) := by
      funext z
      show value (d.f (pt (semiPt p ρ ε a (stretch a z)))) = _
      rw [hstr z]
      rfl
    show δ ≤ ‖deriv (value ∘ d.f ∘ semiGate p ρ ε a ∘ stretch a) rCenter‖ /
      ‖(value ∘ d.f ∘ semiGate p ρ ε a ∘ stretch a) rCenter‖
    have hFat : DifferentiableAt ℂ (localCoord d.f) ((p : ℂ) + (ρ : ℂ) * I) :=
      hF.1.differentiableAt (N1_1.isOpen_H.mem_nhds hwc)
    have hin : HasDerivAt (fun z => (p : ℂ) + ((ε * ρ : ℝ) : ℂ) *
        Complex.exp (((ε * Real.pi : ℝ) : ℂ) * z))
        (((ε * ρ : ℝ) : ℂ) * (((ε : ℂ) * I) * ((ε * Real.pi : ℝ) : ℂ))) rCenter := by
      have h := (((hasDerivAt_id rCenter).const_mul (((ε * Real.pi : ℝ) : ℂ))).cexp.const_mul
        (((ε * ρ : ℝ) : ℂ))).const_add (p : ℂ)
      simpa only [id_eq, mul_one, hexp] using h
    have hcomp := (hmid ▸ hFat.hasDerivAt : HasDerivAt (localCoord d.f)
      (deriv (localCoord d.f) ((p : ℂ) + (ρ : ℂ) * I))
      ((p : ℂ) + ((ε * ρ : ℝ) : ℂ) *
        Complex.exp (((ε * Real.pi : ℝ) : ℂ) * rCenter))).comp rCenter hin
    have hder : deriv (value ∘ d.f ∘ semiGate p ρ ε a ∘ stretch a) rCenter =
        deriv (localCoord d.f) ((p : ℂ) + (ρ : ℂ) * I) *
          (((ε * ρ : ℝ) : ℂ) * (((ε : ℂ) * I) * ((ε * Real.pi : ℝ) : ℂ))) := by
      rw [eF]
      exact hcomp.deriv
    have hval : (value ∘ d.f ∘ semiGate p ρ ε a ∘ stretch a) rCenter =
        value (d.f (pt ((p : ℂ) + (ρ : ℂ) * I))) := by
      rw [eF]
      show localCoord d.f _ = _
      rw [hmid]
      rfl
    have hnorm : ‖((ε * ρ : ℝ) : ℂ) * (((ε : ℂ) * I) * ((ε * Real.pi : ℝ) : ℂ))‖ =
        ρ * Real.pi := by
      have h1 : |ε| = 1 := by rcases hε with rfl | rfl <;> simp
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, abs_mul, h1, one_mul,
        mul_one, abs_of_pos hρ, abs_of_pos hpi]
    have hF0 : 0 < ‖value (d.f (pt ((p : ℂ) + (ρ : ℂ) * I)))‖ := by
      refine norm_pos_iff.2 fun h => ?_
      have hm' : pt (value (d.f (pt ((p : ℂ) + (ρ : ℂ) * I)))) ∈ half := by
        rw [hpv _ (hne _ hwc)]
        exact hd.2.2 (hbij.mapsTo (mem_image_of_mem pt hwc))
      obtain ⟨u, hu, e⟩ := hm'
      have hu0 : 0 < u.im := hu
      rw [OnePoint.coe_injective e, h] at hu0
      simp at hu0
    rw [hder, hval, norm_mul, hnorm, le_div_iff₀ hF0]
    calc δ * ‖value (d.f (pt ((p : ℂ) + (ρ : ℂ) * I)))‖ ≤ Real.pi * r / 2 := hcl
      _ ≤ Real.pi * (2 * ρ * ‖deriv (localCoord d.f) ((p : ℂ) + (ρ : ℂ) * I)‖) / 2 := by
        have := mul_le_mul_of_nonneg_left hcl' hpi.le
        linarith
      _ = ‖deriv (localCoord d.f) ((p : ℂ) + (ρ : ℂ) * I)‖ * (ρ * Real.pi) := by ring

end Lib.N11_4
end IGBlueprint
