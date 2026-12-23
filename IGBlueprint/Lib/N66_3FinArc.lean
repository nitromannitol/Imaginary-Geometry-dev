import IGBlueprint.Lib.N66_2FinOpn
import IGBlueprint.Lib.N29_7FinArg
import InteractingSLE.Spec.Sec7.R5LiftOrder

/-!
# Node 66.3: the turn of an inclusion into the disk at an arc of the circle

`arc_near`: near a real point with values on the circle a continuous argument `β` of the derivative of the inclusion `G` extends continuously,
and its value `β'` satisfies `G y = cis (β' y - π/2)`. `arc_lift`: so between two edges there is one continuous angle `θ`, strictly increasing,
with `G y = cis (θ y)` and `β → θ y + π/2` at `y`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped NNReal Real

namespace IGBlueprint.Lib.N66_3Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N66_2Fin (exists_lift re_ball ball_re)

variable {G : ℂ → ℂ} {β : ℂ → ℝ}

theorem argExp (z : ℂ) : ArgOf z.im (Complex.exp z) := by
  refine ⟨Complex.exp_ne_zero z, ?_⟩
  rw [Complex.norm_exp, Complex.ofReal_exp, cis, ← Complex.exp_add, Complex.re_add_im]

/-- **The turn near one real point.** -/
theorem arc_near (hc : ContinuousOn G {z | 0 ≤ z.im}) (hd : DifferentiableOn ℂ G H) (hm : MapsTo G H D) (hβ : Lift H G β) {x ρ : ℝ} (hρ : 0 < ρ)
    (hC : ∀ y ∈ Ioo (x - ρ) (x + ρ), G y ∈ circle) :
    ∃ r > 0, r ≤ ρ ∧ ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioo (x - r) (x + r)) ∧ StrictMonoOn θ (Ioo (x - r) (x + r)) ∧
      ∀ y ∈ Ioo (x - r) (x + r), G y = cis (θ y) ∧ Tendsto β (𝓝[H] (y : ℂ)) (𝓝 (θ y + π / 2)) := by
  obtain ⟨r, hr, hrρ, h, h1, h2, h3, h4, -, h6⟩ := exists_lift hρ hc hd hm hC
  -- the derivative of the lift is positive on the real line
  have hdt : ∀ z ∈ ball (x : ℂ) r, HasDerivAt h (deriv h z) z := fun z hz => (h1.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hsub : ∀ y ∈ Ioo (x - r) (x + r), ∃ e > 0, ball (y : ℂ) e ⊆ ball (x : ℂ) r := fun y hy =>
    Metric.mem_nhds_iff.1 (isOpen_ball.mem_nhds (re_ball hy))
  have hpos : ∀ y ∈ Ioo (x - r) (x + r), 0 < (deriv h y).re ∧ (deriv h y).im = 0 := fun y hy => by
    obtain ⟨e, he, hes⟩ := hsub y hy
    have hne : deriv h y ≠ 0 := by
      refine InteractingSLE.Sec7.R5Lift.deriv_ne_zero_of_real_of_im_pos he (h1.mono hes) (fun z hz => h4 z (hes hz))
        (fun z hz => h3 z (hes hz.2) hz.1) fun hcst => ?_
      obtain ⟨e', he', hs'⟩ := Metric.mem_nhds_iff.1 (hcst.and (isOpen_ball.mem_nhds (mem_ball_self he)))
      have hz : (y : ℂ) + (e' / 2 : ℝ) * Complex.I ∈ ball (y : ℂ) e' := by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (half_pos he')]; linarith
      obtain ⟨k1, k2⟩ := hs' hz
      have k3 := h3 _ (hes k2) (by simp; linarith)
      rw [k1, h4 _ (re_ball hy) (by simp)] at k3
      exact lt_irrefl _ k3
    have hD : HasDerivAt (fun t : ℝ => h t) (deriv h y) y := (hdt _ (re_ball hy)).comp_ofReal
    have him : (deriv h y).im = 0 := by
      have a1 : HasDerivAt (fun t : ℝ => (h t).im) (deriv h y).im y := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt y hD
      have a2 : (fun t : ℝ => (h t).im) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [Ioo_mem_nhds hy.1 hy.2] with t ht using h4 _ (re_ball ht) (by simp)
      exact (a1.congr_of_eventuallyEq a2.symm).unique (hasDerivAt_const y (0 : ℝ))
    have hre : 0 ≤ (deriv h y).re := by
      have a1 : HasDerivAt (fun t : ℝ => (h t).re) (deriv h y).re y := (Complex.reCLM.hasFDerivAt).comp_hasDerivAt y hD
      rw [← a1.deriv]
      have a2 := h6.monotoneOn.derivWithin_nonneg (x := y)
      rwa [derivWithin_of_isOpen isOpen_Ioo hy] at a2
    refine ⟨lt_of_le_of_ne hre fun h0 => hne (Complex.ext h0.symm him), him⟩
  -- the derivative is continuous, so its argument is small near the real line
  have hcd : ContinuousOn (deriv h) (ball (x : ℂ) r) := (h1.deriv isOpen_ball).continuousOn
  have hsl : ∀ y ∈ Ioo (x - r) (x + r), deriv h y ∈ Complex.slitPlane := fun y hy => Complex.mem_slitPlane_iff.2 (Or.inl (hpos y hy).1)
  obtain ⟨r', hr', hrr', hs'⟩ : ∃ r' > 0, r' ≤ r ∧ ∀ z ∈ ball (x : ℂ) r', deriv h z ∈ Complex.slitPlane := by
    have hx : x ∈ Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
    have a1 := (hcd.continuousAt (ball_mem_nhds _ hr)).preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (hsl x hx))
    obtain ⟨r', b1, b2⟩ := Metric.mem_nhds_iff.1 a1
    exact ⟨min r' r, lt_min b1 hr, min_le_right _ _, fun z hz => b2 (ball_subset_ball (min_le_left _ _) hz)⟩
  have hsb : ball (x : ℂ) r' ⊆ ball (x : ℂ) r := ball_subset_ball hrr'
  -- the argument of the derivative of `G` in the upper half of the ball
  have hG : ∀ z ∈ ball (x : ℂ) r' ∩ H, ArgOf (π / 2 + (deriv h z).arg + (h z).re) (deriv G z) := fun z hz => by
    have e1 : G =ᶠ[𝓝 z] fun z => Complex.exp (Complex.I * h z) := by
      filter_upwards [(isOpen_ball.inter QuantumZipper.isOpen_H).mem_nhds hz] with w hw using (h2 w (hsb hw.1) (le_of_lt hw.2)).symm
    have e2 : HasDerivAt (fun z => Complex.exp (Complex.I * h z)) (Complex.exp (Complex.I * h z) * (Complex.I * deriv h z)) z :=
      ((hdt z (hsb hz.1)).const_mul Complex.I).cexp
    rw [e1.deriv_eq, e2.deriv]
    have a1 : ArgOf (h z).re (Complex.exp (Complex.I * h z)) := by
      have := argExp (Complex.I * h z)
      rwa [show (Complex.I * h z).im = (h z).re by simp] at this
    have a2 : ArgOf (π / 2) Complex.I := by
      have := argExp ((π / 2 : ℝ) * Complex.I)
      rw [show ((((π / 2 : ℝ) : ℂ) * Complex.I)).im = π / 2 by simp] at this
      rwa [show Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I by push_cast; exact Complex.exp_pi_div_two_mul_I] at this
    have a3 : ArgOf (deriv h z).arg (deriv h z) := N27_3Fin.argOf_arg (Complex.slitPlane_ne_zero (hs' z hz.1))
    have := N27_3Fin.argOf_mul a1 (N27_3Fin.argOf_mul a2 a3)
    rwa [show (h z).re + (π / 2 + (deriv h z).arg) = π / 2 + (deriv h z).arg + (h z).re by ring] at this
  have hac : ContinuousOn (fun z => (deriv h z).arg) (ball (x : ℂ) r') := fun z hz =>
    ((Complex.continuousAt_arg (hs' z hz)).comp ((hcd.continuousAt (isOpen_ball.mem_nhds (hsb hz))))).continuousWithinAt
  have hrc : ContinuousOn (fun z => (h z).re) (ball (x : ℂ) r') := Complex.continuous_re.comp_continuousOn (h1.continuousOn.mono hsb)
  obtain ⟨j, hj⟩ := N29_7Fin.arg_const (S := ball (x : ℂ) r' ∩ H) ((convex_ball _ _).inter N29_7Fin.convex_H).isPreconnected
    (x := β) (y := fun z => π / 2 + (deriv h z).arg + (h z).re) (hβ.1.mono inter_subset_right)
    (((continuousOn_const.add hac).add hrc).mono inter_subset_left) (fun z hz => hβ.2 z hz.2) hG
  refine ⟨r', hr', hrr'.trans hrρ, fun y => (h y).re + j * (2 * π), ?_, ?_, fun y hy => ⟨?_, ?_⟩⟩
  · refine ContinuousOn.add (hrc.comp Complex.continuous_ofReal.continuousOn fun y hy => re_ball hy) continuousOn_const
  · intro a ha b hb hab
    have hI : Ioo (x - r') (x + r') ⊆ Ioo (x - r) (x + r) := Ioo_subset_Ioo (by linarith) (by linarith)
    have := h6 (hI ha) (hI hb) hab
    simp only at this ⊢
    linarith
  · have hyb := hsb (re_ball hy)
    rw [← h2 _ hyb (by simp)]
    have e : h y = ((h y).re : ℂ) := Complex.ext (by simp) (by simp [h4 _ hyb (by simp)])
    conv_lhs => rw [e]
    unfold cis
    rw [show (((h y).re + j * (2 * π) : ℝ) : ℂ) * Complex.I = Complex.I * ((h y).re : ℂ) + j * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · have hyb := re_ball hy
    have hyI : y ∈ Ioo (x - r) (x + r) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have a0 : (deriv h y).arg = 0 := by
      rw [Complex.arg_eq_zero_iff]; exact ⟨(hpos y hyI).1.le, (hpos y hyI).2⟩
    have a1 : Tendsto (fun z => π / 2 + (deriv h z).arg + (h z).re + j * (2 * π)) (𝓝 (y : ℂ)) (𝓝 (π / 2 + (deriv h y).arg + (h y).re + j * (2 * π))) :=
      (((continuousOn_const.add hac).add hrc).add continuousOn_const).continuousAt (isOpen_ball.mem_nhds hyb)
    rw [a0] at a1
    have a2 := a1.mono_left (nhdsWithin_le_nhds (s := H))
    rw [show π / 2 + 0 + (h y).re + j * (2 * π) = (h y).re + j * (2 * π) + π / 2 by ring] at a2
    refine a2.congr' ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hyb)] with z hz hz' using (hj z ⟨hz', hz⟩).symm

/-- **The angle along an arc.** -/
theorem arc_lift (hc : ContinuousOn G {z | 0 ≤ z.im}) (hd : DifferentiableOn ℂ G H) (hm : MapsTo G H D) (hβ : Lift H G β) {L R : ℝ}
    (hC : ∀ y ∈ Ioo L R, G y ∈ circle) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioo L R) ∧ StrictMonoOn θ (Ioo L R) ∧
      ∀ y ∈ Ioo L R, G y = cis (θ y) ∧ Tendsto β (𝓝[H] (y : ℂ)) (𝓝 (θ y + π / 2)) := by
  have hNB : ∀ y : ℝ, (𝓝[H] (y : ℂ)).NeBot := IGBlueprint.Lib.N4_5X.nhdsWithin_QH_neBot
  have key : ∀ x ∈ Ioo L R, ∃ r > 0, Ioo (x - r) (x + r) ⊆ Ioo L R ∧ ∃ θ : ℝ → ℝ, ContinuousOn θ (Ioo (x - r) (x + r)) ∧
      StrictMonoOn θ (Ioo (x - r) (x + r)) ∧ ∀ y ∈ Ioo (x - r) (x + r), G y = cis (θ y) ∧ Tendsto β (𝓝[H] (y : ℂ)) (𝓝 (θ y + π / 2)) := by
    intro x hx
    have hρ : 0 < min (x - L) (R - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
    have hs : Ioo (x - min (x - L) (R - x)) (x + min (x - L) (R - x)) ⊆ Ioo L R :=
      Ioo_subset_Ioo (by linarith [min_le_left (x - L) (R - x)]) (by linarith [min_le_right (x - L) (R - x)])
    obtain ⟨r, a1, a2, θ, a3⟩ := arc_near hc hd hm hβ hρ fun y hy => hC y (hs hy)
    exact ⟨r, a1, (Ioo_subset_Ioo (by linarith) (by linarith)).trans hs, θ, a3⟩
  set θ : ℝ → ℝ := fun y => limUnder (𝓝[H] (y : ℂ)) β - π / 2 with hθ
  have hval : ∀ {y c : ℝ}, Tendsto β (𝓝[H] (y : ℂ)) (𝓝 (c + π / 2)) → θ y = c := fun {y c} h => by
    have := hNB y
    show limUnder _ β - π / 2 = c
    rw [h.limUnder_eq]; ring
  have hloc : ∀ x ∈ Ioo L R, ∃ r > 0, Ioo (x - r) (x + r) ⊆ Ioo L R ∧ ContinuousOn θ (Ioo (x - r) (x + r)) ∧
      StrictMonoOn θ (Ioo (x - r) (x + r)) := fun x hx => by
    obtain ⟨r, a1, a2, θ', b1, b2, b3⟩ := key x hx
    have e : EqOn θ θ' (Ioo (x - r) (x + r)) := fun y hy => hval (b3 y hy).2
    exact ⟨r, a1, a2, b1.congr e, b2.congr e.symm⟩
  have hcont : ContinuousOn θ (Ioo L R) := fun x hx => by
    obtain ⟨r, a1, -, a3, -⟩ := hloc x hx
    exact (a3.continuousAt (Ioo_mem_nhds (by linarith) (by linarith))).continuousWithinAt
  refine ⟨θ, hcont, ?_, fun y hy => ?_⟩
  · -- a locally strictly increasing function
    intro a ha b hb hab
    have hI : Icc a b ⊆ Ioo L R := fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb.2⟩
    by_contra hcon
    push Not at hcon
    -- the last maximum on the interval
    obtain ⟨m, hm1, hm2⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 hab.le) (hcont.mono hI)
    rcases eq_or_lt_of_le hm1.2 with h | h
    · -- the maximum at the right end is reached at the left end too
      obtain ⟨r, a1, -, -, a4⟩ := hloc a ha
      have hq : a + min (r / 2) (b - a) ∈ Icc a b := ⟨by linarith [lt_min (half_pos a1) (sub_pos.2 hab)], by linarith [min_le_right (r / 2) (b - a)]⟩
      have h1 := a4 (show a ∈ Ioo (a - r) (a + r) from ⟨by linarith, by linarith⟩)
        (show a + min (r / 2) (b - a) ∈ Ioo (a - r) (a + r) from ⟨by linarith [lt_min (half_pos a1) (sub_pos.2 hab)], by linarith [min_le_left (r / 2) (b - a)]⟩)
        (by linarith [lt_min (half_pos a1) (sub_pos.2 hab)])
      have h2 : θ (a + min (r / 2) (b - a)) ≤ θ m := hm2 hq
      rw [h] at h2; linarith
    · obtain ⟨r, a1, -, -, a4⟩ := hloc m (hI hm1)
      have hq : m + min (r / 2) (b - m) ∈ Icc a b := ⟨by linarith [hm1.1, lt_min (half_pos a1) (sub_pos.2 h)], by linarith [min_le_right (r / 2) (b - m)]⟩
      have h1 := a4 (show m ∈ Ioo (m - r) (m + r) from ⟨by linarith, by linarith⟩)
        (show m + min (r / 2) (b - m) ∈ Ioo (m - r) (m + r) from ⟨by linarith [lt_min (half_pos a1) (sub_pos.2 h)], by linarith [min_le_left (r / 2) (b - m)]⟩)
        (by linarith [lt_min (half_pos a1) (sub_pos.2 h)])
      have h2 : θ (m + min (r / 2) (b - m)) ≤ θ m := hm2 hq
      linarith
  · obtain ⟨r, a1, -, θ', -, -, b3⟩ := key y hy
    have h := b3 y ⟨by linarith, by linarith⟩
    rw [hval h.2]; exact h

end IGBlueprint.Lib.N66_3Fin
