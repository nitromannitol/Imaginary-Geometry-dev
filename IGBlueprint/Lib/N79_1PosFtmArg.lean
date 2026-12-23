import IGBlueprint.Lib.N79_1PosFtmTur
import IGBlueprint.Lib.N79_1PosLanCht

/-! # `TubeMeanStep`: the limits of the argument on the two vertical edges

For the chart of `par_chart`: the argument is `-π/2` on the left edge, `π/2` on the part of the right edge from the positive reals and `-3π/2` on the
part from the negative reals (`Fine.left_lim`, `Fine.right_lim`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N79_1Pos.Ftm

open IGBlueprint IGBlueprint.Lib.N4_5

/-- The coordinate of a chart of the parallelogram. -/
structure Reg (s a m b : ℝ) (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F H
  cont : ContinuousOn F Hb
  inj : InjOn F Hb
  maps : ∀ z ∈ H, F z ∈ par s a m b
  zero : F 0 = mid a m 0
  inf : Tendsto F (cocompact ℂ ⊓ 𝓟 Hb) (𝓝 (mid a m s))
  ne : ∀ z ∈ Hb, F z ≠ mid a m s

variable {s a m b : ℝ} {f : SphereMap}

theorem reg_of (hf : ChordChart f (pt '' par s a m b) (pt (mid a m 0)) (pt (mid a m s))) (hinj : InjOn f (closure half)) :
    Reg s a m b (localCoord f) ∧ ∀ z ∈ Hb, pt (localCoord f z) = f (pt z) := by
  obtain ⟨⟨⟨h1, h2, hbij, hfc, hdiff⟩, hcont⟩, hf0, hfp⟩ := hf
  have hcl : ∀ z ∈ Hb, pt z ∈ closure half := fun z hz => pt_mem_closure_half hz
  have hpar : closure (pt '' par s a m b) ⊆ pt '' closure (par s a m b) :=
    closure_minimal (image_mono subset_closure) (((bounded_par).isCompact_closure).image OnePoint.continuous_coe).isClosed
  have hfin : ∀ z ∈ Hb, f (pt z) ≠ pole := fun z hz h => by
    have h3 : f (pt z) ∈ closure (f '' half) := (hcont.image_closure) (mem_image_of_mem f (hcl z hz))
    rw [hbij.image_eq] at h3
    obtain ⟨w, -, hw⟩ := hpar h3
    rw [h] at hw
    exact OnePoint.coe_ne_infty w hw
  have hpt : ∀ z ∈ Hb, pt (localCoord f z) = f (pt z) := fun z hz => pt_value' (hfin z hz)
  refine ⟨⟨fun z hz => (hdiff z (pt_mem_half hz) (hfin z (H_sub hz))).differentiableWithinAt, fun z hz => ?_, fun z hz w hw e => ?_, fun z hz => ?_,
    by show value (f (pt 0)) = _; rw [hf0]; rfl, ?_, fun z hz h => ?_⟩, hpt⟩
  · have h3 : ContinuousWithinAt (f ∘ pt) Hb z :=
      (hcont (pt z) (hcl z hz)).comp OnePoint.continuous_coe.continuousWithinAt fun w hw => hcl w hw
    exact ContinuousAt.comp_continuousWithinAt (g := value) (f := f ∘ pt) (continuousAt_value (hfin z hz)) h3
  · refine OnePoint.coe_injective (hinj (hcl z hz) (hcl w hw) ?_)
    have e' := congrArg pt e
    rwa [hpt z hz, hpt w hw] at e'
  · obtain ⟨w, hw, e⟩ := hbij.mapsTo (pt_mem_half hz)
    have : localCoord f z = w := by show value (f (pt z)) = w; rw [← e]; rfl
    rwa [this]
  · have h3 : Tendsto (fun z : ℂ => f (pt z)) (cocompact ℂ ⊓ 𝓟 Hb) (𝓝 (f pole)) := by
      refine (hcont pole pole_mem_closure_half).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · refine Tendsto.mono_left ?_ inf_le_left
        rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
      · exact eventually_inf_principal.2 (Eventually.of_forall hcl)
    rw [hfp] at h3
    exact (continuousAt_value (p := pt (mid a m s)) (OnePoint.coe_ne_infty _)).tendsto.comp h3
  · have h3 : f (pt z) = f pole := by rw [hfp, ← h]; exact (hpt z hz).symm
    exact OnePoint.coe_ne_infty _ (hinj (hcl _ hz) pole_mem_closure_half h3)

theorem Fine.injOn {A : ℂ → ℝ} {x₁ x₂ y₁ y₂ : ℝ} (h : Fine s a m b f A x₁ x₂ y₁ y₂) : InjOn f (closure half) := by
  refine N79_1PosLan.inj_ext h.chord ?_ convex_par bounded_par fun w hw => hw.1.1
  rintro ⟨w, hw, e⟩
  have e' : w = mid a m s := OnePoint.coe_injective e
  have := hw.1.2
  rw [e', mid_re] at this; exact lt_irrefl _ this

/-- The argument on a straight open piece of the boundary: `cis θ F` maps the piece into a horizontal line and the half-plane above it. -/
theorem edge_lim {F : ℂ → ℂ} {A : ℂ → ℝ} (hA : Lift H F A) (hd : DifferentiableOn ℂ F H) {I : Set ℝ} (hI : IsOpen I) (hIc : IsPreconnected I)
    (hc : ContinuousOn F (H ∪ (fun r : ℝ => (r : ℂ)) '' I)) (hi : InjOn F (H ∪ (fun r : ℝ => (r : ℂ)) '' I)) (θ c : ℝ)
    (hH : ∀ z ∈ H, c < (cis θ * F z).im) (hr : ∀ t ∈ I, (cis θ * F t).im = c) :
    ∃ k : ℤ, ∀ t ∈ I, Tendsto A (𝓝[H] (t : ℂ)) (𝓝 (-θ + k * (2 * π))) := by
  have hcz : cis θ ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨B, hB, hB0⟩ := exists_lift_calibrated (F := fun z => cis θ * F z - c * Complex.I) (I := I) ((hd.const_mul _).sub_const _)
    (fun z hz => by
      show 0 < (cis θ * F z - c * Complex.I).im
      have := hH z hz
      simp only [Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]; linarith) hI hIc
    ((continuousOn_const.mul hc).sub continuousOn_const) (fun z hz w hw e => hi hz hw (mul_left_cancel₀ hcz (sub_left_injective e))) fun t ht => by
      simp only [Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, hr t ht, sub_self]
  have hBA : ∀ z ∈ H, ∃ k : ℤ, A z - (B z - θ) = k * (2 * π) := fun z hz => by
    have h1 : deriv (fun z => cis θ * F z - c * Complex.I) z = cis θ * deriv F z :=
      ((((hd z hz).differentiableAt (isOpen_QH.mem_nhds hz)).hasDerivAt.const_mul (cis θ)).sub_const _).deriv
    have h2 := hB.2 z hz
    rw [h1] at h2
    have h3 := argOf_rot h2 (-θ)
    have h4 : cis (-θ) * (cis θ * deriv F z) = deriv F z := by
      rw [← mul_assoc]; unfold cis; rw [← Complex.exp_add]; push_cast; simp
    rw [h4, ← sub_eq_add_neg] at h3
    exact N79_2.argOf_sub (hA.2 z hz) h3
  have hIH : (Complex.I : ℂ) ∈ H := by show 0 < (Complex.I : ℂ).im; simp
  obtain ⟨k, hk⟩ := hBA _ hIH
  refine ⟨k, fun t ht => ?_⟩
  have h5 := ((hB0 t ht).sub_const θ).add_const ((k : ℝ) * (2 * π))
  rw [zero_sub] at h5
  refine h5.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have := two_pi_const isPreconnected_QH (hA.1.sub (hB.1.sub continuousOn_const)) hBA hz hIH
  simp only [Pi.sub_apply] at this
  linarith

theorem cis_half : cis (π / 2) = Complex.I := by
  unfold cis; push_cast; exact Complex.exp_pi_div_two_mul_I

theorem cis_neg_half : cis (-(π / 2)) = -Complex.I := by
  unfold cis
  rw [show ((-(π / 2) : ℝ) : ℂ) * Complex.I = -(π / 2 * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]

theorem real_sub (I : Set ℝ) : H ∪ (fun r : ℝ => (r : ℂ)) '' I ⊆ Hb := by
  rintro z (hz | ⟨r, -, rfl⟩)
  · exact H_sub hz
  · simp

section edges
variable {A : ℂ → ℝ} {x₁ x₂ y₁ y₂ : ℝ}

theorem Fine.reg (h : Fine s a m b f A x₁ x₂ y₁ y₂) : Reg s a m b (localCoord f) := (reg_of h.chord (Fine.injOn h)).1

/-- **The left edge.** -/
theorem Fine.left_lim (h : Fine s a m b f A x₁ x₂ y₁ y₂) {x : ℝ} (hx : x ∈ Ioo (-y₁) x₁) : Tendsto A (𝓝[H] (x : ℂ)) (𝓝 (-(π / 2))) := by
  have R := Fine.reg h
  have h0 : (0 : ℝ) ∈ Ioo (-y₁) x₁ := ⟨by linarith [h.hy.1], h.hx.1⟩
  obtain ⟨k, hk⟩ := edge_lim h.lift R.diff (I := Ioo (-y₁) x₁) isOpen_Ioo isPreconnected_Ioo (R.cont.mono (real_sub _)) (R.inj.mono (real_sub _))
    (π / 2) 0 (fun z hz => by rw [cis_half, Complex.I_mul_im]; exact (R.maps z hz).1.1) fun t ht => by
      rw [cis_half, Complex.I_mul_im]
      rcases lt_trichotomy t 0 with h1 | rfl | h1
      · exact h.high₁ t h1 ht.1
      · rw [Complex.ofReal_zero, R.zero, mid_re]
      · exact h.low₁ t h1 ht.2
  have := half_neBot 0
  have h1 := hk 0 h0
  rw [Complex.ofReal_zero] at h1 this
  have h2 := tendsto_nhds_unique h1 h.start
  have h3 := hk x hx
  rwa [h2] at h3

/-- **The right edge.** -/
theorem Fine.right_lim (h : Fine s a m b f A x₁ x₂ y₁ y₂) :
    (∀ x : ℝ, x₂ < x → Tendsto A (𝓝[H] (x : ℂ)) (𝓝 (π / 2))) ∧ ∀ x : ℝ, x < -y₂ → Tendsto A (𝓝[H] (x : ℂ)) (𝓝 (-(3 * π / 2))) := by
  have R := Fine.reg h
  have key : ∀ I : Set ℝ, IsOpen I → IsPreconnected I → (∀ t ∈ I, (localCoord f t).re = s) →
      ∃ k : ℤ, ∀ t ∈ I, Tendsto A (𝓝[H] (t : ℂ)) (𝓝 (π / 2 + k * (2 * π))) := fun I hI hIc hr => by
    have := edge_lim h.lift R.diff hI hIc (R.cont.mono (real_sub _)) (R.inj.mono (real_sub _))
      (-(π / 2)) (-s) (fun z hz => by
        rw [cis_neg_half, neg_mul, Complex.neg_im, Complex.I_mul_im]; exact neg_lt_neg (R.maps z hz).1.2) fun t ht => by
        rw [cis_neg_half, neg_mul, Complex.neg_im, Complex.I_mul_im, hr t ht]
    simpa only [neg_neg] using this
  have hx2 : 0 < x₂ := h.hx.1.trans h.hx.2
  have hy2 : 0 < y₂ := h.hy.1.trans h.hy.2
  have hl : ∀ z ∈ H, (localCoord f 0).re < (localCoord f z).re := fun z hz => by rw [R.zero, mid_re]; exact (R.maps z hz).1.1
  constructor
  · intro x hx
    obtain ⟨k, hk⟩ := key (Ioi x₂) isOpen_Ioi isPreconnected_Ioi fun t ht => h.low₃ t ht
    have h1 := (turn_eq R.diff (R.inj.mono H_sub) h.lift R.cont h.start (hx2.trans hx).ne' (hk x hx) hl
      fun z hz => by rw [h.low₃ x hx]; exact (R.maps z hz).1.2).1 (hx2.trans hx)
    have := hk x hx
    rwa [h1, Int.cast_zero, zero_mul, add_zero] at this
  · intro x hx
    have hx0 : x < 0 := by linarith
    obtain ⟨k, hk⟩ := key (Iio (-y₂)) isOpen_Iio isPreconnected_Iio fun t ht => h.high₃ t ht
    have h1 := (turn_eq R.diff (R.inj.mono H_sub) h.lift R.cont h.start hx0.ne (hk x hx) hl
      fun z hz => by rw [h.high₃ x hx]; exact (R.maps z hz).1.2).2 hx0
    have := hk x hx
    rw [h1] at this
    convert this using 2
    push_cast; ring

/-- Near infinity the argument is bounded. -/
theorem Fine.inf_bound (h : Fine s a m b f A x₁ x₂ y₁ y₂) : ∃ R C : ℝ, ∀ z ∈ H, R < ‖z‖ → |A z| ≤ C := by
  classical
  have R := Fine.reg h
  set F := localCoord f
  set G : ℂ → ℂ := fun ζ => if ζ = 0 then mid a m s else F (-ζ⁻¹) with hG
  have hG1 : ∀ ζ, ζ ≠ 0 → G ζ = F (-ζ⁻¹) := fun ζ hζ => by simp only [hG, ite_eq_right hζ]
  have hinv : ∀ ζ ∈ Hb, -ζ⁻¹ ∈ Hb := fun ζ hζ => by
    show 0 ≤ (-ζ⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]; exact div_nonneg hζ (Complex.normSq_nonneg _)
  have hne : ∀ ζ ∈ H, ζ ≠ 0 := by rintro ζ hζ rfl; have : 0 < (0 : ℂ).im := hζ; simp at this
  have hinvH : ∀ ζ ∈ H, -ζ⁻¹ ∈ H := fun ζ hζ => by
    show 0 < (-ζ⁻¹).im
    rw [Complex.neg_im, Complex.inv_im, neg_div, neg_neg]; exact div_pos hζ (Complex.normSq_pos.2 (hne ζ hζ))
  have hder : ∀ ζ ∈ H, HasDerivAt G (deriv F (-ζ⁻¹) * (ζ ^ 2)⁻¹) ζ := fun ζ hζ => by
    have h1 := ((R.diff _ (hinvH ζ hζ)).differentiableAt (isOpen_QH.mem_nhds (hinvH ζ hζ))).hasDerivAt
    have h2 : HasDerivAt (fun ζ : ℂ => -ζ⁻¹) ((ζ ^ 2)⁻¹) ζ := by
      have := (hasDerivAt_inv (hne ζ hζ)).neg
      rw [neg_neg] at this; exact this
    refine (h1.comp ζ h2).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds (hne ζ hζ)] with w hw using hG1 w hw
  have hslit : ∀ ζ ∈ H, ζ ∈ Complex.slitPlane := fun ζ hζ => Or.inr (ne_of_gt hζ)
  set B : ℂ → ℝ := fun ζ => A (-ζ⁻¹) - 2 * ζ.arg with hB
  have hlift : Lift H G B := by
    refine ⟨(h.lift.1.comp (continuousOn_id.inv₀ hne).neg fun ζ hζ => hinvH ζ hζ).sub (continuousOn_const.mul fun ζ hζ =>
      (Complex.continuousAt_arg (hslit ζ hζ)).continuousWithinAt), fun ζ hζ => ?_⟩
    rw [(hder ζ hζ).deriv]
    obtain ⟨h1, h2⟩ := h.lift.2 _ (hinvH ζ hζ)
    have h3 := hne ζ hζ
    refine ⟨mul_ne_zero h1 (inv_ne_zero (pow_ne_zero 2 h3)), ?_⟩
    have h4 : ζ = (‖ζ‖ : ℂ) * cis ζ.arg := (Complex.norm_mul_exp_arg_mul_I ζ).symm
    have h5 : cis (B ζ) = cis (A (-ζ⁻¹)) * (cis ζ.arg ^ 2)⁻¹ := by
      simp only [hB, cis]
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; push_cast; ring
    have h6 : (ζ ^ 2)⁻¹ = ((‖ζ‖ : ℂ) ^ 2)⁻¹ * (cis ζ.arg ^ 2)⁻¹ := by
      conv_lhs => rw [h4]
      rw [mul_pow, mul_inv]
    rw [h5, norm_mul, norm_inv, norm_pow]
    push_cast
    conv_lhs => rw [h2, h6]
    ring
  set ε : ℝ := min x₂⁻¹ y₂⁻¹ with hε
  have hx2 : 0 < x₂ := h.hx.1.trans h.hx.2
  have hy2 : 0 < y₂ := h.hy.1.trans h.hy.2
  have hε0 : 0 < ε := lt_min (inv_pos.2 hx2) (inv_pos.2 hy2)
  have hcG : ContinuousOn G Hb := by
    intro ζ hζ
    rcases eq_or_ne ζ 0 with rfl | h0
    · rw [← continuousWithinAt_sdiff_self]
      have h1 : Tendsto (fun ζ : ℂ => -ζ⁻¹) (𝓝[Hb \ {0}] 0) (cocompact ℂ ⊓ 𝓟 Hb) := by
        refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
        · have h2 : Tendsto (fun ζ : ℂ => ζ⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) := tendsto_inv₀_nhdsNE_zero
          rw [← Metric.cobounded_eq_cocompact]
          exact (tendsto_neg_cobounded.comp h2).mono_left (nhdsWithin_mono _ fun x hx => hx.2)
        · filter_upwards [self_mem_nhdsWithin] with w hw using hinv w hw.1
      have h3 : G 0 = mid a m s := by simp [hG]
      show Tendsto G _ (𝓝 (G 0))
      rw [h3]
      refine (R.inf.comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw using (hG1 w hw.2).symm
    · have h1 : ContinuousWithinAt (fun ζ => F (-ζ⁻¹)) Hb ζ :=
        ContinuousWithinAt.comp (g := F) (t := Hb) (R.cont _ (hinv ζ hζ)) (continuousWithinAt_id.inv₀ h0).neg hinv
      refine h1.congr_of_eventuallyEq ?_ (hG1 ζ h0)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)] with w hw using hG1 w hw
  have hiG : InjOn G Hb := by
    intro z hz w hw e
    rcases eq_or_ne z 0 with rfl | h1 <;> rcases eq_or_ne w 0 with rfl | h2
    · rfl
    · rw [hG1 w h2] at e; exact absurd (by rw [← e]; simp [hG]) (R.ne _ (hinv w hw))
    · rw [hG1 z h1] at e; exact absurd (by rw [e]; simp [hG]) (R.ne _ (hinv z hz))
    · rw [hG1 z h1, hG1 w h2] at e
      exact inv_injective (neg_injective (R.inj (hinv z hz) (hinv w hw) e))
  obtain ⟨k, hk⟩ := edge_lim hlift (fun ζ hζ => (hder ζ hζ).differentiableAt.differentiableWithinAt) (I := Ioo (-ε) ε) isOpen_Ioo isPreconnected_Ioo
    (hcG.mono (real_sub _)) (hiG.mono (real_sub _)) (-(π / 2)) (-s) (fun z hz => by
        rw [cis_neg_half, neg_mul, Complex.neg_im, Complex.I_mul_im, hG1 z (hne z hz)]; exact neg_lt_neg (R.maps _ (hinvH z hz)).1.2) fun t ht => by
        rw [cis_neg_half, neg_mul, Complex.neg_im, Complex.I_mul_im]
        congr 1
        rcases lt_trichotomy t 0 with h1 | rfl | h1
        · rw [hG1 _ (Complex.ofReal_ne_zero.2 h1.ne), ← Complex.ofReal_inv, ← Complex.ofReal_neg]
          refine h.low₃ _ ?_
          rw [← inv_neg]
          refine (lt_inv_comm₀ hx2 (by linarith)).2 ?_
          linarith [ht.1, min_le_left x₂⁻¹ y₂⁻¹]
        · simp [hG, mid_re]
        · rw [hG1 _ (Complex.ofReal_ne_zero.2 h1.ne'), ← Complex.ofReal_inv, ← Complex.ofReal_neg]
          refine h.high₃ _ (neg_lt_neg ?_)
          refine (lt_inv_comm₀ hy2 h1).2 ?_
          linarith [ht.2, min_le_right x₂⁻¹ y₂⁻¹]
  have h1 := hk 0 ⟨neg_lt_zero.2 hε0, hε0⟩
  rw [Complex.ofReal_zero] at h1
  set L : ℝ := -(-(π / 2)) + k * (2 * π)
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhdsWithin_iff.1 (h1 (Metric.ball_mem_nhds L one_pos))
  refine ⟨δ⁻¹, |L| + 1 + 2 * π, fun z hz hzn => ?_⟩
  have hz0 := hne z hz
  have h2 : |B (-z⁻¹) - L| < 1 := by
    have : B (-z⁻¹) ∈ Metric.ball L 1 := hb ⟨by
      rw [mem_ball_zero_iff, norm_neg, norm_inv]; exact inv_lt_of_inv_lt₀ hδ hzn, hinvH z hz⟩
    rwa [Metric.mem_ball, Real.dist_eq] at this
  have h3 : A z = B (-z⁻¹) + 2 * (-z⁻¹).arg := by
    simp only [hB, inv_neg, inv_inv, neg_neg]; ring
  have h4 := Complex.abs_arg_le_pi (-z⁻¹)
  rw [abs_le] at h4 ⊢
  rw [abs_lt] at h2
  have h5 := neg_abs_le L
  have h6 := le_abs_self L
  constructor <;> linarith [h2.1, h2.2, h4.1, h4.2]

end edges

end IGBlueprint.Lib.N79_1Pos.Ftm
