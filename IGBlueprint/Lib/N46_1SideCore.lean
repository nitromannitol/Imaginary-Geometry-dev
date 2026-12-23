import IGBlueprint.Lib.N46_1SheetDefs
import IGBlueprint.Lib.N29_8FinMean
import IGBlueprint.Lib.N29_7FinCell
import IGBlueprint.Lib.N29_6FinBank
import Mathlib.Analysis.Calculus.Deriv.Star

/-! 46.1, piece D: the value of the flow-line field beside a wall, once the side is known. -/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N46_1

open MeasureTheory Set Filter Topology Metric
open scoped Real ComplexConjugate
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N29_7Fin IGBlueprint.Lib.N29_8Fin
open QuantumZipper (H)
open Complex (I)

theorem sc_argOf_exp (z : ℂ) : ArgOf z.im (Complex.exp z) := by
  refine ⟨Complex.exp_ne_zero _, ?_⟩
  unfold cis
  rw [Complex.norm_exp, Complex.ofReal_exp, ← Complex.exp_add, Complex.re_add_im]

theorem sc_argOf_mul {x y : ℝ} {z w : ℂ} (hz : ArgOf x z) (hw : ArgOf y w) :
    ArgOf (x + y) (z * w) := by
  refine ⟨mul_ne_zero hz.1 hw.1, ?_⟩
  have h1 : cis (x + y) = cis x * cis y := by
    unfold cis
    rw [← Complex.exp_add]
    push_cast
    ring_nf
  conv_lhs => rw [hz.2, hw.2]
  rw [h1, norm_mul]
  push_cast
  ring

theorem sc_argOf_pos {z : ℂ} (hr : 0 < z.re) (hi : z.im = 0) : ArgOf 0 z := by
  have hz : z = (z.re : ℂ) := Complex.ext rfl (by simp [hi])
  refine ⟨fun h => by simp [h] at hr, ?_⟩
  have h1 : cis 0 = 1 := by simp [cis]
  rw [h1, mul_one, hz, Complex.norm_real, Real.norm_of_nonneg hr.le]

theorem sc_ofReal_ball {ρ x : ℝ} : (x : ℂ) ∈ ball (0 : ℂ) ρ ↔ x ∈ Ioo (-ρ) ρ := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  rfl

/-- **The angle of a disk chart.** -/
theorem disk_angle {φ : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ φ (ball 0 ρ))
    (hi : InjOn φ (ball 0 ρ)) (hre : ∀ w ∈ ball (0 : ℂ) ρ, w.im = 0 → ‖φ w‖ = 1)
    (hup : ∀ w ∈ ball (0 : ℂ) ρ, 0 < w.im → ‖φ w‖ < 1) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 ρ) ∧ InjOn g (ball 0 ρ) ∧
      (∀ w ∈ ball (0 : ℂ) ρ, Complex.exp (I * g w) = φ w) ∧
      (∀ w ∈ ball (0 : ℂ) ρ, w.im = 0 → (g w).im = 0) ∧
      (∀ w ∈ ball (0 : ℂ) ρ, 0 < w.im → 0 < (g w).im) ∧
      StrictMonoOn (fun x : ℝ => (g x).re) (Ioo (-ρ) ρ) ∧
      ∀ x : ℝ, x ∈ Ioo (-ρ) ρ → (deriv g x).im = 0 ∧ 0 < (deriv g x).re := by
  have hB : IsOpen (ball (0 : ℂ) ρ) := isOpen_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  have hconj : ∀ w ∈ ball (0 : ℂ) ρ, conj w ∈ ball (0 : ℂ) ρ := fun w hw => by
    simpa using hw
  set F : ℂ → ℂ := fun w => φ w * conj (φ (conj w)) with hF
  have hFd : DifferentiableOn ℂ F (ball 0 ρ) := by
    intro w hw
    have h1 : DifferentiableAt ℂ φ w := hd.differentiableAt (hB.mem_nhds hw)
    have h2 : DifferentiableAt ℂ φ (conj w) := hd.differentiableAt (hB.mem_nhds (hconj w hw))
    have h3 : DifferentiableAt ℂ (conj ∘ φ ∘ conj) w := by
      simpa using h2.conj_conj
    exact (h1.mul h3).differentiableWithinAt
  have hreal : ∀ t : ℝ, (t : ℂ) ∈ ball (0 : ℂ) ρ → F t = 1 := fun t ht => by
    simp only [hF, Complex.conj_ofReal]
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hre _ ht (Complex.ofReal_im t)]
    norm_num
  have hF1 : EqOn F (fun _ => 1) (ball 0 ρ) := by
    refine (hFd.analyticOnNhd hB).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_ball _ _).isPreconnected h0 ?_
    have h1 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
          nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        simpa using ht
    refine h1.frequently (Eventually.frequently ?_)
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) ∈ ball (0 : ℂ) ρ :=
      (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero) (hB.mem_nhds h0)
    exact (h2.filter_mono nhdsWithin_le_nhds).mono fun t ht => hreal t ht
  have hne : ∀ w ∈ ball (0 : ℂ) ρ, φ w ≠ 0 := fun w hw h => by
    have h1 := hF1 hw
    simp only [hF, h, zero_mul] at h1
    exact zero_ne_one h1
  obtain ⟨ℓ, hℓc, hℓ⟩ := N29_5Fin.exists_log_convex (convex_ball (0 : ℂ) ρ) hB ⟨0, h0⟩
    hd.continuousOn hne
  have hℓd : DifferentiableOn ℂ ℓ (ball 0 ρ) := by
    intro w hw
    have h1 : ℓ =ᶠ[𝓝 w] fun z => ℓ w + Complex.log (φ z / φ w) := by
      have h2 : ∀ᶠ z in 𝓝 w, ℓ z ∈ ball (ℓ w) 1 :=
        (hℓc.continuousAt (hB.mem_nhds hw)).eventually (ball_mem_nhds (ℓ w) one_pos)
      filter_upwards [hB.mem_nhds hw, h2] with z hz hz2
      have h3 : Complex.exp (ℓ z - ℓ w) = φ z / φ w := by
        rw [Complex.exp_sub, hℓ z hz, hℓ w hw]
      have h4 := abs_le.1 (Complex.abs_im_le_norm (ℓ z - ℓ w))
      rw [mem_ball_iff_norm] at hz2
      have hpi := Real.pi_gt_three
      rw [← h3, Complex.log_exp (by linarith [h4.1]) (by linarith [h4.2])]
      ring
    have h5 : DifferentiableAt ℂ (fun z => ℓ w + Complex.log (φ z / φ w)) w := by
      refine (DifferentiableAt.clog ?_ ?_).const_add _
      · exact (hd.differentiableAt (hB.mem_nhds hw)).div_const _
      · rw [div_self (hne w hw)]
        exact Complex.one_mem_slitPlane
    exact (h5.congr_of_eventuallyEq h1).differentiableWithinAt
  set g : ℂ → ℂ := fun w => -I * ℓ w with hg
  have hgd : DifferentiableOn ℂ g (ball 0 ρ) := hℓd.const_mul _
  have hge : ∀ w ∈ ball (0 : ℂ) ρ, Complex.exp (I * g w) = φ w := fun w hw => by
    have h1 : I * g w = ℓ w := by
      simp only [hg]
      rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    rw [h1, hℓ w hw]
  have hnorm : ∀ w ∈ ball (0 : ℂ) ρ, ‖φ w‖ = Real.exp (-(g w).im) := fun w hw => by
    rw [← hge w hw, Complex.norm_exp, Complex.I_mul_re]
  have hgi : InjOn g (ball 0 ρ) := fun a ha b hb hab =>
    hi ha hb (by rw [← hge a ha, ← hge b hb, hab])
  have hg0 : ∀ w ∈ ball (0 : ℂ) ρ, w.im = 0 → (g w).im = 0 := fun w hw h => by
    have h1 := hre w hw h
    rw [hnorm w hw, Real.exp_eq_one_iff, neg_eq_zero] at h1
    exact h1
  have hg1 : ∀ w ∈ ball (0 : ℂ) ρ, 0 < w.im → 0 < (g w).im := fun w hw h => by
    have h1 := hup w hw h
    rw [hnorm w hw, Real.exp_lt_one_iff, neg_lt_zero] at h1
    exact h1
  have hder : ∀ x : ℝ, x ∈ Ioo (-ρ) ρ → (deriv g x).im = 0 ∧ 0 < (deriv g x).re := by
    intro x hx
    have hxB : (x : ℂ) ∈ ball (0 : ℂ) ρ := sc_ofReal_ball.2 hx
    have hD : HasDerivAt g (deriv g x) x := (hgd.differentiableAt (hB.mem_nhds hxB)).hasDerivAt
    have him : (deriv g x).im = 0 := by
      have h1 : HasDerivAt (fun y : ℝ => (g y).im) (deriv g x).im x :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hD.comp_ofReal
      have h2 : HasDerivAt (fun y : ℝ => (g y).im) 0 x := by
        refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        exact hg0 y (sc_ofReal_ball.2 hy) (Complex.ofReal_im y)
      exact h1.unique h2
    refine ⟨him, lt_of_le_of_ne ?_ fun h => ?_⟩
    · have hpath : HasDerivAt (fun z : ℂ => (x : ℂ) + z * I) I ((0 : ℝ) : ℂ) := by
        simpa using ((hasDerivAt_id (((0 : ℝ) : ℂ))).mul_const I).const_add (x : ℂ)
      have h1 : HasDerivAt (fun z : ℂ => g (x + z * I)) (deriv g x * I) ((0 : ℝ) : ℂ) := by
        have h2 : HasDerivAt g (deriv g x) ((x : ℂ) + ((0 : ℝ) : ℂ) * I) := by
          simpa using hD
        exact HasDerivAt.comp (h := fun z : ℂ => (x : ℂ) + z * I) ((0 : ℝ) : ℂ) h2 hpath
      have h3 : HasDerivAt (fun t : ℝ => (g (x + t * I)).im) (deriv g x * I).im 0 :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1.comp_ofReal
      have h4 : (deriv g x * I).im = (deriv g x).re := by simp
      rw [h4] at h3
      have h5 := (hasDerivAt_iff_tendsto_slope.1 h3).mono_left
        (nhdsWithin_mono (0 : ℝ) (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t ht => ne_of_gt ht))
      refine ge_of_tendsto h5 ?_
      have h6 : ∀ᶠ t : ℝ in 𝓝 0, (x : ℂ) + t * I ∈ ball (0 : ℂ) ρ := by
        have h7 : Continuous fun t : ℝ => (x : ℂ) + t * I := by fun_prop
        exact h7.tendsto' 0 (x : ℂ) (by simp) (hB.mem_nhds hxB)
      filter_upwards [h6.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht htp
      have htp' : (0 : ℝ) < t := htp
      have h8 : (g (x + ((0 : ℝ) : ℂ) * I)).im = 0 := by
        simpa using hg0 x hxB (Complex.ofReal_im x)
      have h9 : 0 < (g (x + t * I)).im := hg1 _ ht (by simpa using htp')
      rw [slope_def_field, h8, sub_zero, sub_zero]
      exact div_nonneg h9.le htp'.le
    · have h1 : deriv g x = 0 := Complex.ext h.symm him
      exact N29_5Fin.dslope_ne_zero hB hgd hgi hxB hxB (by rw [dslope_same, h1])
  refine ⟨g, hgd, hgi, hge, hg0, hg1, ?_, hder⟩
  have hD : ∀ x ∈ Ioo (-ρ) ρ, HasDerivAt (fun x : ℝ => (g x).re) (deriv g x).re x := fun x hx =>
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
      (hgd.differentiableAt (hB.mem_nhds (sc_ofReal_ball.2 hx))).hasDerivAt.comp_ofReal
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx => (hD x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  rw [(hD x hx).deriv]
  exact (hder x hx).2

/-- A real increasing angle has positive divided differences on real pairs. -/
theorem disk_dslope_pos {g : ℂ → ℂ} {ρ : ℝ} (hre : ∀ w ∈ ball (0 : ℂ) ρ, w.im = 0 → (g w).im = 0)
    (hm : StrictMonoOn (fun x : ℝ => (g x).re) (Ioo (-ρ) ρ))
    (hder : ∀ x : ℝ, x ∈ Ioo (-ρ) ρ → (deriv g x).im = 0 ∧ 0 < (deriv g x).re)
    {x y : ℝ} (hx : x ∈ Ioo (-ρ) ρ) (hy : y ∈ Ioo (-ρ) ρ) :
    ArgOf 0 (dslope g (x : ℂ) (y : ℂ)) := by
  have hr : ∀ t : ℝ, t ∈ Ioo (-ρ) ρ → g t = ((g t).re : ℂ) := fun t ht =>
    Complex.ext rfl (by
      rw [Complex.ofReal_im]
      exact hre _ (sc_ofReal_ball.2 ht) (Complex.ofReal_im t))
  by_cases h : x = y
  · subst h
    rw [dslope_same]
    exact sc_argOf_pos (hder x hx).2 (hder x hx).1
  · have h1 : (y : ℂ) ≠ x := fun e => h (Complex.ofReal_injective e).symm
    rw [dslope_of_ne _ h1, slope_def_field, hr x hx, hr y hy, ← Complex.ofReal_sub,
      ← Complex.ofReal_sub, ← Complex.ofReal_div]
    refine sc_argOf_pos ?_ (Complex.ofReal_im _)
    rw [Complex.ofReal_re]
    rcases lt_or_gt_of_ne h with h2 | h2
    · exact div_pos (sub_pos.2 (hm hx hy h2)) (sub_pos.2 h2)
    · exact div_pos_of_neg_of_neg (sub_neg.2 (hm hy hx h2)) (sub_neg.2 h2)

/-- A continuous logarithm has imaginary part a fixed number of turns on the real pairs. -/
theorem square_arg {q ℓ : ℂ × ℂ → ℂ} {ρ : ℝ} (hℓc : ContinuousOn ℓ (ball 0 ρ ×ˢ ball 0 ρ))
    (harg : ∀ p ∈ ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ, ArgOf (ℓ p).im (q p))
    (hpos : ∀ x y : ℝ, x ∈ Ioo (-ρ) ρ → y ∈ Ioo (-ρ) ρ → ArgOf 0 (q ((x : ℂ), (y : ℂ)))) :
    ∃ j : ℤ, ∀ x y : ℝ, x ∈ Ioo (-ρ) ρ → y ∈ Ioo (-ρ) ρ →
      (ℓ ((x : ℂ), (y : ℂ))).im = j * (2 * π) := by
  have hmem : ∀ a : ℝ × ℝ, a ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ →
      (((a.1 : ℂ), (a.2 : ℂ)) : ℂ × ℂ) ∈ ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ :=
    fun a ha => ⟨sc_ofReal_ball.2 ha.1, sc_ofReal_ball.2 ha.2⟩
  have hc : Continuous fun a : ℝ × ℝ => (((a.1 : ℂ), (a.2 : ℂ)) : ℂ × ℂ) :=
    (Complex.continuous_ofReal.comp continuous_fst).prodMk
      (Complex.continuous_ofReal.comp continuous_snd)
  have hcont : ContinuousOn (fun a : ℝ × ℝ => (ℓ ((a.1 : ℂ), (a.2 : ℂ))).im)
      (Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ) :=
    Complex.continuous_im.comp_continuousOn
      (hℓc.comp (f := fun a : ℝ × ℝ => (((a.1 : ℂ), (a.2 : ℂ)) : ℂ × ℂ)) hc.continuousOn hmem)
  have hconv : Convex ℝ (Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ) := (convex_Ioo _ _).prod (convex_Ioo _ _)
  have h1 : ∀ a ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ,
      ArgOf (ℓ ((a.1 : ℂ), (a.2 : ℂ))).im (q ((a.1 : ℂ), (a.2 : ℂ))) :=
    fun a ha => harg ((a.1 : ℂ), (a.2 : ℂ)) (hmem a ha)
  have h2 : ∀ a ∈ Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ, ArgOf 0 (q ((a.1 : ℂ), (a.2 : ℂ))) :=
    fun a ha => hpos a.1 a.2 ha.1 ha.2
  obtain ⟨j, hj⟩ := arg_const (S := Ioo (-ρ) ρ ×ˢ Ioo (-ρ) ρ)
    (x := fun a : ℝ × ℝ => (ℓ ((a.1 : ℂ), (a.2 : ℂ))).im) (y := fun _ : ℝ × ℝ => (0 : ℝ))
    (z := fun a : ℝ × ℝ => q ((a.1 : ℂ), (a.2 : ℂ))) hconv.isPreconnected hcont
    continuousOn_const h1 h2
  refine ⟨j, fun x y hx hy => ?_⟩
  have h3 := hj (x, y) ⟨hx, hy⟩
  simpa only [zero_add] using h3

/-- A continuous nonvanishing function on the square of a disk, positive on real pairs, has a
continuous argument which vanishes there. -/
theorem disk_arg {q : ℂ × ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hq : ContinuousOn q (ball 0 ρ ×ˢ ball 0 ρ))
    (hq0 : ∀ p ∈ ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ, q p ≠ 0)
    (hpos : ∀ x y : ℝ, x ∈ Ioo (-ρ) ρ → y ∈ Ioo (-ρ) ρ → ArgOf 0 (q ((x : ℂ), (y : ℂ)))) :
    ∃ B : ℂ × ℂ → ℝ, ContinuousOn B (ball 0 ρ ×ˢ ball 0 ρ) ∧
      (∀ p ∈ ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ, ArgOf (B p) (q p)) ∧
      ∀ x y : ℝ, x ∈ Ioo (-ρ) ρ → y ∈ Ioo (-ρ) ρ → B ((x : ℂ), (y : ℂ)) = 0 := by
  have hB : IsOpen (ball (0 : ℂ) ρ) := isOpen_ball
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) ρ := mem_ball_self hρ
  obtain ⟨ℓ, hℓc, hℓ⟩ := N29_5Fin.exists_log_convex (E := ℂ × ℂ)
    (W := ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ)
    ((convex_ball (0 : ℂ) ρ).prod (convex_ball (0 : ℂ) ρ)) (hB.prod hB) ⟨(0, 0), h0, h0⟩ hq hq0
  have harg : ∀ p ∈ ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ, ArgOf (ℓ p).im (q p) :=
    fun p hp => (congrArg (ArgOf (ℓ p).im) (hℓ p hp)).mp (sc_argOf_exp (ℓ p))
  obtain ⟨j, hj⟩ := square_arg (ρ := ρ) hℓc harg hpos
  refine ⟨fun p => (ℓ p).im - j * (2 * π),
    (Complex.continuous_im.comp_continuousOn hℓc).sub continuousOn_const, fun p hp => ?_,
    fun x y hx hy => ?_⟩
  · refine ⟨(harg p hp).1, ?_⟩
    have h1 : cis ((ℓ p).im - j * (2 * π)) = cis (ℓ p).im := by
      unfold cis
      have h2 : (((ℓ p).im - j * (2 * π) : ℝ) : ℂ) * I = (ℓ p).im * I - j * (2 * π * I) := by
        push_cast
        ring
      rw [h2, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I, div_one]
    rw [h1]
    exact (harg p hp).2
  · simp only [hj x y hx hy, sub_self]

/-- The turn of the divided differences of the angle, zero on real pairs. -/
theorem disk_turn {g : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hd : DifferentiableOn ℂ g (ball 0 ρ))
    (hi : InjOn g (ball 0 ρ)) (hre : ∀ w ∈ ball (0 : ℂ) ρ, w.im = 0 → (g w).im = 0)
    (hm : StrictMonoOn (fun x : ℝ => (g x).re) (Ioo (-ρ) ρ))
    (hder : ∀ x : ℝ, x ∈ Ioo (-ρ) ρ → (deriv g x).im = 0 ∧ 0 < (deriv g x).re) :
    ∃ B : ℂ × ℂ → ℝ, ContinuousOn B (ball 0 ρ ×ˢ ball 0 ρ) ∧
      (∀ p ∈ ball (0 : ℂ) ρ ×ˢ ball (0 : ℂ) ρ, ArgOf (B p) (dslope g p.1 p.2)) ∧
      ∀ x y : ℝ, x ∈ Ioo (-ρ) ρ → y ∈ Ioo (-ρ) ρ → B ((x : ℂ), (y : ℂ)) = 0 := by
  have hB : IsOpen (ball (0 : ℂ) ρ) := isOpen_ball
  exact disk_arg (q := fun p : ℂ × ℂ => dslope g p.1 p.2) hρ (N29_5Fin.continuousOn_dslope hB hd)
    (fun p hp => N29_5Fin.dslope_ne_zero hB hd hi hp.1 hp.2)
    (fun x y hx hy => disk_dslope_pos hre hm hder hx hy)

/-- **The value beside the wall**, given the side `b` of the half disk. -/
theorem side_core {e : PlaneRay} (h : Fine e) (hi : Function.Injective e.η) {p : Seed}
    (hp : p.good) {s r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) {φ : ℂ → ℂ}
    (hφd : DifferentiableOn ℂ φ (ball 0 ρ)) (hφi : InjOn φ (ball 0 ρ))
    (hφre : ∀ w ∈ ball (0 : ℂ) ρ, w.im = 0 → ‖φ w‖ = 1)
    (hφup : ∀ w ∈ ball (0 : ℂ) ρ, 0 < w.im → ‖φ w‖ < 1)
    {f : ℂ → ℂ} (hfc : ContinuousOn f (closure (halfDisk r)))
    (hchart : ∀ w ∈ halfDisk r, localCoord (e.inv s) (φ w) = Complex.exp (f w))
    {α : ℂ → ℝ} (hα : Lift (halfDisk r) f α)
    (hα0 : α (r / 2 * I) = (deriv f (r / 2 * I)).arg)
    {L : ℂ → ℂ → ℝ} (hL : PairLift (closure (halfDisk r)) f L)
    (hL0 : Tendsto (L (r / 2 * I)) (𝓝[closure (halfDisk r) \ {(r / 2 * I : ℂ)}] (r / 2 * I))
      (𝓝 (deriv f (r / 2 * I)).arg))
    {n : ℤ} (htime : ∀ x ∈ Ioo (-r) r, ∃ t < s, f x = deck n (e.tipLog t)) (b : Bool)
    (hwin : ∀ x ∈ Ioo (-r) r, ∀ θ t : ℝ, Complex.exp (I * θ) = φ x → Vis e s θ →
      Psi e s θ = e.tipLog t → f x = deck n (e.tipLog t) →
      if b then θ + e.U s ∈ Ioo (-(e.X s)) 0 else θ + e.U s ∈ Ioo 0 (2 * π - e.X s))
    {x₁ x₂ : ℝ} (h1 : x₁ ∈ Ioo (-r) r) (h2 : x₂ ∈ Ioo (-r) r) (h12 : x₁ < x₂)
    {t₁ t₂ : ℝ} (ht1 : f x₁ = deck n (e.tipLog t₁)) (ht2 : f x₂ = deck n (e.tipLog t₂))
    {x' : ℝ} (hx' : x' ∈ Ioo (-r) r) :
    Tendsto (fun w => (e.lifted p.ρ s).harmonic p.q p.C (φ w)
          + e.chartTerm p s (Complex.exp (f w)) - π / 2 * p.σ
          - (p.A + p.σ) * (f w).im - p.b * (f w).re - p.σ * α w)
      (𝓝[halfDisk r] (x' : ℂ))
      (𝓝 ((if b then -lam p.q else lam p.q - π * p.σ)
        + p.σ * (arc e (min t₁ t₂) (max t₁ t₂) - L x₁ x₂) + (-(π / 2) * p.σ - n * p.r))) := by
  have hρ : 0 < ρ := hr.trans hrρ
  have hsub : halfDisk r ⊆ ball (0 : ℂ) ρ := fun w hw => ball_subset_ball hrρ.le hw.2
  have hsubc : closure (halfDisk r) ⊆ ball (0 : ℂ) ρ := fun w hw =>
    closedBall_subset_ball hrρ (closure_minimal
      (fun z hz => ball_subset_closedBall hz.2) isClosed_closedBall hw)
  have hopen : IsOpen (halfDisk r) := H_open.inter isOpen_ball
  have hconv : Convex ℝ (halfDisk r) := convex_H.inter (convex_ball _ _)
  have hρr : ∀ x ∈ Ioo (-r) r, x ∈ Ioo (-ρ) ρ := fun x hx =>
    ⟨(neg_lt_neg hrρ).trans hx.1, hx.2.trans hrρ⟩
  -- points above a real point
  have hrise : ∀ x ∈ Ioo (-r) r, Tendsto (fun t : ℝ => (x : ℂ) + t * I) (𝓝[>] 0)
      (𝓝[halfDisk r] (x : ℂ)) := by
    intro x hx
    have hc : Continuous fun t : ℝ => (x : ℂ) + t * I := by fun_prop
    have h0 : Tendsto (fun t : ℝ => (x : ℂ) + t * I) (𝓝 0) (𝓝 (x : ℂ)) := hc.tendsto' 0 _ (by simp)
    refine tendsto_nhdsWithin_iff.2 ⟨h0.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [(h0.mono_left nhdsWithin_le_nhds).eventually
      (isOpen_ball.mem_nhds (sc_ofReal_ball.2 hx)), self_mem_nhdsWithin] with t ht htp
    refine ⟨?_, ht⟩
    change 0 < ((x : ℂ) + t * I).im
    simpa using htp
  have hxcl : ∀ x ∈ Ioo (-r) r, (x : ℂ) ∈ closure (halfDisk r) := fun x hx =>
    mem_closure_of_tendsto ((hrise x hx).mono_right nhdsWithin_le_nhds)
      (((tendsto_nhdsWithin_iff.1 (hrise x hx)).2).mono fun _ h => h)
  have hnb : ∀ x ∈ Ioo (-r) r, (𝓝[halfDisk r] (x : ℂ)).NeBot := fun x hx =>
    mem_closure_iff_nhdsWithin_neBot.1 (hxcl x hx)
  obtain ⟨g, hgd, hgi, hge, hg0, hg1, hgm, hder⟩ := disk_angle hρ hφd hφi hφre hφup
  obtain ⟨B, hBc, hBa, hB0⟩ := disk_turn hρ hgd hgi hg0 hgm hder
  have hgH : ∀ w ∈ halfDisk r, g w ∈ H := fun w hw => hg1 w (hsub hw) hw.1
  have hfd : ∀ w ∈ halfDisk r, DifferentiableAt ℂ f w := fun w hw =>
    differentiableAt_of_deriv_ne_zero (hα.2 w hw).1
  have hPd : ∀ y ∈ H, DifferentiableAt ℂ (Psi e s) y := fun y hy =>
    (Psi_diff h.gen s).differentiableAt (H_open.mem_nhds hy)
  -- the chart is the cover map of the angle, up to whole turns
  have hinv : ∀ y ∈ H, e.inv s (pt (Complex.exp (I * y))) = pt (Complex.exp (Psi e s y)) :=
    fun y hy => inv_exp h.gen (vis_of_pos h.gen s hy)
  have hexp : ∀ w ∈ halfDisk r, Complex.exp (f w - Psi e s (g w)) = 1 := by
    intro w hw
    have h3 : localCoord (e.inv s) (φ w) = Complex.exp (Psi e s (g w)) := by
      change value (e.inv s (pt (φ w))) = _
      rw [← hge w (hsub hw), hinv _ (hgH w hw)]
      rfl
    rw [Complex.exp_sub, ← hchart w hw, h3, div_self (Complex.exp_ne_zero _)]
  have hqc : ContinuousOn (fun w => f w - Psi e s (g w)) (halfDisk r) := fun w hw =>
    ((hfd w hw).continuousAt.sub ((hPd _ (hgH w hw)).continuousAt.comp
      (hgd.differentiableAt (isOpen_ball.mem_nhds (hsub hw))).continuousAt)).continuousWithinAt
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ w ∈ halfDisk r, f w = Psi e s (g w) + 2 * π * m * I := by
    obtain ⟨m, hm⟩ := arg_const hconv.isPreconnected
      (Complex.continuous_im.comp_continuousOn hqc) (continuousOn_const (c := (0 : ℝ)))
      (z := fun w => Complex.exp (f w - Psi e s (g w))) (fun w _ => sc_argOf_exp _)
      (fun w hw => sc_argOf_pos (by simp [hexp w hw]) (by simp [hexp w hw]))
    refine ⟨m, fun w hw => ?_⟩
    have h3 : (f w - Psi e s (g w)).re = 0 := by
      have h4 := congrArg norm (hexp w hw)
      rwa [Complex.norm_exp, norm_one, Real.exp_eq_one_iff] at h4
    have h5 : (f w - Psi e s (g w)).im = m * (2 * π) := by
      simpa using hm w hw
    have h6 : f w - Psi e s (g w) = 2 * π * m * I := by
      refine Complex.ext ?_ ?_
      · rw [h3]; simp
      · rw [h5]; simp; ring
    linear_combination h6
  set g' : ℂ → ℂ := fun w => g w + 2 * π * ((n - m : ℤ) : ℂ) with hg'
  have hsh : ∀ w, Psi e s (g' w) = Psi e s (g w) - 2 * π * ((n - m : ℤ) : ℂ) * I := fun w =>
    Psi_period e s (g w) (n - m)
  have hfP : ∀ w ∈ halfDisk r, f w = Psi e s (g' w) + 2 * π * n * I := by
    intro w hw
    rw [hsh, hm w hw]
    push_cast
    ring
  have hg'e : ∀ w ∈ ball (0 : ℂ) ρ, Complex.exp (I * g' w) = φ w := by
    intro w hw
    have h3 : I * g' w = I * g w + ((n - m : ℤ) : ℂ) * (2 * π * I) := by
      simp only [hg']
      ring
    rw [h3, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hge w hw]
  have hg'im : ∀ w, (g' w).im = (g w).im := fun w => by
    have h3 : (2 * π * ((n - m : ℤ) : ℂ)) = ((2 * π * ((n - m : ℤ) : ℝ) : ℝ) : ℂ) := by
      push_cast
      ring
    simp only [hg']
    rw [h3, Complex.add_im, Complex.ofReal_im, add_zero]
  have hg'H : ∀ w ∈ halfDisk r, g' w ∈ H := fun w hw => by
    change 0 < (g' w).im
    rw [hg'im]
    exact hgH w hw
  have hg'c : ContinuousOn g' (ball 0 ρ) := hgd.continuousOn.add continuousOn_const
  -- the real points
  set θ : ℝ → ℝ := fun x => (g' x).re with hθ
  have hθc : ∀ x ∈ Ioo (-r) r, g' x = (θ x : ℂ) := fun x hx =>
    Complex.ext rfl (by
      rw [Complex.ofReal_im, hg'im]
      exact hg0 _ (sc_ofReal_ball.2 (hρr x hx)) (Complex.ofReal_im x))
  have hθm : ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r, x < y → θ x < θ y := by
    intro x hx y hy hxy
    have h3 := hgm (hρr x hx) (hρr y hy) hxy
    have h4 : ∀ z : ℝ, θ z = (g z).re + 2 * π * ((n - m : ℤ) : ℝ) := fun z => by
      simp only [hθ, hg']
      simp
    rw [h4, h4]
    exact add_lt_add_of_lt_of_le h3 le_rfl
  have hθe : ∀ x ∈ Ioo (-r) r, Complex.exp (I * θ x) = φ x := fun x hx => by
    rw [← hθc x hx]
    exact hg'e _ (sc_ofReal_ball.2 (hρr x hx))
  have hθt : ∀ x ∈ Ioo (-r) r, Tendsto g' (𝓝[halfDisk r] (x : ℂ)) (𝓝 (θ x : ℂ)) := by
    intro x hx
    rw [← hθc x hx]
    exact ((hg'c.continuousAt (isOpen_ball.mem_nhds
      (sc_ofReal_ball.2 (hρr x hx)))).mono_left nhdsWithin_le_nhds)
  have hft : ∀ x ∈ Ioo (-r) r, Tendsto f (𝓝[halfDisk r] (x : ℂ)) (𝓝 (f x)) := fun x hx =>
    (hfc _ (hxcl x hx)).mono_left (nhdsWithin_mono _ subset_closure)
  have hvis : ∀ x ∈ Ioo (-r) r, Vis e s (θ x : ℂ) := by
    intro x hx
    have := hnb x hx
    refine ⟨by simp, ?_⟩
    have hφt : Tendsto (fun w => pt (φ w)) (𝓝[halfDisk r] (x : ℂ)) (𝓝 (pt (φ x))) :=
      (OnePoint.continuous_coe.tendsto _).comp
        ((hφd.continuousOn.continuousAt (isOpen_ball.mem_nhds
          (sc_ofReal_ball.2 (hρr x hx)))).mono_left nhdsWithin_le_nhds)
    have hdisc : ∀ᶠ w in 𝓝[halfDisk r] (x : ℂ), pt (φ w) ∈ IGBlueprint.disc := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact ⟨φ w, by simpa [D] using hφup w (hsub hw) hw.1, rfl⟩
    have hmem : pt (φ x) ∈ closure (IGBlueprint.disc) := mem_closure_of_tendsto hφt hdisc
    have h3 : Tendsto (fun w => e.inv s (pt (φ w))) (𝓝[halfDisk r] (x : ℂ))
        (𝓝 (e.inv s (pt (φ x)))) :=
      ((gen_disk h.gen s).1.2 _ hmem).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hφt, hdisc.mono fun w hw => subset_closure hw⟩)
    have h4 : Tendsto (fun w => e.inv s (pt (φ w))) (𝓝[halfDisk r] (x : ℂ))
        (𝓝 (pt (Complex.exp (f x)))) := by
      have h5 : Tendsto (fun w => pt (Complex.exp (f w))) (𝓝[halfDisk r] (x : ℂ))
          (𝓝 (pt (Complex.exp (f x)))) :=
        (OnePoint.continuous_coe.tendsto _).comp
          ((Complex.continuous_exp.tendsto _).comp (hft x hx))
      refine h5.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [← hg'e w (hsub hw), hinv _ (hg'H w hw), hfP w hw, Complex.exp_add,
        show (2 * (π : ℂ) * n * I) = n * (2 * π * I) by ring,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hθe x hx, tendsto_nhds_unique h3 h4]
    intro h6
    exact Complex.exp_ne_zero _ (OnePoint.coe_injective h6)
  have hPθ : ∀ x ∈ Ioo (-r) r, ∀ t : ℝ, f x = deck n (e.tipLog t) →
      Psi e s (θ x : ℂ) = e.tipLog t := by
    intro x hx t ht
    have := hnb x hx
    have h3 : Tendsto (fun w => Psi e s (g' w)) (𝓝[halfDisk r] (x : ℂ))
        (𝓝 (Psi e s (θ x : ℂ))) := by
      refine (Psi_cont h.gen (hvis x hx)).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hθt x hx, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact le_of_lt (hg'H w hw)
    have h4 : Tendsto (fun w => Psi e s (g' w)) (𝓝[halfDisk r] (x : ℂ))
        (𝓝 (f x - 2 * π * n * I)) := by
      refine ((hft x hx).sub_const _).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w hw
      rw [hfP w hw]
      ring
    rw [tendsto_nhds_unique h3 h4, ht]
    unfold deck fullTurn
    push_cast
    ring
  have htlt : ∀ x ∈ Ioo (-r) r, ∀ t : ℝ, f x = deck n (e.tipLog t) → t < s := by
    intro x hx t ht
    obtain ⟨t', ht', he⟩ := htime x hx
    have h3 : e.tipLog t = e.tipLog t' := by
      have h4 := ht.symm.trans he
      unfold deck at h4
      exact add_right_cancel h4
    rwa [h.line.inj h3]
  have hside : ∀ x ∈ Ioo (-r) r, ∀ t : ℝ, f x = deck n (e.tipLog t) →
      if b then θ x + e.U s ∈ Ioo (-(e.X s)) 0 else θ x + e.U s ∈ Ioo 0 (2 * π - e.X s) :=
    fun x hx t ht => hwin x hx (θ x) t (hθe x hx) (hvis x hx) (hPθ x hx t ht) ht
  -- the two times
  have hne12 : (x₂ : ℂ) ≠ x₁ := fun e' => h12.ne' (Complex.ofReal_injective e')
  have htne : t₁ ≠ t₂ := by
    intro e'
    have h3 := (hL.2 _ (hxcl x₁ h1) _ (hxcl x₂ h2) hne12.symm).1.1
    rw [ht1, ht2, e', sub_self, zero_div] at h3
    exact h3 rfl
  have hv1 := hvis x₁ h1
  have hv2 := hvis x₂ h2
  have hP1 := hPθ x₁ h1 t₁ ht1
  have hP2 := hPθ x₂ h2 t₂ ht2
  have hs1 := htlt x₁ h1 t₁ ht1
  have hs2 := htlt x₂ h2 t₂ ht2
  have hθ12 := hθm x₁ h1 x₂ h2 h12
  have htip : ∀ (x : ℝ) (t : ℝ), Vis e s (θ x : ℂ) → Psi e s (θ x : ℂ) = e.tipLog t →
      e.inv s (cpt (θ x)) = pt (e.η t) := fun x t hv hP => by
    rw [inv_cpt h.gen hv, hP, h.exp]
  have hcpt : ∀ t : ℝ, cpt (t + 2 * π) = cpt t := fun t => by
    have h5 : Complex.exp (I * ((t + 2 * π : ℝ) : ℂ)) = Complex.exp (I * (t : ℂ)) := by
      push_cast
      rw [mul_add, Complex.exp_add, show I * (2 * (π : ℂ)) = 2 * π * I by ring,
        Complex.exp_two_pi_mul_I, mul_one]
    rw [exp_real, exp_real] at h5
    exact congrArg pt h5
  have hno : ∀ c u : ℝ, c < u → u ≤ s → e.η u ≠ e.η c := fun c u hu _ e' => hu.ne' (hi e')
  have htr : ∀ t : ℝ, t ≤ s → e.η t ∈ e.trace s := fun t ht => Or.inr ⟨t, ht, rfl⟩
  have horder : if b then t₁ < t₂ else t₂ < t₁ := by
    have w1 := hside x₁ h1 t₁ ht1
    have w2 := hside x₂ h2 t₂ ht2
    cases b
    · simp only [Bool.false_eq_true, if_false] at w1 w2 ⊢
      obtain ⟨u, hu, hue⟩ := N29_6Fin.order_lower h.good (c := t₂) hs2.le (θ := θ x₂) (θ' := θ x₁) hθ12
        w2 w1 (htip x₂ t₂ hv2 hP2) (hno _) (htip x₁ t₁ hv1 hP1) (htr t₁ hs1.le)
      have := hu.1
      rw [hi hue] at this
      exact lt_of_le_of_ne this htne.symm
    · simp only [if_true] at w1 w2 ⊢
      obtain ⟨u, hu, hue⟩ := N29_6Fin.order_upper h.good (c := t₁) hs1.le (θ := θ x₁ + 2 * π)
        (θ' := θ x₂ + 2 * π) (by linarith)
        ⟨by linarith [w1.1], by linarith [w1.2]⟩ ⟨by linarith [w2.1], by linarith [w2.2]⟩
        (by rw [hcpt]; exact htip x₁ t₁ hv1 hP1) (hno _)
        (by rw [hcpt]; exact htip x₂ t₂ hv2 hP2) (htr t₂ hs2.le)
      have := hu.1
      rw [hi hue] at this
      exact lt_of_le_of_ne this htne
  -- the turn of the derivative
  have hΛ := Lam_spec h.gen s
  set Λ := Lam e s
  have hTp : ∀ w ∈ halfDisk r, ∀ w' ∈ halfDisk r, (g' w, g' w') ∈ Tp e s := fun w hw w' hw' =>
    Or.inl ⟨hg'H w hw, hg'H w' hw'⟩
  have hGc : ContinuousOn (fun q : ℂ × ℂ => Λ (g' q.1, g' q.2) + B q)
      (halfDisk r ×ˢ halfDisk r) := by
    refine ContinuousOn.add ?_ (hBc.mono (prod_mono hsub hsub))
    refine hΛ.cont.comp (f := fun q : ℂ × ℂ => (g' q.1, g' q.2)) ?_
      (fun q hq => hTp _ hq.1 _ hq.2)
    exact (hg'c.comp continuousOn_fst fun q hq => hsub hq.1).prodMk
      (hg'c.comp continuousOn_snd fun q hq => hsub hq.2)
  have hGa : ∀ w ∈ halfDisk r, ∀ w' ∈ halfDisk r,
      ArgOf (Λ (g' w, g' w') + B (w, w')) (dslope (Psi e s) (g' w) (g' w') * dslope g w w') :=
    fun w hw w' hw' => sc_argOf_mul (hΛ.arg _ (hTp w hw w' hw')) (hBa _ ⟨hsub hw, hsub hw'⟩)
  have hdf : ∀ w ∈ halfDisk r,
      deriv f w = dslope (Psi e s) (g' w) (g' w) * dslope g w w := by
    intro w hw
    have h3 : HasDerivAt g' (deriv g w) w :=
      ((hgd.differentiableAt (isOpen_ball.mem_nhds (hsub hw))).hasDerivAt).add_const _
    have h4 : HasDerivAt (fun z => Psi e s (g' z) + 2 * π * n * I)
        (deriv (Psi e s) (g' w) * deriv g w) w :=
      ((hPd _ (hg'H w hw)).hasDerivAt.comp w h3).add_const _
    have h5 : f =ᶠ[𝓝 w] fun z => Psi e s (g' z) + 2 * π * n * I := by
      filter_upwards [hopen.mem_nhds hw] with z hz using hfP z hz
    rw [dslope_same, dslope_same, h5.deriv_eq, h4.deriv]
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ w ∈ halfDisk r,
      α w = Λ (g' w, g' w) + B (w, w) + k * (2 * π) := by
    refine arg_const hconv.isPreconnected hα.1 (y := fun w => Λ (g' w, g' w) + B (w, w))
      (hGc.comp (f := fun w : ℂ => (w, w)) (by fun_prop) fun w hw => ⟨hw, hw⟩)
      (z := fun w => deriv f w) hα.2 fun w hw => ?_
    rw [hdf w hw]
    exact hGa w hw w hw
  -- the turn of the divided differences
  set a0 : ℂ := r / 2 * I with ha0
  have ha0' : a0 = ((r / 2 : ℝ) : ℂ) * I := by rw [ha0]; push_cast; ring
  have ha0m : a0 ∈ halfDisk r := by
    refine ⟨?_, ?_⟩
    · change 0 < a0.im
      rw [ha0']
      simpa using half_pos hr
    · rw [mem_ball_zero_iff, ha0', norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (half_pos hr).le]
      exact half_lt_self hr
  have hpairs : ∀ d : ℝ, d = 1 ∨ d = -1 → ∀ w ∈ halfDisk r, ∀ w' ∈ halfDisk r, w.im = w'.im →
      0 < d * (w'.re - w.re) → L w w' = Λ (g' w, g' w') + B (w, w') + k * (2 * π) := by
    intro d hd
    set C : Set (ℂ × ℂ) := (halfDisk r ×ˢ halfDisk r) ∩
      ({q | q.1.im = q.2.im} ∩ {q | 0 < d * (q.2.re - q.1.re)}) with hC
    have hCconv : Convex ℝ C := by
      refine (hconv.prod hconv).inter (Convex.inter ?_ ?_)
      · intro x hx y hy a b _ _ _
        simp only [mem_setOf_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          Complex.add_im, Complex.smul_im] at hx hy ⊢
        rw [hx, hy]
      · have h3 : IsLinearMap ℝ fun q : ℂ × ℂ => d * (q.2.re - q.1.re) := by
          refine ⟨fun x y => ?_, fun c x => ?_⟩
          · simp only [Prod.fst_add, Prod.snd_add, Complex.add_re]
            ring
          · simp only [Prod.smul_fst, Prod.smul_snd, Complex.smul_re, smul_eq_mul]
            ring
        exact convex_halfSpace_gt h3 0
    have hCne : ∀ q ∈ C, q.2 ≠ q.1 := fun q hq e' => by
      have h3 : 0 < d * (q.2.re - q.1.re) := hq.2.2
      rw [e', sub_self, mul_zero] at h3
      exact lt_irrefl _ h3
    have hCL : ContinuousOn (fun q : ℂ × ℂ => L q.1 q.2) C := by
      refine hL.1.comp (f := fun q : ℂ × ℂ => q) continuousOn_id fun q hq => ?_
      exact ⟨subset_closure hq.1.1, subset_closure hq.1.2, (hCne q hq).symm⟩
    obtain ⟨j, hj⟩ := arg_const hCconv.isPreconnected hCL
      (y := fun q => Λ (g' q.1, g' q.2) + B q) (hGc.mono inter_subset_left)
      (z := fun q => (f q.2 - f q.1) / (q.2 - q.1))
      (fun q hq => (hL.2 _ (subset_closure hq.1.1) _ (subset_closure hq.1.2) (hCne q hq).symm).1)
      (fun q hq => by
        have hw := hq.1.1
        have hw' := hq.1.2
        have h3 : g' q.2 - g' q.1 = g q.2 - g q.1 := by simp only [hg']; ring
        have h4 : g q.2 - g q.1 ≠ 0 := sub_ne_zero.2 fun e' =>
          hCne q hq (hgi (hsub hw') (hsub hw) e')
        have h5 : g' q.2 ≠ g' q.1 := fun e' => h4 (by rw [← h3, e', sub_self])
        have h6 : (f q.2 - f q.1) / (q.2 - q.1)
            = dslope (Psi e s) (g' q.1) (g' q.2) * dslope g q.1 q.2 := by
          rw [dslope_of_ne _ h5, dslope_of_ne _ (hCne q hq), slope_def_field, slope_def_field, h3,
            hfP _ hw', hfP _ hw, add_sub_add_right_eq_sub]
          rw [div_mul_div_cancel₀ h4]
        rw [h6]
        exact hGa _ hw _ hw')
    -- the constant is read at the base point
    have hjk : j = k := by
      have hmv : Tendsto (fun t : ℝ => a0 + (d * t : ℝ)) (𝓝[>] 0) (𝓝 a0) := by
        have hc : Continuous fun t : ℝ => a0 + (d * t : ℝ) := by fun_prop
        exact (hc.tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
      have hin : ∀ᶠ t : ℝ in 𝓝[>] 0, (a0, a0 + (d * t : ℝ)) ∈ C := by
        filter_upwards [hmv.eventually (hopen.mem_nhds ha0m), self_mem_nhdsWithin] with t ht htp
        refine ⟨⟨ha0m, ht⟩, by simp, ?_⟩
        have htp' : (0 : ℝ) < t := htp
        have h3 : d * ((a0 + (d * t : ℝ)).re - a0.re) = d * d * t := by
          rw [Complex.add_re, Complex.ofReal_re]
          ring
        change 0 < d * ((a0 + (d * t : ℝ)).re - a0.re)
        rw [h3]
        rcases hd with rfl | rfl <;> simpa using htp'
      have h3 : Tendsto (fun t : ℝ => L a0 (a0 + (d * t : ℝ))) (𝓝[>] 0)
          (𝓝 (deriv f a0).arg) := by
        refine hL0.comp (tendsto_nhdsWithin_iff.2 ⟨hmv, ?_⟩)
        filter_upwards [hin] with t ht
        exact ⟨subset_closure ht.1.2, hCne _ ht⟩
      have h4 : Tendsto (fun t : ℝ => Λ (g' a0, g' (a0 + (d * t : ℝ))) + B (a0, a0 + (d * t : ℝ)))
          (𝓝[>] 0) (𝓝 (Λ (g' a0, g' a0) + B (a0, a0))) :=
        (hGc.continuousAt ((hopen.prod hopen).mem_nhds
          (show (a0, a0) ∈ halfDisk r ×ˢ halfDisk r from ⟨ha0m, ha0m⟩))).tendsto.comp
          (tendsto_const_nhds.prodMk_nhds hmv)
      have h5 : Tendsto (fun t : ℝ => L a0 (a0 + (d * t : ℝ))) (𝓝[>] 0)
          (𝓝 (Λ (g' a0, g' a0) + B (a0, a0) + j * (2 * π))) := by
        refine (h4.add_const _).congr' ?_
        filter_upwards [hin] with t ht
        exact (hj _ ht).symm
      have h6 := tendsto_nhds_unique h3 h5
      have h7 := hk a0 ha0m
      rw [hα0] at h7
      have h8 : (j : ℝ) * (2 * π) = k * (2 * π) := by linarith
      exact_mod_cast mul_right_cancel₀ (by positivity) h8
    intro w hw w' hw' him hre
    have := hj (w, w') ⟨⟨hw, hw'⟩, him, hre⟩
    rwa [hjk] at this
  -- on the real axis
  have hLreal : ∀ d : ℝ, d = 1 ∨ d = -1 → ∀ x ∈ Ioo (-r) r, ∀ y ∈ Ioo (-r) r,
      0 < d * (y - x) → ∀ t t' : ℝ, t ≠ t' → Psi e s (θ x : ℂ) = e.tipLog t →
      Psi e s (θ y : ℂ) = e.tipLog t' → L x y = Λ ((θ x : ℂ), (θ y : ℂ)) + k * (2 * π) := by
    intro d hd x hx y hy hxy t t' htt hPx hPy
    have hyx : (x : ℂ) ≠ y := fun e' => by
      rw [Complex.ofReal_injective e', sub_self, mul_zero] at hxy
      exact lt_irrefl _ hxy
    have hx' := (hrise x hx)
    have hy' := (hrise y hy)
    have hin : ∀ᶠ u : ℝ in 𝓝[>] 0, (x : ℂ) + u * I ∈ halfDisk r ∧ (y : ℂ) + u * I ∈ halfDisk r :=
      ((tendsto_nhdsWithin_iff.1 hx').2).and ((tendsto_nhdsWithin_iff.1 hy').2)
    have hTxy : ((θ x : ℂ), (θ y : ℂ)) ∈ Tp e s :=
      Or.inr ⟨hvis x hx, hvis y hy, by
        simp only
        rw [hPx, hPy]
        exact fun e' => htt (h.line.inj e')⟩
    have h3 : Tendsto (fun u : ℝ => L ((x : ℂ) + u * I) ((y : ℂ) + u * I)) (𝓝[>] 0)
        (𝓝 (L x y)) := by
      have h4 : ContinuousWithinAt (Function.uncurry L)
          {z | z.1 ∈ closure (halfDisk r) ∧ z.2 ∈ closure (halfDisk r) ∧ z.1 ≠ z.2}
          ((x : ℂ), (y : ℂ)) := hL.1 _ ⟨hxcl x hx, hxcl y hy, hyx⟩
      refine h4.tendsto.comp (f := fun u : ℝ => ((x : ℂ) + u * I, (y : ℂ) + u * I))
        (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact (hx'.mono_right nhdsWithin_le_nhds).prodMk_nhds (hy'.mono_right nhdsWithin_le_nhds)
      · filter_upwards [hin] with u hu
        exact ⟨subset_closure hu.1, subset_closure hu.2, fun e' => hyx (add_right_cancel e')⟩
    have h5 : Tendsto (fun u : ℝ => Λ (g' ((x : ℂ) + u * I), g' ((y : ℂ) + u * I)))
        (𝓝[>] 0) (𝓝 (Λ ((θ x : ℂ), (θ y : ℂ)))) := by
      refine (hΛ.cont _ hTxy).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · exact ((hθt x hx).comp hx').prodMk_nhds ((hθt y hy).comp hy')
      · filter_upwards [hin] with u hu
        exact hTp _ hu.1 _ hu.2
    have h6 : Tendsto (fun u : ℝ => B ((x : ℂ) + u * I, (y : ℂ) + u * I)) (𝓝[>] 0)
        (𝓝 (B ((x : ℂ), (y : ℂ)))) := by
      have h7 : ContinuousAt B ((x : ℂ), (y : ℂ)) :=
        hBc.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds
          ⟨sc_ofReal_ball.2 (hρr x hx), sc_ofReal_ball.2 (hρr y hy)⟩)
      exact h7.tendsto.comp
        ((hx'.mono_right nhdsWithin_le_nhds).prodMk_nhds (hy'.mono_right nhdsWithin_le_nhds))
    rw [hB0 x y (hρr x hx) (hρr y hy)] at h6
    have h8 := (h5.add h6).add_const ((k : ℝ) * (2 * π))
    rw [add_zero] at h8
    refine tendsto_nhds_unique h3 (h8.congr' ?_)
    filter_upwards [hin] with u hu
    refine (hpairs d hd _ hu.1 _ hu.2 (by simp) ?_).symm
    simpa using hxy
  -- the constant of the two times
  have hC : arc e (min t₁ t₂) (max t₁ t₂) - L x₁ x₂
      = (if b then 0 else π) - k * (2 * π) := by
    cases b
    · simp only [Bool.false_eq_true, if_false] at horder ⊢
      have h3 := hLreal (-1) (Or.inr rfl) x₂ h2 x₁ h1 (by linarith) t₂ t₁ htne.symm hP2 hP1
      have h4 := Lam_old h horder hs1.le hv2 hv1 hP2 hP1
      have h5 : ((θ x₁ : ℂ) - (θ x₂ : ℂ)).arg = π := by
        rw [← Complex.ofReal_sub, Complex.arg_ofReal_of_neg (sub_neg.2 hθ12)]
      have h6 := (hL.2 _ (hxcl x₁ h1) _ (hxcl x₂ h2) hne12.symm).2
      rw [min_eq_right horder.le, max_eq_left horder.le, h6, h3]
      change Λ ((θ x₂ : ℂ), (θ x₁ : ℂ)) = arc e t₂ t₁ - ((θ x₁ : ℂ) - (θ x₂ : ℂ)).arg at h4
      rw [h4, h5]
      ring
    · simp only [if_true] at horder ⊢
      have h3 := hLreal 1 (Or.inl rfl) x₁ h1 x₂ h2 (by linarith) t₁ t₂ htne hP1 hP2
      have h4 := Lam_old h horder hs2.le hv1 hv2 hP1 hP2
      have h5 : ((θ x₂ : ℂ) - (θ x₁ : ℂ)).arg = 0 := by
        rw [← Complex.ofReal_sub, Complex.arg_ofReal_of_nonneg (sub_nonneg.2 hθ12.le)]
      rw [min_eq_left horder.le, max_eq_right horder.le, h3]
      change Λ ((θ x₁ : ℂ), (θ x₂ : ℂ)) = arc e t₁ t₂ - ((θ x₂ : ℂ) - (θ x₁ : ℂ)).arg at h4
      rw [h4, h5]
      ring
  -- the limit
  have hread : Tendsto (fun w => reading e p s (g' w)) (𝓝[halfDisk r] (x' : ℂ))
      (𝓝 (if b then -lam p.q else lam p.q)) := by
    obtain ⟨t, -, ht⟩ := htime x' hx'
    have w' := hside x' hx' t ht
    have h3 : Tendsto g' (𝓝[halfDisk r] (x' : ℂ)) (𝓝[H] (θ x' : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hθt x' hx', ?_⟩
      filter_upwards [self_mem_nhdsWithin] with w hw using hg'H w hw
    cases b
    · simp only [Bool.false_eq_true, if_false] at w' ⊢
      exact (reading_right h.gen hp w').comp h3
    · simp only [if_true] at w' ⊢
      exact (reading_left h.gen hp w').comp h3
  have hBt : Tendsto (fun w => B (w, w)) (𝓝[halfDisk r] (x' : ℂ)) (𝓝 0) := by
    have h3 : ContinuousAt B ((x' : ℂ), (x' : ℂ)) :=
      hBc.continuousAt ((isOpen_ball.prod isOpen_ball).mem_nhds
        ⟨sc_ofReal_ball.2 (hρr x' hx'), sc_ofReal_ball.2 (hρr x' hx')⟩)
    have h4 := h3.tendsto.comp ((continuous_id.prodMk continuous_id).tendsto (x' : ℂ))
    rw [hB0 x' x' (hρr x' hx') (hρr x' hx')] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have hr' : p.r = 2 * π * (p.A + p.σ) := by
    unfold Seed.A fullTurn
    field_simp
    ring
  have hfin := ((hread.sub_const ((p.A + p.σ) * (2 * π * n))).sub
    ((hBt.add_const ((k : ℝ) * (2 * π))).const_mul p.σ)).sub_const (π / 2 * p.σ)
  have hval : (if b then -lam p.q else lam p.q) - (p.A + p.σ) * (2 * π * n)
        - p.σ * (0 + k * (2 * π)) - π / 2 * p.σ
      = (if b then -lam p.q else lam p.q - π * p.σ)
        + p.σ * (arc e (min t₁ t₂) (max t₁ t₂) - L x₁ x₂) + (-(π / 2) * p.σ - n * p.r) := by
    rw [hC, hr']
    cases b <;> simp <;> ring
  rw [hval] at hfin
  refine hfin.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  have hP := ext_Psi h.gen s (hg'H w hw)
  have he : Complex.exp (f w) = Complex.exp (Psi e s (g' w)) := by
    rw [hfP w hw, Complex.exp_add, show (2 * (π : ℂ) * n * I) = n * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have him : (f w).im = (Psi e s (g' w)).im + 2 * π * n := by
    rw [hfP w hw]
    simp
  have hre : (f w).re = (Psi e s (g' w)).re := by
    rw [hfP w hw]
    simp
  have hrd : reading e p s (g' w)
      = (e.lifted p.ρ s).harmonic p.q p.C (φ w) + e.chartTerm p s (Complex.exp (f w))
        - (p.A + p.σ) * (Psi e s (g' w)).im - p.b * (Psi e s (g' w)).re
        - p.σ * Λ (g' w, g' w) := by
    unfold reading PlaneRay.extMean
    rw [hP.2, hg'e w (hsub hw), he]
  rw [hrd, hk w hw, him, hre]
  ring

end IGBlueprint.Lib.N46_1
