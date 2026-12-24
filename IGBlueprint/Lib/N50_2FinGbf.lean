import IGBlueprint.Lib.N50_2FinGbe

/-!
# Node 50.2, `LaterStep` and `InnerStep`: the common disk far away

`Crd.far_real`: on a shore on which the chart is real up to infinity, the lift of the secants of the common disk is zero on the diagonal.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Bornology
open scoped Real Classical

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin IGBlueprint.Lib.N57_2Fin
open IGBlueprint.Lib.N47_2FinLaw (br ar0 Path01 cl_iff isOpen_H convex_H)
open IGBlueprint.Lib.N59_2Fin (RH)
open IGBlueprint.Lib.N47_4Fin (dg)

theorem sg_sq (s : Side) : s.sign * s.sign = 1 := by cases s <;> norm_num [Side.sign]

theorem sg_abs (s : Side) : |s.sign| = 1 := by cases s <;> norm_num [Side.sign]

/-- An angle which keeps a positive cosine stays in the first sheet. -/
theorem angle_stay {Q : Set ℝ} (hQ : IsPreconnected Q) {θ : ℝ → ℝ} (hc : ContinuousOn θ Q) (hp : ∀ x ∈ Q, 0 < Real.cos (θ x)) {a b : ℝ} (ha : a ∈ Q)
    (hb : b ∈ Q) (h0 : |θ a| < π / 2) : |θ b| < π / 2 := by
  have hI := hQ.image θ hc
  have ma : θ a ∈ θ '' Q := ⟨a, ha, rfl⟩
  have mb : θ b ∈ θ '' Q := ⟨b, hb, rfl⟩
  rw [abs_lt] at h0 ⊢
  refine ⟨?_, ?_⟩
  · by_contra h
    obtain ⟨x, hx, e⟩ := hI.Icc_subset mb ma ⟨not_lt.1 h, h0.1.le⟩
    have := hp x hx
    rw [e, Real.cos_neg, Real.cos_pi_div_two] at this
    exact lt_irrefl _ this
  · by_contra h
    obtain ⟨x, hx, e⟩ := hI.Icc_subset ma mb ⟨h0.2.le, not_lt.1 h⟩
    have := hp x hx
    rw [e, Real.cos_pi_div_two] at this
    exact lt_irrefl _ this

theorem argOf_cos {x : ℝ} {z : ℂ} (h : ArgOf x z) : z.re = ‖z‖ * Real.cos x := by
  have h1 := congrArg Complex.re h.2
  unfold cis at h1
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at h1
  exact h1

theorem argOf_sin {x : ℝ} {z : ℂ} (h : ArgOf x z) : z.im = ‖z‖ * Real.sin x := by
  have h1 := congrArg Complex.im h.2
  unfold cis at h1
  rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at h1
  exact h1

/-- An argument in the first sheet of a real number is zero. -/
theorem argOf_zero {x : ℝ} {z : ℂ} (h : ArgOf x z) (hi : z.im = 0) (hx : |x| < π / 2) : x = 0 := by
  have h1 := argOf_sin h
  rw [hi] at h1
  have h2 : Real.sin x = 0 := by
    rcases mul_eq_zero.1 h1.symm with h3 | h3
    · exact absurd (norm_eq_zero.1 h3) h.1
    · exact h3
  rw [abs_lt] at hx
  exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).1 h2

/-- The shore of the side `s` beyond `X₀` is real, and the chart is increasing there. -/
structure Shore (g : ℂ → ℂ) (s : Side) (X₀ : ℝ) : Prop where
  real : ∀ x : ℝ, X₀ < s.sign * x → (g x).im = 0
  mono : ∀ x y : ℝ, X₀ < s.sign * x → X₀ < s.sign * y → x < y → (g x).re < (g y).re

variable {W : Side → ℝ → ℂ} {t : Side → ℝ} {g : ℂ → ℂ} {ρ : ℂ → ℂ → ℝ} {s : Side} {X₀ : ℝ}

theorem Shore.eq (k : Shore g s X₀) {x : ℝ} (hx : X₀ < s.sign * x) : g x = ((g x).re : ℂ) := Complex.ext rfl (by simp [k.real x hx])

theorem ray_far (s : Side) : Tendsto (fun u : ℝ => ((s.sign * u : ℝ) : ℂ)) atTop (cobounded ℂ ⊓ 𝓟 (closure H)) := by
  refine tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 ?_, tendsto_principal.2 (Eventually.of_forall fun u => real_cl' _)⟩
  have : (fun u : ℝ => ‖((s.sign * u : ℝ) : ℂ)‖) = fun u => |u| := by ext u; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, sg_abs, one_mul]
  rw [this]; exact tendsto_abs_atTop_atTop

/-- The chart goes to infinity along the shore, with the sign of the side. -/
theorem Ctr.shore_top (h : Ctr W t g) (k : Shore g s X₀) : Tendsto (fun u : ℝ => s.sign * (g ((s.sign * u : ℝ) : ℂ)).re) atTop atTop := by
  have h1 : Tendsto (fun u : ℝ => |(g ((s.sign * u : ℝ) : ℂ)).re|) atTop atTop := by
    refine ((tendsto_norm_atTop_iff_cobounded.2 (h.inf.comp (ray_far s))).congr' ?_)
    filter_upwards [eventually_gt_atTop X₀] with u hu
    show ‖g ((s.sign * u : ℝ) : ℂ)‖ = _
    rw [k.eq (x := s.sign * u) (by rw [← mul_assoc, sg_sq, one_mul]; exact hu), Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re]
  set φ : ℝ → ℝ := fun u => s.sign * (g ((s.sign * u : ℝ) : ℂ)).re with hφ
  have hmono : ∀ u v : ℝ, X₀ < u → u < v → φ u < φ v := fun u v hu huv => by
    have e : ∀ u, s.sign * (s.sign * u) = u := fun u => by rw [← mul_assoc, sg_sq, one_mul]
    cases s
    · have := k.mono (-1 * v) (-1 * u) (by show X₀ < -1 * (-1 * v); linarith) (by show X₀ < -1 * (-1 * u); linarith) (by linarith)
      show -1 * _ < -1 * _
      have h2 : (g ((-1 * v : ℝ) : ℂ)).re < (g ((-1 * u : ℝ) : ℂ)).re := this
      show (-1:ℝ) * (g ((-1 * u : ℝ) : ℂ)).re < -1 * (g ((-1 * v : ℝ) : ℂ)).re
      linarith
    · have := k.mono (1 * u) (1 * v) (by show X₀ < 1 * (1 * u); linarith) (by show X₀ < 1 * (1 * v); linarith) (by linarith)
      have h2 : (g ((1 * u : ℝ) : ℂ)).re < (g ((1 * v : ℝ) : ℂ)).re := this
      show (1:ℝ) * (g ((1 * u : ℝ) : ℂ)).re < 1 * (g ((1 * v : ℝ) : ℂ)).re
      linarith
  have habs : ∀ u, |φ u| = |(g ((s.sign * u : ℝ) : ℂ)).re| := fun u => by show |s.sign * _| = _; rw [abs_mul, sg_abs, one_mul]
  refine tendsto_atTop.2 fun b => ?_
  have h2 := (tendsto_atTop.1 h1 (max |b| (|φ (X₀ + 1)| + 1)))
  filter_upwards [h2, eventually_gt_atTop (X₀ + 1)] with u hu hu1
  have h3 : φ (X₀ + 1) < φ u := hmono _ _ (by linarith) hu1
  rw [← habs] at hu
  have h4 := (le_max_right _ _).trans hu
  have h5 := (le_max_left _ _).trans hu
  have h6 : 0 ≤ φ u := by
    by_contra h7
    rw [abs_of_neg (not_le.1 h7)] at h4
    have := neg_abs_le (φ (X₀ + 1))
    linarith
  rw [abs_of_nonneg h6] at h5
  exact (le_abs_self b).trans h5

theorem ar0_sign {x : ℝ} (hx : 0 < s.sign * x) : ar0 (x : ℂ) = s.select π 0 := by
  cases s
  · have : 0 < (-1:ℝ) * x := hx
    exact N47_2FinLaw.ar0_neg (by linarith)
  · have : 0 < (1:ℝ) * x := hx
    exact N47_2FinLaw.ar0_pos (by linarith)

/-- The lift between zero and a far point of the shore. -/
theorem Crd.far_zero (hρ : Crd W t g ρ) (h : Ctr W t g) (k : Shore g s X₀) : ∀ᶠ u : ℝ in atTop, |ρ 0 ((s.sign * u : ℝ) : ℂ)| < 1 := by
  have hinf : Tendsto (fun u : ℝ => g ((s.sign * u : ℝ) : ℂ)) atTop (cobounded ℂ) := h.inf.comp (ray_far s)
  have h1 := hinf.eventually (N47_2FinLaw.br_far (h.time s).1 ((h.path s).seg (h.time s).2) one_pos)
  have hbd : ∀ᶠ z in cobounded ℂ, ∀ r ∈ Icc 0 (t s), W s r ≠ z := by
    obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn ((h.path s).seg (h.time s).2)
    filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_gt_atTop R] with z hz r hr e
    have := hR r hr
    rw [e] at this
    exact absurd hz (not_lt.2 this)
  filter_upwards [h1, hinf.eventually hbd, (h.shore_top k).eventually_gt_atTop 0, eventually_gt_atTop X₀, eventually_gt_atTop 0] with u h2 h3 h4 h5 h6
  have e : s.sign * (s.sign * u) = u := by rw [← mul_assoc, sg_sq, one_mul]
  have e1 := k.eq (x := s.sign * u) (by rw [e]; exact h5)
  have h7 := hρ.arg s ((s.sign * u : ℝ) : ℂ) (real_cl' _) (fun e2 => by
    have : s.sign * u = 0 := Complex.ofReal_injective e2
    rw [this, mul_zero] at e; exact h6.ne e) h3
  rw [h7, h.zero, sub_zero, ar0_sign (s := s) (by rw [e]; exact h6)] at h2
  rw [e1, ar0_sign (s := s) h4] at h2
  simpa using h2

/-- The lift between two points of the shore. -/
theorem Crd.shore_zero (hρ : Crd W t g ρ) (h : Ctr W t g) (k : Shore g s X₀) {x y : ℝ} (hX : 0 ≤ X₀) (hx : X₀ < s.sign * x)
    (hxy : s.sign * x < s.sign * y) : ρ x y = 0 := by
  have e : ∀ u, s.sign * (s.sign * u) = u := fun u => by rw [← mul_assoc, sg_sq, one_mul]
  -- a bound on the chart between zero and `x`
  have hseg : ContinuousOn (fun u : ℝ => g ((s.sign * u : ℝ) : ℂ)) (Icc 0 (s.sign * x)) :=
    h.cont.comp (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).continuousOn fun u _ => real_cl' _
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hseg
  obtain ⟨v, hv1, hv2, hv3⟩ := ((hρ.far_zero h k).and (((h.shore_top k).eventually_gt_atTop R).and (eventually_gt_atTop (s.sign * y)))).exists
  set w : ℝ := s.sign * v with hw
  have hvx : s.sign * x < v := hxy.trans hv3
  have hs0 : s.sign ≠ 0 := fun h0 => by have := sg_sq s; rw [h0] at this; norm_num at this
  have hne : ∀ u : ℝ, u < v → s.sign * u ≠ w := fun u hu e1 => hu.ne (mul_left_cancel₀ hs0 e1)
  have hcos : ∀ u ∈ Icc 0 (s.sign * x), 0 < Real.cos (ρ ((s.sign * u : ℝ) : ℂ) w) := fun u hu => by
    have huv : u < v := hu.2.trans_lt hvx
    have h1 := (hρ.pair.2 _ (real_cl' (s.sign * u)) _ (real_cl' w) fun e1 => hne u huv (Complex.ofReal_injective e1)).1
    have h2 := argOf_cos h1
    have h3 : 0 < ((g w - g ((s.sign * u : ℝ) : ℂ)) / ((w : ℂ) - ((s.sign * u : ℝ) : ℂ))).re := by
      have e2 : (w : ℂ) - ((s.sign * u : ℝ) : ℂ) = ((s.sign * (v - u) : ℝ) : ℂ) := by rw [hw]; push_cast; ring
      rw [e2, Complex.div_ofReal_re, Complex.sub_re]
      have h4 := (Complex.abs_re_le_norm _).trans (hR u hu)
      have h5 : 0 < s.sign * ((g w).re - (g ((s.sign * u : ℝ) : ℂ)).re) := by
        have h6 : s.sign * (g ((s.sign * u : ℝ) : ℂ)).re ≤ R := by
          refine le_trans (le_abs_self _) ?_
          rw [abs_mul, sg_abs, one_mul]; exact h4
        have h7 : R < s.sign * (g w).re := hv2
        rw [mul_sub]; linarith
      have h8 : ((g w).re - (g ((s.sign * u : ℝ) : ℂ)).re) / (s.sign * (v - u)) = s.sign * ((g w).re - (g ((s.sign * u : ℝ) : ℂ)).re) / (v - u) := by
        have : v - u ≠ 0 := by linarith
        field_simp
        rw [sq, sg_sq]; ring
      rw [h8]
      exact div_pos h5 (by linarith)
    rw [h2] at h3
    exact (mul_pos_iff_of_pos_left (norm_pos_iff.2 h1.1)).1 h3
  have hx0 : 0 ≤ s.sign * x := hX.trans hx.le
  have hcont : ContinuousOn (fun u : ℝ => ρ ((s.sign * u : ℝ) : ℂ) w) (Icc 0 (s.sign * x)) :=
    hρ.pair.1.comp (f := fun u : ℝ => (((s.sign * u : ℝ) : ℂ), (w : ℂ)))
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).prodMk continuous_const).continuousOn
      fun u hu => ⟨real_cl' _, real_cl' _, fun e1 => hne u (hu.2.trans_lt hvx) (Complex.ofReal_injective e1)⟩
  have hhalf := angle_stay isPreconnected_Icc hcont hcos (a := 0) (b := s.sign * x) ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ (by
    simp only [mul_zero, Complex.ofReal_zero]
    exact hv1.trans (by linarith [Real.pi_gt_three]))
  simp only [e] at hhalf
  -- quotients of the shore
  have hpos : ∀ p q : ℝ, X₀ < s.sign * p → X₀ < s.sign * q → p ≠ q → ((g q - g p) / ((q : ℂ) - p)).im = 0 ∧ 0 < ((g q - g p) / ((q : ℂ) - p)).re := by
    intro p q hp hq hpq
    rw [k.eq hp, k.eq hq, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    rcases lt_or_gt_of_ne hpq with h1 | h1
    · exact div_pos (sub_pos.2 (k.mono p q hp hq h1)) (sub_pos.2 h1)
    · exact div_pos_of_neg_of_neg (sub_neg.2 (k.mono q p hq hp h1)) (sub_neg.2 h1)
  have hwv : s.sign * w = v := e v
  have hxw : ρ x w = 0 := by
    have hxw' : x ≠ w := fun e1 => by rw [e1, hwv] at hvx; exact lt_irrefl _ hvx
    exact argOf_zero (hρ.pair.2 _ (real_cl' x) _ (real_cl' w) fun e1 => hxw' (Complex.ofReal_injective e1)).1
      (hpos x w hx (by rw [hwv]; exact hx.trans hvx) hxw').1 hhalf
  -- from the far point to `y`
  have hfr : ∀ u ∈ Icc (s.sign * y) v, X₀ < s.sign * (s.sign * u) ∧ x ≠ s.sign * u := fun u hu => by
    rw [e]
    exact ⟨hx.trans (hxy.trans_le hu.1), fun e1 => by rw [e1, e] at hxy; exact absurd hu.1 (not_le.2 hxy)⟩
  have hc2 : ContinuousOn (fun u : ℝ => ρ x ((s.sign * u : ℝ) : ℂ)) (Icc (s.sign * y) v) :=
    hρ.pair.1.comp (f := fun u : ℝ => ((x : ℂ), ((s.sign * u : ℝ) : ℂ)))
      (continuous_const.prodMk (Complex.continuous_ofReal.comp (continuous_const.mul continuous_id))).continuousOn
      fun u hu => ⟨real_cl' _, real_cl' _, fun e1 => (hfr u hu).2 (Complex.ofReal_injective e1)⟩
  have hcos2 : ∀ u ∈ Icc (s.sign * y) v, 0 < Real.cos (ρ x ((s.sign * u : ℝ) : ℂ)) := fun u hu => by
    have h1 := (hρ.pair.2 _ (real_cl' x) _ (real_cl' (s.sign * u)) fun e1 => (hfr u hu).2 (Complex.ofReal_injective e1)).1
    have h2 := argOf_cos h1
    have h3 := (hpos x (s.sign * u) hx (hfr u hu).1 (hfr u hu).2).2
    rw [h2] at h3
    exact (mul_pos_iff_of_pos_left (norm_pos_iff.2 h1.1)).1 h3
  have hhalf2 := angle_stay isPreconnected_Icc hc2 hcos2 (a := v) (b := s.sign * y) ⟨hv3.le, le_rfl⟩ ⟨le_rfl, hv3.le⟩ (by
    show |ρ x w| < π / 2
    rw [hxw, abs_zero]; linarith [Real.pi_pos])
  simp only [e] at hhalf2
  have hyx : x ≠ y := fun e1 => by rw [e1] at hxy; exact lt_irrefl _ hxy
  exact argOf_zero (hρ.pair.2 _ (real_cl' x) _ (real_cl' y) fun e1 => hyx (Complex.ofReal_injective e1)).1
    (hpos x y hx (hx.trans hxy) hyx).1 hhalf2

/-- **On the shore the lift is zero on the diagonal.** -/
theorem Crd.far_real (hρ : Crd W t g ρ) (h : Ctr W t g) (k : Shore g s X₀) (hX : 0 ≤ X₀) {x : ℝ} (hx : X₀ < s.sign * x) :
    ∃ (F : ℂ → ℂ) (r : ℝ), 0 < r ∧ RH F x r ∧ (∀ z ∈ ball (x : ℂ) r, 0 ≤ z.im → F z = g z) ∧ (∀ z ∈ ball (x : ℂ) r, 0 < (deriv F z).re) ∧
      (∀ y : ℝ, |y - x| < r → X₀ < s.sign * y) ∧ (∀ z ∈ ball (x : ℂ) r ∩ H, dg ρ z = Complex.arg (deriv F z)) ∧
      Tendsto (dg ρ) (𝓝[H] (x : ℂ)) (𝓝 0) := by
  have hop : ∀ y : ℝ, |y - x| < s.sign * x - X₀ → X₀ < s.sign * y := fun y hy => by
    have h1 : |s.sign * y - s.sign * x| = |y - x| := by rw [← mul_sub, abs_mul, sg_abs, one_mul]
    rw [← h1, abs_lt] at hy
    linarith [hy.1]
  obtain ⟨F, r, n, hr0, hrδ, hRH, hFu, -, hre, hpq, hdg⟩ := real_lift_on (S := closure H) subset_closure Subset.rfl (x₀ := x) (sub_pos.2 hx)
    (h.cont.mono inter_subset_right) h.diff (h.inj.mono subset_closure) h.maps (fun y hy => k.real y (hop y hy)) hρ.pair
  have hmem : ∀ y : ℝ, |y - x| < r → (y : ℂ) ∈ ball (x : ℂ) r := fun y hy => by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real]; exact hy
  -- the multiple is zero
  have hn : (n : ℝ) * (2 * π) = 0 := by
    set y : ℝ := x + s.sign * (r / 2) with hy
    have e1 : |y - x| < r := by rw [hy, add_sub_cancel_left, abs_mul, sg_abs, one_mul, abs_of_pos (by linarith)]; linarith
    have e2 : s.sign * x < s.sign * y := by rw [hy, mul_add, ← mul_assoc, sg_sq]; linarith
    have hyx : x ≠ y := fun e1 => by rw [← e1] at e2; exact lt_irrefl _ e2
    have h1 := hpq x ⟨mem_ball_self hr0, real_cl' x⟩ y ⟨hmem y e1, real_cl' y⟩ fun e => hyx (Complex.ofReal_injective e)
    rw [hρ.shore_zero h k hX hx e2, dslope_of_ne _ (fun e => hyx (Complex.ofReal_injective e).symm), slope_def_field,
      hFu _ (mem_ball_self hr0) (by simp), hFu _ (hmem y e1) (by simp), k.eq hx, k.eq (hx.trans e2), ← Complex.ofReal_sub, ← Complex.ofReal_sub,
      ← Complex.ofReal_div, Complex.arg_ofReal_of_nonneg] at h1
    · linarith
    · rcases lt_or_gt_of_ne hyx with h2 | h2
      · exact (div_pos (sub_pos.2 (k.mono x y hx (hx.trans e2) h2)) (sub_pos.2 h2)).le
      · exact (div_pos_of_neg_of_neg (sub_neg.2 (k.mono y x (hx.trans e2) hx h2)) (sub_neg.2 h2)).le
  have hdg' : ∀ z ∈ ball (x : ℂ) r ∩ H, dg ρ z = Complex.arg (deriv F z) := fun z hz => by
    have := hdg z hz
    rw [hn, zero_add] at this; exact this
  refine ⟨F, r, hr0, hRH, hFu, hre, fun y hy => hop y (hy.trans_le hrδ), hdg', ?_⟩
  have hdc : ContinuousAt (fun z => Complex.arg (deriv F z)) x :=
    ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (Or.inl (hre _ (mem_ball_self hr0))))
      ((hRH.diff.analyticOnNhd isOpen_ball).deriv.continuousOn.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hr0)))
  have h0 : Complex.arg (deriv F x) = 0 := by
    have h1 := hRH.deriv.real x (mem_ball_self hr0)
    have h2 := hre x (mem_ball_self hr0)
    rw [show deriv F x = ((deriv F x).re : ℂ) from Complex.ext rfl (by simp [h1])]
    exact Complex.arg_ofReal_of_nonneg h2.le
  have h3 := hdc.tendsto
  rw [h0] at h3
  refine (h3.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_self hr0))] with z hz hz'
  exact (hdg' z ⟨hz', hz⟩).symm

end IGBlueprint.Lib.N50_2Fin
