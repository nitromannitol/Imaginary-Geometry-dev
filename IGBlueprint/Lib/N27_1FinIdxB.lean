import IGBlueprint.Lib.N27_1FinIdx

/-!
# Node 27.1: the landing index of a path in the corridor

`Corr.wall_args`: near a wall point the argument of the divided differences of the physical chart
is the principal one plus the wall integer. `Corr.index`: a path that runs from the tip through the
corridor to a wall point has the landing index `n` for a right wall and `n + 1` for a left wall.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N27_1Fin

open IGBlueprint IGBlueprint.Lib.N29_1 IGBlueprint.Lib.N24_3Fin

theorem expTurn_eq (a b : ℂ) : expTurn a b = a.im + (N4_2.dd Complex.exp (b - a) 0).arg := by
  unfold expTurn N4_2.dd
  by_cases h : a = b
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (sub_ne_zero.2 (Ne.symm h))]; simp

theorem dd_exp (a b : ℂ) :
    N4_2.dd Complex.exp a b = Complex.exp a * N4_2.dd Complex.exp (b - a) 0 := by
  unfold N4_2.dd
  by_cases h : a = b
  · subst h; simp
  · rw [ite_eq_right h, ite_eq_right (sub_ne_zero.2 (Ne.symm h)), Complex.exp_sub]
    have h1 := sub_ne_zero.2 h
    have h2 := sub_ne_zero.2 (Ne.symm h)
    have h3 := Complex.exp_ne_zero a
    simp only [Complex.exp_zero, sub_zero]
    field_simp
    ring

theorem exp_slope_near : ∃ ε > (0 : ℝ), ∀ a b : ℂ, ‖b - a‖ < ε →
    0 < (N4_2.dd Complex.exp (b - a) 0).re := by
  obtain ⟨ε, hε, h⟩ := exp_slope_pos
  refine ⟨ε, hε, fun a b hab => ?_⟩
  unfold N4_2.dd
  split_ifs with h0
  · simp
  · simpa using h _ hab h0

theorem arg_small_sum {A B : ℂ} (hA : A.im < 0) (hB : B.im < 0) (hd : 0 < (A / B).re) :
    (A / B).arg + B.arg = A.arg := by
  have hA0 : A ≠ 0 := fun h => by simp [h] at hA
  have hB0 : B ≠ 0 := fun h => by simp [h] at hB
  have h1 := N27_2.arg_mul (argOf_arg (div_ne_zero hA0 hB0)) (argOf_arg hB0)
  rw [div_mul_cancel₀ _ hB0] at h1
  obtain ⟨n, hn⟩ := argOf_diff h1 (argOf_arg hA0)
  have h2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hd))
  have h3 := Complex.arg_neg_iff.2 hA
  have h4 := Complex.arg_neg_iff.2 hB
  have h5 := Complex.neg_pi_lt_arg A
  have h6 := Complex.neg_pi_lt_arg B
  have hp := Real.pi_pos
  have hft : fullTurn = 2 * π := rfl
  have hn0 : n = 0 := by
    have h5 : |(n : ℝ) * fullTurn| < fullTurn := by
      rw [← hn, abs_lt, hft]
      constructor <;> linarith [h2.1, h2.2]
    rw [abs_mul, abs_of_pos (by rw [hft]; positivity : 0 < fullTurn)] at h5
    have h6 : |(n : ℝ)| < 1 := by
      by_contra h7
      exact absurd h5 (not_lt.2 (le_mul_of_one_le_left (by rw [hft]; positivity) (not_lt.1 h7)))
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h6)
  rw [hn0, Int.cast_zero, zero_mul] at hn
  linarith

section

variable {K : Set ℂ} {o : Opening} {s : ℝ} {G k₀ Q : ℂ → ℂ} {δ : ℝ} (C : Corr K o s G k₀ Q δ)
  {ℓ₁ ℓ₂ ℓ₃ : ℂ → ℂ} (L : Logs o G k₀ δ ℓ₁ ℓ₂ ℓ₃)
include C L

/-- Near a wall point. -/
theorem Corr.wall_args {Λ : ℂ × ℂ → ℝ} (hΛ : ContinuousOn Λ (H ×ˢ H))
    (hΛa : ∀ p ∈ (H ×ˢ H : Set (ℂ × ℂ)), ArgOf (Λ p) (N4_2.dd (phiL K ℓ₁) p.1 p.2))
    (hΛd : ∀ z ∈ H, Λ (z, z) = aC K ℓ₁ ℓ₂ ℓ₃ z - (phiL K ℓ₁ z).im) {n : ℤ} {x : ℝ}
    (hx : x ∈ Ioo (s - δ) (s + δ))
    (hw : Tendsto (aC K ℓ₁ ℓ₂ ℓ₃) (𝓝[H] (x : ℂ)) (𝓝 (n * fullTurn))) :
    ∃ r > 0, ∃ m : ℝ, 0 < m ∧ ∀ z ∈ H ∩ ball (x : ℂ) r, ∀ w ∈ H ∩ ball (x : ℂ) r,
      m < (N4_2.dd (fun u => phys K o (G u)) z w).re ∧
      Λ (z, w) + expTurn (phiL K ℓ₁ z) (phiL K ℓ₁ w) =
        (N4_2.dd (fun u => phys K o (G u)) z w).arg + n * fullTurn := by
  have hφd := C.phiL_diff L
  have hφc := hφd.continuousOn
  have hxc := real_closure_H x
  have hnb : (𝓝[H] (x : ℂ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxc
  -- the log chart has a limit
  obtain ⟨X, hX⟩ : ∃ X : ℂ, Tendsto (phiL K ℓ₁) (𝓝[H] (x : ℂ)) (𝓝 X) := by
    have h1 := C.wall_tendsto hx
    have hne : (((Q x).re : ℂ) - Complex.I) ≠ 0 := fun h => by
      have := congrArg Complex.im h; simp at this
    have h2 : ContinuousOn (fun u => phys K o (G u)) H := C.phys_diff.continuousOn
    obtain ⟨a, -, ha⟩ := lift_lim (E := ℂ) convex_H (Complex.continuous_im.comp_continuousOn hφc) h2
      (fun u hu => argOf_im (C.exp_phiL L hu)) hxc hne h1
    have h3 : Tendsto (fun u => (phiL K ℓ₁ u).re) (𝓝[H] (x : ℂ))
        (𝓝 (Real.log ‖((Q x).re : ℂ) - Complex.I‖)) := by
      refine ((Real.continuousAt_log (norm_ne_zero_iff.2 hne)).tendsto.comp h1.norm).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      show Real.log ‖phys K o (G u)‖ = _
      rw [← C.exp_phiL L hu, Complex.norm_exp, Real.log_exp]
    refine ⟨⟨Real.log ‖((Q x).re : ℂ) - Complex.I‖, a⟩, ?_⟩
    have h4 := (Complex.continuous_ofReal.tendsto _).comp h3
    have h5 := ((Complex.continuous_ofReal.tendsto _).comp ha).mul_const Complex.I
    have h6 := h4.add h5
    have e : ((Real.log ‖((Q x).re : ℂ) - Complex.I‖ : ℝ) : ℂ) + (a : ℂ) * Complex.I =
        ⟨Real.log ‖((Q x).re : ℂ) - Complex.I‖, a⟩ := by apply Complex.ext <;> simp
    rw [e] at h6
    exact h6.congr fun u => Complex.re_add_im _
  obtain ⟨ε, hε, hslope⟩ := exp_slope_near
  obtain ⟨r₁, hr₁, hr₁'⟩ := Metric.mem_nhdsWithin_iff.1
    (hX.eventually (Metric.ball_mem_nhds X (half_pos hε)))
  -- the slopes of the flat chart
  have hxQ : (x : ℂ) ∈ ball (s : ℂ) δ := by
    rw [Metric.mem_ball, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  obtain ⟨hQi, hQp⟩ := C.flat1.pos x hxQ
  have hQc := (N4_2.continuousOn_dd isOpen_ball C.flat1.diff).continuousAt
    ((isOpen_ball.prod isOpen_ball).mem_nhds (show ((x, x) : ℂ × ℂ) ∈ ball (s : ℂ) δ ×ˢ ball (s : ℂ) δ from
      ⟨hxQ, hxQ⟩))
  have hQx : N4_2.dd Q ((x, x) : ℂ × ℂ).1 ((x, x) : ℂ × ℂ).2 = deriv Q x := dd_self _ _
  have h7 : ∀ᶠ p : ℂ × ℂ in 𝓝 ((x, x) : ℂ × ℂ), (deriv Q x).re / 2 < (N4_2.dd Q p.1 p.2).re := by
    have := (Complex.continuous_re.tendsto _).comp hQc.tendsto
    rw [hQx] at this
    exact this.eventually_const_lt (by linarith)
  obtain ⟨r₂, hr₂, hr₂'⟩ := Metric.eventually_nhds_iff_ball.1 h7
  obtain ⟨r₃, hr₃, hr₃'⟩ := Metric.isOpen_iff.1 (isOpen_ball : IsOpen (ball (s : ℂ) δ)) _ hxQ
  set r := min r₁ (min r₂ r₃) with hr
  have hr0 : 0 < r := lt_min hr₁ (lt_min hr₂ hr₃)
  set V := H ∩ ball (x : ℂ) r with hV
  have hVo : IsOpen V := isOpen_H.inter isOpen_ball
  have hVv : Convex ℝ V := convex_H.inter (convex_ball _ _)
  have hV1 : ∀ z ∈ V, ‖phiL K ℓ₁ z - X‖ < ε / 2 := fun z hz => by
    have := hr₁' ⟨ball_subset_ball (min_le_left _ _) hz.2, hz.1⟩
    rw [← dist_eq_norm]; exact this
  have hV3 : ∀ z ∈ V, z ∈ ball (s : ℂ) δ := fun z hz =>
    hr₃' (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hz.2)
  have hddQ : ∀ z ∈ V, ∀ w ∈ V, N4_2.dd (fun u => phys K o (G u)) z w = N4_2.dd Q z w := by
    intro z hz w hw
    have e : ∀ u ∈ V, phys K o (G u) = Q u - Complex.I := fun u hu => by
      rw [← C.eq1 ⟨hu.1, hV3 u hu⟩]; ring
    unfold N4_2.dd
    split_ifs with h
    · have h1 : (fun u => phys K o (G u)) =ᶠ[𝓝 w] fun u => Q u - Complex.I :=
        eventuallyEq_of_mem (hVo.mem_nhds hw) e
      rw [h1.deriv_eq, deriv_sub_const]
    · show (phys K o (G z) - phys K o (G w)) / _ = _
      rw [e z hz, e w hw]; ring
  have hddre : ∀ z ∈ V, ∀ w ∈ V, (deriv Q x).re / 2 < (N4_2.dd (fun u => phys K o (G u)) z w).re := by
    intro z hz w hw
    rw [hddQ z hz w hw]
    refine hr₂' (z, w) ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hle : r ≤ r₂ := (min_le_right _ _).trans (min_le_left _ _)
    exact ⟨(mem_ball.1 hz.2).trans_le hle, (mem_ball.1 hw.2).trans_le hle⟩
  refine ⟨r, hr0, (deriv Q x).re / 2, by linarith, fun z hz w hwV => ⟨hddre z hz w hwV, ?_⟩⟩
  -- both sides are arguments of the same divided difference
  have hsub : (V ×ˢ V : Set (ℂ × ℂ)) ⊆ H ×ˢ H := prod_mono inter_subset_left inter_subset_left
  have hexp : ∀ p ∈ (V ×ˢ V : Set (ℂ × ℂ)), 0 < (N4_2.dd Complex.exp
      (phiL K ℓ₁ p.2 - phiL K ℓ₁ p.1) 0).re := fun p hp => by
    refine hslope _ _ ?_
    have h1 := hV1 p.1 hp.1
    have h2 := hV1 p.2 hp.2
    calc _ = ‖(phiL K ℓ₁ p.2 - X) - (phiL K ℓ₁ p.1 - X)‖ := by congr 1; ring
      _ ≤ _ := norm_sub_le _ _
      _ < ε := by linarith
  let N : ℂ × ℂ → ℝ := fun p => Λ p + expTurn (phiL K ℓ₁ p.1) (phiL K ℓ₁ p.2)
  have hc1 : ContinuousOn (fun p : ℂ × ℂ => phiL K ℓ₁ p.1) (V ×ˢ V) :=
    hφc.comp continuousOn_fst fun p hp => hp.1.1
  have hc2 : ContinuousOn (fun p : ℂ × ℂ => phiL K ℓ₁ p.2) (V ×ˢ V) :=
    hφc.comp continuousOn_snd fun p hp => hp.2.1
  have hNc : ContinuousOn N (V ×ˢ V) := by
    refine (hΛ.mono hsub).add ?_
    have e : (fun p : ℂ × ℂ => expTurn (phiL K ℓ₁ p.1) (phiL K ℓ₁ p.2)) = fun p =>
        (phiL K ℓ₁ p.1).im + (N4_2.dd Complex.exp (phiL K ℓ₁ p.2 - phiL K ℓ₁ p.1) 0).arg :=
      funext fun p => expTurn_eq _ _
    rw [e]
    refine (Complex.continuous_im.comp_continuousOn hc1).add ?_
    have h1 : ContinuousOn (fun p : ℂ × ℂ => N4_2.dd Complex.exp (phiL K ℓ₁ p.2 - phiL K ℓ₁ p.1) 0)
        (V ×ˢ V) :=
      (N4_2.continuousOn_dd isOpen_univ Complex.differentiable_exp.differentiableOn).comp
        (f := fun p : ℂ × ℂ => (phiL K ℓ₁ p.2 - phiL K ℓ₁ p.1, (0 : ℂ)))
        ((hc2.sub hc1).prodMk continuousOn_const) fun p _ => ⟨mem_univ _, mem_univ _⟩
    exact Complex.continuousOn_arg.comp h1 fun p hp => Complex.mem_slitPlane_iff.2 (Or.inl (hexp p hp))
  have hNa : ∀ p ∈ (V ×ˢ V : Set (ℂ × ℂ)), ArgOf (N p) (N4_2.dd (fun u => phys K o (G u)) p.1 p.2) := by
    intro p hp
    have h1 := argOf_product (hΛa p (hsub hp)) (argOf_product (argOf_exp_im (phiL K ℓ₁ p.1))
      (argOf_arg (w := N4_2.dd Complex.exp (phiL K ℓ₁ p.2 - phiL K ℓ₁ p.1) 0)
        (fun he => by have := hexp p hp; rw [he] at this; simp at this)))
    have e : N p = Λ p + ((phiL K ℓ₁ p.1).im +
        (N4_2.dd Complex.exp (phiL K ℓ₁ p.2 - phiL K ℓ₁ p.1) 0).arg) := by
      show Λ p + expTurn _ _ = _; rw [expTurn_eq]
    rw [e]
    convert h1 using 1
    rw [← dd_exp]
    by_cases he : p.1 = p.2
    · rw [he, dd_self, dd_self, dd_self]
      have h2 := ((hφd.differentiableAt (isOpen_H.mem_nhds hp.2.1)).hasDerivAt).cexp
      have h3 := (h2.congr_of_eventuallyEq (eventuallyEq_of_mem (isOpen_H.mem_nhds hp.2.1)
        fun u hu => (C.exp_phiL L hu).symm)).deriv
      rw [h3]; simp [mul_comm]
    · have hne : phiL K ℓ₁ p.1 ≠ phiL K ℓ₁ p.2 := (C.phiL_inj L).ne hp.1.1 hp.2.1 he
      unfold N4_2.dd
      rw [ite_eq_right he, ite_eq_right he, ite_eq_right hne]
      show (phys K o (G p.1) - phys K o (G p.2)) / _ = _
      rw [← C.exp_phiL L hp.1.1, ← C.exp_phiL L hp.2.1]
      field_simp [sub_ne_zero.2 hne, sub_ne_zero.2 he]
  have hφG : DifferentiableOn ℂ (fun u => phys K o (G u)) H := C.phys_diff
  have hddc : ContinuousOn (fun p : ℂ × ℂ => N4_2.dd (fun u => phys K o (G u)) p.1 p.2) (V ×ˢ V) :=
    (N4_2.continuousOn_dd isOpen_H hφG).mono hsub
  have hsp : ∀ p ∈ (V ×ˢ V : Set (ℂ × ℂ)), N4_2.dd (fun u => phys K o (G u)) p.1 p.2 ∈ Complex.slitPlane :=
    fun p hp => Complex.mem_slitPlane_iff.2 (Or.inl (lt_trans (by linarith) (hddre _ hp.1 _ hp.2)))
  have hdc : ContinuousOn (fun p => N p - (N4_2.dd (fun u => phys K o (G u)) p.1 p.2).arg) (V ×ˢ V) :=
    hNc.sub (Complex.continuousOn_arg.comp hddc hsp)
  have hint : ∀ p ∈ (V ×ˢ V : Set (ℂ × ℂ)), ∃ j : ℤ,
      N p - (N4_2.dd (fun u => phys K o (G u)) p.1 p.2).arg = j * fullTurn := fun p hp =>
    argOf_diff (hNa p hp) (argOf_arg (Complex.slitPlane_ne_zero (hsp p hp)))
  have hcon := fun p (hp : p ∈ (V ×ˢ V : Set (ℂ × ℂ))) => connected_turn_constant
    (hVv.prod hVv).isPreconnected hdc hint hp (show (z, w) ∈ V ×ˢ V from ⟨hz, hwV⟩)
  have hlim : Tendsto (fun u => N (u, u) - (N4_2.dd (fun u => phys K o (G u)) u u).arg) (𝓝[H] (x : ℂ))
      (𝓝 (n * fullTurn - 0)) := by
    have hVn : V ∈ 𝓝[H] (x : ℂ) := by
      rw [hV, inter_comm]; exact Metric.mem_nhdsWithin_iff.2 ⟨r, hr0, Subset.rfl⟩
    have h1 : Tendsto (fun u => (N4_2.dd (fun u => phys K o (G u)) u u).arg) (𝓝[H] (x : ℂ)) (𝓝 0) := by
      have h2 := hQc.tendsto.comp (((by fun_prop : Continuous fun z : ℂ => (z, z)).tendsto (x : ℂ)).mono_left
        (nhdsWithin_le_nhds (s := H)))
      rw [hQx] at h2
      have h3 := (Complex.continuousAt_arg (x := deriv Q x)
        (Complex.mem_slitPlane_iff.2 (Or.inl hQp))).tendsto.comp h2
      rw [Complex.arg_eq_zero_iff.2 ⟨hQp.le, hQi⟩] at h3
      refine h3.congr' ?_
      filter_upwards [hVn] with u hu
      show (N4_2.dd Q u u).arg = _
      rw [hddQ u hu u hu]
    refine (hw.congr' ?_).sub h1
    filter_upwards [self_mem_nhdsWithin] with u hu
    show _ = Λ (u, u) + expTurn _ _
    rw [hΛd u hu, expTurn_eq, sub_self, dd_self]
    simp
  have hVn : V ∈ 𝓝[H] (x : ℂ) := by
    rw [hV, inter_comm]; exact Metric.mem_nhdsWithin_iff.2 ⟨r, hr0, Subset.rfl⟩
  have h8 := tendsto_nhds_unique (hlim.congr' (by
    filter_upwards [hVn] with u hu
    exact hcon (u, u) ⟨hu, hu⟩)) tendsto_const_nhds
  show N (z, w) = _
  beta_reduce at h8
  linarith

end

end IGBlueprint.Lib.N27_1Fin
