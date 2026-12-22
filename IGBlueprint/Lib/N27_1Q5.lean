import IGBlueprint.Lib.N27_1Q5Log
import IGBlueprint.Lib.N27_1FinRdB
import IGBlueprint.Lib.N27_1FinIdxB
import IGBlueprint.Traversals

/-!
# Node 27.1, piece Q5: the normalized secants of a path from the seed under a conformal map

`arg_image`: the normalized secant argument changes by the lift of the divided differences. Both sides
are read on the logarithm of the region, where the divided difference of `ψ u = u + g (exp u)` has one
continuous argument `B`: along the path it is the difference of the two normalized secants (`path_side`),
on a set on which both logarithms turn by less than `π` it is the lift of the divided differences of the
map corrected by the two values of `expTurn` (`strip_side`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N27_1Q5

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (LogArc Lg cor)
open IGBlueprint.Lib.N27_1Fin (lift_unique argOf_div' argOf_arg argOf_diff expTurn_eq dd_exp dd_self)
open IGBlueprint.Lib.N29_1 (argOf_product argOf_exp_im)

/-- The map in the logarithmic coordinate. -/
def psi (g : ℂ → ℂ) (u : ℂ) : ℂ := u + g (Complex.exp u)

section Map

variable {U : Set ℂ} {Φ g : ℂ → ℂ}

theorem exp_psi (hge : ∀ z ∈ U, z * Complex.exp (g z) = Φ z) {u : ℂ} (hu : u ∈ logSet U) :
    Complex.exp (psi g u) = Φ (Complex.exp u) := by
  unfold psi; rw [Complex.exp_add, hge _ hu]

theorem psi_inj (hΦi : InjOn Φ U) (hge : ∀ z ∈ U, z * Complex.exp (g z) = Φ z) :
    InjOn (psi g) (logSet U) := by
  intro u hu w hw h
  have h1 : Complex.exp u = Complex.exp w := hΦi hu hw (by
    rw [← exp_psi hge hu, ← exp_psi hge hw, h])
  unfold psi at h
  rw [h1] at h
  exact add_right_cancel h

theorem psi_diff (hg : DifferentiableOn ℂ g U) : DifferentiableOn ℂ (psi g) (logSet U) :=
  differentiableOn_id.add (hg.comp Complex.differentiable_exp.differentiableOn fun _ hu => hu)

theorem dd_psi_ne (hU : IsOpen U) (hΦi : InjOn Φ U) (hg : DifferentiableOn ℂ g U)
    (hge : ∀ z ∈ U, z * Complex.exp (g z) = Φ z) (p : ℂ × ℂ) (hp : p ∈ logSet U ×ˢ logSet U) :
    N4_2.dd (psi g) p.1 p.2 ≠ 0 := by
  have hi := psi_inj hΦi hge
  by_cases h : p.1 = p.2
  · rw [h, dd_self]
    exact QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn (isOpen_logSet hU) (psi_diff hg) hi hp.2
  · unfold N4_2.dd
    rw [ite_eq_right h]
    exact div_ne_zero (sub_ne_zero.2 (hi.ne hp.1 hp.2 h)) (sub_ne_zero.2 h)

/-- The two ways to write the divided difference of `exp ∘ ψ = Φ ∘ exp`. -/
theorem dd_rel (hU : IsOpen U) (hΦd : DifferentiableOn ℂ Φ U) (hΦi : InjOn Φ U)
    (hg : DifferentiableOn ℂ g U) (hge : ∀ z ∈ U, z * Complex.exp (g z) = Φ z) {u w : ℂ}
    (hu : u ∈ logSet U) (hw : w ∈ logSet U) :
    N4_2.dd (psi g) u w * N4_2.dd Complex.exp (psi g u) (psi g w) =
      N4_2.dd Φ (Complex.exp u) (Complex.exp w) * N4_2.dd Complex.exp u w := by
  by_cases h : u = w
  · subst h
    rw [dd_self, dd_self, dd_self, dd_self]
    have hS := (isOpen_logSet hU).mem_nhds hu
    have h1 := (((psi_diff hg).differentiableAt hS).hasDerivAt).cexp
    have h2 := ((hΦd.differentiableAt (hU.mem_nhds hu)).hasDerivAt).comp u (Complex.hasDerivAt_exp u)
    have h3 := h1.unique (h2.congr_of_eventuallyEq (eventuallyEq_of_mem hS fun x hx => exp_psi hge hx))
    rw [Complex.deriv_exp, mul_comm, h3]
  · have hψ := (psi_inj hΦi hge).ne hu hw h
    unfold N4_2.dd
    rw [ite_eq_right h, ite_eq_right h, ite_eq_right hψ, exp_psi hge hu, exp_psi hge hw]
    have a1 := sub_ne_zero.2 h
    have a2 := sub_ne_zero.2 hψ
    by_cases he : Complex.exp u = Complex.exp w
    · rw [he]; simp
    · rw [ite_eq_right he]
      have a3 := sub_ne_zero.2 he
      field_simp

/-- The exponential slope is off the negative axis for steps in the strip. -/
theorem slope_slit {d : ℂ} (hd : |d.im| < π) : N4_2.dd Complex.exp d 0 ∈ Complex.slitPlane := by
  by_cases h0 : d = 0
  · subst h0; rw [dd_self]; simp
  by_contra h
  have hnm := h
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_not] at h
  set s := N4_2.dd Complex.exp d 0 with hs
  have hs' : s = (s.re : ℂ) := Complex.ext rfl (by simp [h.2])
  have h1 : Complex.exp d - 1 = s.re * d := by
    rw [← hs', hs]; unfold N4_2.dd; rw [ite_eq_right h0, Complex.exp_zero, sub_zero]
    field_simp
  have h2 : Real.exp d.re * Real.sin d.im = s.re * d.im := by
    have := congrArg Complex.im h1
    simpa [Complex.exp_im] using this
  have h3 : Real.exp d.re * Real.cos d.im - 1 = s.re * d.re := by
    have := congrArg Complex.re h1
    simpa [Complex.exp_re] using this
  have h4 := abs_lt.1 hd
  have h5 := Real.exp_pos d.re
  rcases lt_trichotomy d.im 0 with h6 | h6 | h6
  · have h7 := Real.sin_neg_of_neg_of_neg_pi_lt h6 h4.1
    have h8 := mul_neg_of_pos_of_neg h5 h7
    nlinarith [h.1]
  · rw [h6, Real.cos_zero, mul_one] at h3
    have hre : d.re ≠ 0 := fun h9 => h0 (Complex.ext h9 h6)
    rcases lt_or_gt_of_ne hre with h9 | h9
    · have := Real.exp_lt_one_iff.2 h9
      nlinarith [h.1]
    · have := Real.one_lt_exp_iff.2 h9
      nlinarith [h.1]
  · have h7 := Real.sin_pos_of_pos_of_lt_pi h6 h4.2
    have h8 := mul_pos h5 h7
    nlinarith [h.1]

/-- `expTurn` is an argument of the divided difference of the exponential in the strip. -/
theorem argOf_expTurn {u w : ℂ} (h : |(w - u).im| < π) : ArgOf (expTurn u w) (N4_2.dd Complex.exp u w) := by
  rw [expTurn_eq, dd_exp u w]
  exact argOf_product (argOf_exp_im u) (argOf_arg (Complex.slitPlane_ne_zero (slope_slit h)))

theorem expTurn_self (u : ℂ) : expTurn u u = u.im := by
  rw [expTurn_eq, sub_self, dd_self]; simp

/-- `expTurn` is continuous on pairs in the strip. -/
theorem expTurn_cont {X : Type} [TopologicalSpace X] {S : Set X} {a b : X → ℂ} (ha : ContinuousOn a S)
    (hb : ContinuousOn b S) (h : ∀ x ∈ S, |(b x - a x).im| < π) :
    ContinuousOn (fun x => expTurn (a x) (b x)) S := by
  have e : (fun x => expTurn (a x) (b x)) = fun x => (a x).im + (N4_2.dd Complex.exp (b x - a x) 0).arg :=
    funext fun x => expTurn_eq _ _
  rw [e]
  refine (Complex.continuous_im.comp_continuousOn ha).add ?_
  have h1 : ContinuousOn (fun x => N4_2.dd Complex.exp (b x - a x) 0) S :=
    (N4_2.continuousOn_dd isOpen_univ Complex.differentiable_exp.differentiableOn).comp
      (f := fun x => (b x - a x, (0 : ℂ))) ((hb.sub ha).prodMk continuousOn_const)
      fun x _ => ⟨mem_univ _, mem_univ _⟩
  exact Complex.continuousOn_arg.comp h1 fun x hx => slope_slit (h x hx)

/-- The argument of the divided difference of `ψ` from the lift for `Φ`. -/
theorem argOf_strip (hU : IsOpen U) (hΦd : DifferentiableOn ℂ Φ U) (hΦi : InjOn Φ U)
    (hg : DifferentiableOn ℂ g U) (hge : ∀ z ∈ U, z * Complex.exp (g z) = Φ z) {A : ℂ → ℂ → ℝ}
    (hA : ∀ z ∈ U, ∀ w ∈ U, ArgOf (A z w) (N4_2.dd Φ z w)) {u w : ℂ} (hu : u ∈ logSet U)
    (hw : w ∈ logSet U) (h1 : |(w - u).im| < π) (h2 : |(psi g w - psi g u).im| < π) :
    ArgOf (A (Complex.exp u) (Complex.exp w) + expTurn u w - expTurn (psi g u) (psi g w))
      (N4_2.dd (psi g) u w) := by
  have h3 := argOf_expTurn h2
  have h4 := argOf_div' (argOf_product (hA _ hu _ hw) (argOf_expTurn h1)) h3
  rwa [← dd_rel hU hΦd hΦi hg hge hu hw, mul_div_cancel_right₀ _ h3.1] at h4

/-- **Near the seed the map in the logarithmic coordinate is close to a translation.** -/
theorem exists_deep (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U) (hg : DifferentiableOn ℂ g U) {A : ℂ → ℂ → ℝ}
    (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ U)) (hg0 : (g 0).im = A 0 0) :
    ∃ r : ℝ, (∀ u : ℂ, u.re < r → u ∈ logSet U ∧
      |A (Complex.exp u) (Complex.exp u) - (g (Complex.exp u)).im| < π / 2) ∧
      ∀ u w : ℂ, u.re < r → w.re < r → 0 < (N4_2.dd (psi g) u w).re := by
  have hA0 : ContinuousAt (fun z => A z z) 0 :=
    (hAc.continuousAt ((hU.prod hU).mem_nhds ⟨h0, h0⟩)).comp (f := fun z : ℂ => (z, z)) (x := 0)
      (by fun_prop)
  have hgc : ContinuousAt g 0 := (hg.differentiableAt (hU.mem_nhds h0)).continuousAt
  have hdc : ContinuousAt (deriv g) 0 :=
    ((hg.deriv hU).differentiableAt (hU.mem_nhds h0)).continuousAt
  have e1 : ∀ᶠ z in 𝓝 (0 : ℂ), |A z z - (g z).im| < π / 2 := by
    have h1 : ContinuousAt (fun z => |A z z - (g z).im|) 0 :=
      (hA0.sub (Complex.continuous_im.continuousAt.comp hgc)).abs
    refine h1.eventually_lt continuousAt_const ?_
    rw [hg0, sub_self, abs_zero]; positivity
  have e2 : ∀ᶠ z in 𝓝 (0 : ℂ), ‖deriv g z * z‖ < 1 / 2 := by
    have h1 : ContinuousAt (fun z => ‖deriv g z * z‖) 0 := (hdc.mul continuousAt_id).norm
    refine h1.eventually_lt continuousAt_const ?_
    rw [mul_zero, norm_zero]; norm_num
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((hU.eventually_mem h0).and (e1.and e2))
  have hin : ∀ u : ℂ, u.re < Real.log ε → Complex.exp u ∈ ball (0 : ℂ) ε := fun u hu => by
    rw [mem_ball_zero_iff, Complex.norm_exp]; exact (Real.lt_log_iff_exp_lt hε).1 hu
  refine ⟨Real.log ε, fun u hu => ⟨(hb _ (hin u hu)).1, (hb _ (hin u hu)).2.1⟩, fun u w hu hw => ?_⟩
  have hG : ∀ x ∈ {x : ℂ | x.re < Real.log ε}, HasDerivAt (fun x => g (Complex.exp x))
      (deriv g (Complex.exp x) * Complex.exp x) x := fun x hx =>
    (hg.differentiableAt (hU.mem_nhds (hb _ (hin x hx)).1)).hasDerivAt.comp x (Complex.hasDerivAt_exp x)
  have key : ∃ z : ℂ, ‖z‖ ≤ 1 / 2 ∧ N4_2.dd (psi g) u w = 1 + z := by
    by_cases h : u = w
    · subst h
      refine ⟨_, (hb _ (hin u hu)).2.2.le, ?_⟩
      rw [dd_self]
      exact ((hasDerivAt_id u).add (hG u hu)).deriv
    · have h1 := (convex_halfSpace_re_lt (Real.log ε)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun x hx => (hG x hx).hasDerivWithinAt) (fun x hx => (hb _ (hin x hx)).2.2.le) hw hu
      have h2 := sub_ne_zero.2 h
      refine ⟨(g (Complex.exp u) - g (Complex.exp w)) / (u - w), ?_, ?_⟩
      · rw [norm_div]; exact (div_le_iff₀ (norm_pos_iff.2 h2)).2 h1
      · unfold N4_2.dd psi; rw [ite_eq_right h]; field_simp; ring
  obtain ⟨z, hz, he⟩ := key
  rw [he, Complex.add_re, Complex.one_re]
  have := (abs_le.1 ((Complex.abs_re_le_norm z).trans hz)).1
  linarith

/-- A multiple of the full turn which is less than one turn is zero. -/
theorem turn_zero {x : ℝ} (h : ∃ n : ℤ, x = n * fullTurn) (hx : |x| < 2 * π) : x = 0 := by
  obtain ⟨n, hn⟩ := h
  unfold fullTurn at hn
  have hp : 0 < 2 * π := by positivity
  rw [hn, abs_mul, abs_of_pos hp] at hx
  have h1 : |(n : ℝ)| < 1 := by
    by_contra h2
    nlinarith [not_lt.1 h2]
  have h2 : n = 0 := by
    rw [← Int.cast_abs] at h1
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hn, h2]; simp

/-- The image of a log path is a log path. -/
theorem logArc_image {I : Set ℝ} {v : ℝ → ℂ} (hv : LogArc I v) (hU : IsOpen U) (h0 : (0 : ℂ) ∈ U)
    (hΦi : InjOn Φ U) (hvU : ∀ t ∈ I, Complex.exp (v t) ∈ U) (hg : DifferentiableOn ℂ g U)
    (hge : ∀ z ∈ U, z * Complex.exp (g z) = Φ z) : LogArc I (fun t => psi g (v t)) := by
  refine ⟨hv.op, hv.low, (psi_diff hg).continuousOn.comp hv.cont hvU, (psi_inj hΦi hge).comp hv.inj hvU, ?_⟩
  have hgc : ContinuousAt g 0 := (hg.differentiableAt (hU.mem_nhds h0)).continuousAt
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1
    (hgc.norm.eventually_lt continuousAt_const (lt_add_one ‖g 0‖))
  refine tendsto_atBot_mono' atBot ?_ (tendsto_atBot_add_const_right atBot (‖g 0‖ + 1) hv.far)
  filter_upwards [hv.far.eventually (eventually_lt_atBot (Real.log ε))] with t ht
  have h1 : Complex.exp (v t) ∈ ball (0 : ℂ) ε := by
    rw [mem_ball_zero_iff, Complex.norm_exp]; exact (Real.lt_log_iff_exp_lt hε).1 ht
  show (v t + g (Complex.exp (v t))).re ≤ (v t).re + (‖g 0‖ + 1)
  rw [Complex.add_re]
  linarith [(Complex.re_le_norm (g (Complex.exp (v t)))).trans (hb _ h1).le]

end Map

theorem arg_image {I : Set ℝ} {v : ℝ → ℂ} (hv : LogArc I v) {U : Set ℂ} (hU : IsOpen U) (hUs : IsSimplyConnected U)
    (h0 : (0 : ℂ) ∈ U) {Φ : ℂ → ℂ} (hΦd : DifferentiableOn ℂ Φ U) (hΦi : InjOn Φ U) (hvU : ∀ t ∈ I, Complex.exp (v t) ∈ U)
    {A : ℂ → ℂ → ℝ} (hAc : ContinuousOn (Function.uncurry A) (U ×ˢ U))
    (hA : ∀ z ∈ U, ∀ w ∈ U, ArgOf (A z w) (N4_2.dd Φ z w)) {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U)
    (hge : ∀ z ∈ U, z * Complex.exp (g z) = Φ z) (hg0 : (g 0).im = A 0 0) :
    let v' := fun t => v t + g (Complex.exp (v t))
    LogArc I v' ∧ ∀ C : Set ℂ, IsPreconnected C → (∀ u ∈ C, Complex.exp u ∈ U) →
      (∀ u ∈ C, ∀ w ∈ C, |(w - u).im| < π ∧ |(w + g (Complex.exp w) - (u + g (Complex.exp u))).im| < π) →
      ∀ s ∈ I, ∀ t ∈ I, s < t → v s ∈ C → v t ∈ C →
        logSecants I v' s t + expTurn (v' s) (v' t) =
          logSecants I v s t + expTurn (v s) (v t) + A (Complex.exp (v s)) (Complex.exp (v t)) := by
  intro v'
  have hv' : LogArc I v' := logArc_image hv hU h0 hΦi hvU hg hge
  refine ⟨hv', fun C hC hCU hst s hs t ht hlt hsC htC => ?_⟩
  obtain ⟨r, hr1, hr2⟩ := exists_deep hU h0 hg hAc hg0
  have hSo := isOpen_logSet hU
  have hDc : ContinuousOn (fun p : ℂ × ℂ => N4_2.dd (psi g) p.1 p.2) (logSet U ×ˢ logSet U) :=
    N4_2.continuousOn_dd hSo (psi_diff hg)
  -- the diagonal
  have hβa : ∀ u ∈ logSet U, ArgOf (A (Complex.exp u) (Complex.exp u) - (g (Complex.exp u)).im)
      (N4_2.dd (psi g) u u) := by
    intro u hu
    have h1 := argOf_strip hU hΦd hΦi hg hge hA hu hu (by simp [Real.pi_pos]) (by simp [Real.pi_pos])
    rw [expTurn_self, expTurn_self] at h1
    convert h1 using 1
    unfold psi; rw [Complex.add_im]; ring
  set u₀ : ℂ := ((r - 1 : ℝ) : ℂ) with hu₀
  have hu₀r : u₀.re < r := by rw [hu₀, Complex.ofReal_re]; linarith
  have hu₀S := (hr1 u₀ hu₀r).1
  obtain ⟨B, hBc, hB0, hBa⟩ := exists_pair_lift hU hUs h0 hDc (dd_psi_ne hU hΦi hg hge) hu₀S (hβa u₀ hu₀S)
  have hBd : ∀ u ∈ logSet U, B (u, u) = A (Complex.exp u) (Complex.exp u) - (g (Complex.exp u)).im := by
    refine lift_unique (preconnected_logSet hU hUs h0) (w := fun u => N4_2.dd (psi g) u u)
      (a := fun u => B (u, u)) ?_ ?_ (fun u hu => hBa (u, u) ⟨hu, hu⟩) hβa hu₀S hB0
    · exact hBc.comp (continuous_id.prodMk continuous_id).continuousOn fun u hu => ⟨hu, hu⟩
    · exact (hAc.comp (f := fun u : ℂ => (Complex.exp u, Complex.exp u)) (by fun_prop)
        fun u hu => ⟨hu, hu⟩).sub (Complex.continuous_im.comp_continuousOn
          (hg.continuousOn.comp Complex.continuous_exp.continuousOn fun u hu => hu))
  -- near the seed the lift is the principal argument
  have hdeep : ∀ u w : ℂ, u.re < r → w.re < r → B (u, w) = (N4_2.dd (psi g) u w).arg := by
    intro u w hu hw
    have hcv : Convex ℝ ({x : ℂ | x.re < r} ×ˢ {x : ℂ | x.re < r}) :=
      (convex_halfSpace_re_lt r).prod (convex_halfSpace_re_lt r)
    have hsub : ({x : ℂ | x.re < r} ×ˢ {x : ℂ | x.re < r}) ⊆ logSet U ×ˢ logSet U :=
      fun p hp => ⟨(hr1 _ hp.1).1, (hr1 _ hp.2).1⟩
    refine lift_unique hcv.isPreconnected (w := fun p : ℂ × ℂ => N4_2.dd (psi g) p.1 p.2)
      (b := fun p : ℂ × ℂ => (N4_2.dd (psi g) p.1 p.2).arg) (hBc.mono hsub)
      (Complex.continuousOn_arg.comp (hDc.mono hsub) fun p hp =>
        Complex.mem_slitPlane_iff.2 (Or.inl (hr2 _ _ hp.1 hp.2)))
      (fun p hp => hBa p (hsub hp)) (fun p hp => argOf_arg (dd_psi_ne hU hΦi hg hge p (hsub hp)))
      (x₀ := (u, u)) ⟨hu, hu⟩ ?_ (u, w) ⟨hu, hw⟩
    have huS := (hr1 u hu).1
    refine sub_eq_zero.1 (turn_zero (argOf_diff (hBa (u, u) ⟨huS, huS⟩)
      (argOf_arg (dd_psi_ne hU hΦi hg hge (u, u) ⟨huS, huS⟩))) ?_)
    rw [hBd u huS]
    have h1 := abs_lt.1 (hr1 u hu).2
    have h2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hr2 u u hu hu)))
    rw [abs_lt]; constructor <;> linarith [Real.pi_pos, h1.1, h1.2, h2.1, h2.2]
  -- along the path
  have hsd : (s, t) ∈ secantDomain I := ⟨hs, ht, hlt⟩
  have hpath : logSecants I v' s t - logSecants I v s t = B (v s, v t) := by
    obtain ⟨⟨hc, ha⟩, hn⟩ := hv.spec
    obtain ⟨⟨hc', ha'⟩, hn'⟩ := hv'.spec
    obtain ⟨t₀, ht₀, ht₀s⟩ := ((hv.far.eventually (eventually_lt_atBot r)).and (eventually_le_atBot s)).exists
    have ht₀I : t₀ ∈ I := hv.low s hs ht₀s
    obtain ⟨a, ⟨⟨ha1, ha2⟩, ha3, ha4⟩, ha5, ha6⟩ := (((hn t₀ ht₀I).and (hn' t₀ ht₀I)).and
      ((hv.far.eventually (eventually_lt_atBot (min r (v t₀).re))).and
        (hv'.far.eventually (eventually_lt_atBot (v' t₀).re)))|>.and
          ((eventually_lt_atBot t₀).and (eventually_le_atBot s))).exists
    have haI : a ∈ I := hv.low s hs ha6
    refine lift_unique hv.dom_convex.isPreconnected
      (a := fun p : ℝ × ℝ => logSecants I v' p.1 p.2 - logSecants I v p.1 p.2)
      (b := fun p : ℝ × ℝ => B (v p.1, v p.2))
      (w := fun p : ℝ × ℝ => N4_2.dd (psi g) (v p.1) (v p.2)) (hc'.sub hc) ?_ ?_ ?_
      (x₀ := (a, t₀)) ⟨haI, ht₀I, ha5⟩ ?_ (s, t) hsd
    · exact hBc.comp ((hv.cont.comp continuousOn_fst fun p hp => hp.1).prodMk
        (hv.cont.comp continuousOn_snd fun p hp => hp.2.1)) fun p hp => ⟨hvU _ hp.1, hvU _ hp.2.1⟩
    · intro p hp
      have h1 := argOf_div' (ha' p hp) (ha p hp)
      have h2 : v p.1 ≠ v p.2 := fun h => hp.2.2.ne (hv.inj hp.1 hp.2.1 h)
      have h3 : N4_2.dd (psi g) (v p.1) (v p.2) = (v' p.2 - v' p.1) / (v p.2 - v p.1) := by
        unfold N4_2.dd
        rw [ite_eq_right h2, ← neg_div_neg_eq, neg_sub, neg_sub]
        rfl
      rw [h3]; exact h1
    · intro p hp
      exact hBa (v p.1, v p.2) ⟨hvU _ hp.1, hvU _ hp.2.1⟩
    · have hp : (a, t₀) ∈ secantDomain I := ⟨haI, ht₀I, ha5⟩
      have h1 : v a ≠ v t₀ := fun h => ha5.ne (hv.inj haI ht₀I h)
      have h3 : N4_2.dd (psi g) (v a) (v t₀) = (v' t₀ - v' a) / (v t₀ - v a) := by
        unfold N4_2.dd
        rw [ite_eq_right h1, ← neg_div_neg_eq, neg_sub, neg_sub]
        rfl
      have har : (v a).re < r := ha3.trans_le (min_le_left _ _)
      have h4 := argOf_div' (argOf_arg (hv'.sub_ne _ hp)) (argOf_arg (hv.sub_ne _ hp))
      dsimp only at h4 ⊢
      rw [ha1, ha2, hdeep _ _ har ht₀]
      refine sub_eq_zero.1 (turn_zero (argOf_diff h4 (h3 ▸ argOf_arg
        (dd_psi_ne hU hΦi hg hge (v a, v t₀) ⟨hvU _ haI, hvU _ ht₀I⟩))) ?_)
      have b1 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (hr2 _ _ har ht₀)))
      have b2 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (v t₀ - v a).re by
        rw [Complex.sub_re]; exact sub_pos.2 (ha3.trans_le (min_le_right _ _)))))
      have b3 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (show 0 < (v' t₀ - v' a).re by
        rw [Complex.sub_re]; exact sub_pos.2 ha4)))
      rw [abs_lt]; constructor <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2]
  -- on the set `C`
  have hstrip : B (v s, v t) = A (Complex.exp (v s)) (Complex.exp (v t)) + expTurn (v s) (v t) -
      expTurn (psi g (v s)) (psi g (v t)) := by
    have hsub : C ×ˢ C ⊆ logSet U ×ˢ logSet U := prod_mono hCU hCU
    have hψc : ContinuousOn (psi g) C := (psi_diff hg).continuousOn.mono hCU
    refine lift_unique (hC.prod hC) (w := fun p : ℂ × ℂ => N4_2.dd (psi g) p.1 p.2)
      (b := fun p : ℂ × ℂ => A (Complex.exp p.1) (Complex.exp p.2) + expTurn p.1 p.2 -
        expTurn (psi g p.1) (psi g p.2)) (hBc.mono hsub) ?_ (fun p hp => hBa p (hsub hp))
      (fun p hp => argOf_strip hU hΦd hΦi hg hge hA (hCU _ hp.1) (hCU _ hp.2) (hst _ hp.1 _ hp.2).1
        (hst _ hp.1 _ hp.2).2) (x₀ := (v s, v s)) ⟨hsC, hsC⟩ ?_ (v s, v t) ⟨hsC, htC⟩
    · refine ContinuousOn.sub (ContinuousOn.add ?_ ?_) ?_
      · exact hAc.comp (f := fun p : ℂ × ℂ => (Complex.exp p.1, Complex.exp p.2)) (by fun_prop)
          fun p hp => ⟨hCU _ hp.1, hCU _ hp.2⟩
      · exact expTurn_cont continuousOn_fst continuousOn_snd fun p hp => (hst _ hp.1 _ hp.2).1
      · exact expTurn_cont (hψc.comp continuousOn_fst fun p hp => hp.1)
          (hψc.comp continuousOn_snd fun p hp => hp.2) fun p hp => (hst _ hp.1 _ hp.2).2
    · dsimp only
      rw [hBd _ (hCU _ hsC), expTurn_self, expTurn_self]
      unfold psi; rw [Complex.add_im]; ring
  rw [hstrip] at hpath
  change logSecants I v' s t + expTurn (psi g (v s)) (psi g (v t)) = _
  linarith

end IGBlueprint.Lib.N27_1Q5
