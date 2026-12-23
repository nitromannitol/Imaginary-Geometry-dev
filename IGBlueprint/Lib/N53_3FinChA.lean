import IGBlueprint.Lib.N53_3FinBaW
import IGBlueprint.Lib.N53_3FinPul
import IGBlueprint.Lib.N53_2FinInv
import IGBlueprint.Lib.N53_2FinAcc
import IGBlueprint.Lib.N46_3FinRdXLbk

/-!
# Node 53.3: the lifted chart of the target as a chart of the half-plane

`E = lift f s` maps the half-plane onto the logarithms of the target. `thE` is an argument of its derivative, `far_E`: far up `E z` is near `I z`.
`adm_E`: the hypotheses of `windq` for two real points with finite values. `tw_E`: the coordinate term of the reading in terms of `E`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N53_3Fin.Ch

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N45_1Fin (Chart lift lg bd lift_deck exp_cl)
open IGBlueprint.Lib.N53_2Fin (Om imp exp_D lift_mem lift_inj lift_eq lift_diff)
open IGBlueprint.Lib.N53_3Fin.Ba (Adm Far Hx)
open IGBlueprint.Lib.N46_3Fin.RdX (Et)

variable {U : Window} {s : ℝ} {f : SphereMap}

/-- The argument of the derivative of the lifted chart. -/
def thE (f : SphereMap) (s : ℝ) (z : ℂ) : ℝ :=
  (logDeriv D (localCoord f) (-s) (Complex.exp (Complex.I * z))).im + π / 2 - (lg f s (Complex.exp (Complex.I * z))).im

theorem ld_spec (h : Chart U s f) : DifferentiableOn ℂ (logDeriv D (localCoord f) (-s)) D ∧ logDeriv D (localCoord f) (-s) 0 = ((-s : ℝ) : ℂ) ∧
    ∀ z ∈ D, Complex.exp (logDeriv D (localCoord f) (-s) z) = deriv (localCoord f) z := by
  obtain ⟨hd, hb⟩ := N46_3Fin.chart_conf h.norm
  have hne : ∀ w ∈ D, deriv (localCoord f) w ≠ 0 := fun w hw => QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_ball hd hb.injOn hw
  have h0 : deriv (localCoord f) 0 = Complex.exp ((-s : ℝ) : ℂ) := h.norm.2.2.trans (Complex.ofReal_exp _)
  exact N21_1Pair.logAt_disk_spec (hd.deriv isOpen_ball) hne h0

/-- The derivative of the lifted chart. -/
theorem deriv_E (h : Chart U s f) {z : ℂ} (hz : z ∈ H) : deriv (lift f s) z =
    Complex.exp (logDeriv D (localCoord f) (-s) (Complex.exp (Complex.I * z)) - lg f s (Complex.exp (Complex.I * z))) * Complex.I := by
  set v := Complex.exp (Complex.I * z) with hv
  have hvD : v ∈ D := exp_D hz
  have hv0 : v ≠ 0 := Complex.exp_ne_zero _
  have hEd := (lift_diff h).differentiableAt (N53_2Fin.isOpen_H.mem_nhds hz)
  have h1 : HasDerivAt (fun w => Complex.exp (lift f s w)) (Complex.exp (lift f s z) * deriv (lift f s) z) z := hEd.hasDerivAt.cexp
  have h2 : HasDerivAt (fun w => localCoord f (Complex.exp (Complex.I * w))) (deriv (localCoord f) v * (v * Complex.I)) z := by
    have h3 : HasDerivAt (localCoord f) (deriv (localCoord f) v) v :=
      ((N46_3Fin.chart_conf h.norm).1.differentiableAt (isOpen_ball.mem_nhds hvD)).hasDerivAt
    have h4 : HasDerivAt (fun w : ℂ => Complex.exp (Complex.I * w)) (v * Complex.I) z := by
      have := ((hasDerivAt_id z).const_mul Complex.I).cexp
      simpa using this
    exact h3.comp z h4
  have h5 : Complex.exp (lift f s z) * deriv (lift f s) z = deriv (localCoord f) v * (v * Complex.I) := by
    refine h1.unique (h2.congr_of_eventuallyEq ?_)
    filter_upwards [N53_2Fin.isOpen_H.mem_nhds hz] with w hw
    have := N53_2Fin.lift_val h hw
    exact congrArg value this
  have h6 : Complex.exp (lift f s z) = v * Complex.exp (lg f s v) := by rw [lift_eq h hz, Complex.exp_add]
  rw [h6, ← (ld_spec h).2.2 v hvD] at h5
  rw [Complex.exp_sub]
  field_simp
  refine mul_left_cancel₀ hv0 ?_
  linear_combination h5

theorem thE_lift (h : Chart U s f) : Lift H (lift f s) (thE f s) := by
  have hm : MapsTo (fun z : ℂ => Complex.exp (Complex.I * z)) H D := fun z hz => exp_D hz
  have hc : ContinuousOn (fun z : ℂ => Complex.exp (Complex.I * z)) H := by fun_prop
  refine ⟨((Complex.continuous_im.comp_continuousOn ((ld_spec h).1.continuousOn.comp hc hm)).add_const _).sub
    (Complex.continuous_im.comp_continuousOn (h.lg_spec.1.continuousOn.comp hc hm)), fun z hz => ?_⟩
  rw [deriv_E h hz]
  have h1 := N29_1.argOf_exp_im (logDeriv D (localCoord f) (-s) (Complex.exp (Complex.I * z)) - lg f s (Complex.exp (Complex.I * z)))
  have h2 : ArgOf (π / 2) Complex.I := by have := N27_4Fin.argOf_arg Complex.I_ne_zero; rwa [Complex.arg_I] at this
  have h3 := N4_1.argOf_mul' h1 h2
  convert h3 using 1
  unfold thE; rw [Complex.sub_im]; ring

/-- **Far up the chart is near `I z`.** -/
theorem far_E (h : Chart U s f) : Far (lift f s) (thE f s) := by
  obtain ⟨a1, a2, -⟩ := h.lg_spec
  obtain ⟨b1, b2, -⟩ := ld_spec h
  have h0 : D ∈ 𝓝 (0 : ℂ) := isOpen_ball.mem_nhds (mem_ball_self one_pos)
  have c1 : ContinuousAt (lg f s) 0 := (a1.differentiableAt h0).continuousAt
  have c2 : ContinuousAt (logDeriv D (localCoord f) (-s)) 0 := (b1.differentiableAt h0).continuousAt
  have e1 : ∀ᶠ v in 𝓝 (0 : ℂ), ‖lg f s v‖ ≤ ‖lg f s 0‖ + 1 := (c1.norm.eventually_lt continuousAt_const (by simp)).mono fun v hv => le_of_lt hv
  have e2 : ∀ᶠ v in 𝓝 (0 : ℂ), ‖Complex.exp (logDeriv D (localCoord f) (-s) v - lg f s v) * Complex.I - Complex.I‖ < 1 / 2 := by
    have : ContinuousAt (fun v => ‖Complex.exp (logDeriv D (localCoord f) (-s) v - lg f s v) * Complex.I - Complex.I‖) 0 :=
      ((((c2.sub c1).cexp).mul_const _).sub_const _).norm
    refine this.eventually_lt continuousAt_const ?_
    rw [a2, b2]; simp
  have e3 : ∀ᶠ v in 𝓝 (0 : ℂ), |(logDeriv D (localCoord f) (-s) v).im - (lg f s v).im| < π / 2 := by
    have : ContinuousAt (fun v => |(logDeriv D (localCoord f) (-s) v).im - (lg f s v).im|) 0 :=
      ((Complex.continuous_im.continuousAt.comp c2).sub (Complex.continuous_im.continuousAt.comp c1)).abs
    refine this.eventually_lt continuousAt_const ?_
    rw [a2, b2]; simp [Real.pi_pos]
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
  refine ⟨‖lg f s 0‖ + 1, max 1 (1 - Real.log δ), by positivity, fun z hz => ?_⟩
  have hz1 : 0 < z.im := lt_of_lt_of_le (by positivity) hz
  have hzH : z ∈ H := hz1
  have hn : dist (Complex.exp (Complex.I * z)) 0 < δ := by
    rw [dist_zero_right, Complex.norm_exp]
    have h1 : (Complex.I * z).re = -z.im := by simp
    rw [h1, ← Real.lt_log_iff_exp_lt hδ]
    linarith [(le_max_right _ _).trans hz]
  obtain ⟨h1, h2, h3⟩ := hb hn
  refine ⟨?_, ?_, ?_⟩
  · rw [lift_eq h hzH, add_sub_cancel_left]; exact h1
  · rw [deriv_E h hzH]; exact h2.le
  · have : thE f s z - π / 2 = (logDeriv D (localCoord f) (-s) (Complex.exp (Complex.I * z))).im - (lg f s (Complex.exp (Complex.I * z))).im := by
      unfold thE; ring
    rw [this]; exact h3

/-- A real point with a finite value. -/
def Fn (f : SphereMap) (x : ℝ) : Prop := f (pt (Complex.exp (Complex.I * (x : ℂ)))) ≠ pole

theorem cont_E (h : Chart U s f) {S : Set ℝ} (hS : ∀ x ∈ S, Fn f x) : ContinuousOn (lift f s) (H ∪ Complex.ofReal '' S) :=
  h.lift_cont.mono (by
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact ⟨le_of_lt hz, h.fin_D (exp_D hz)⟩
    · exact ⟨by simp, hS x hx⟩)

/-- The boundary values are outside. -/
theorem off_E (h : Chart U s f) {x : ℝ} (hx : Fn f x) : lift f s x ∉ Om U := fun hO => by
  have h1 := h.lift_exp (z := (x : ℂ)) (by simp) hx
  refine h.out (z := Complex.exp (Complex.I * (x : ℂ))) ?_ h1.symm hO
  rw [Complex.norm_exp]; simp

theorem adm_E (h : Chart U s f) {x y : ℝ} (hx : Fn f x) (hy : Fn f y) (hne : lift f s x ≠ lift f s y) : Adm (lift f s) (thE f s) x y := by
  have hc : ∀ t : ℝ, Fn f t → ContinuousOn (lift f s) (Hx t) := fun t ht => (cont_E h (S := {t}) fun _ e => e ▸ ht).mono (by
    rintro z (rfl | hz)
    · exact Or.inr ⟨t, rfl, rfl⟩
    · exact Or.inl hz)
  exact ⟨lift_diff h, lift_inj h, thE_lift h, hc x hx, hc y hy, fun z hz e => off_E h hx (e ▸ lift_mem h hz), fun z hz e => off_E h hy (e ▸ lift_mem h hz),
    fun e => hne (by rw [e]), hne⟩

/-- **The coordinate term of the reading.** -/
theorem tw_E {o : OuterView} (h : Chart U o.time o.f) (p : Seed) {z : ℂ} (hz : z ∈ H) : -tw o p (Complex.exp (Complex.I * z)) =
    Et p (thE o.f o.time) (lift o.f o.time) z + ((p.A + p.σ) * z.re + p.σ * (π / 2) - p.b * z.im) := by
  have h1 : (lift o.f o.time z).im = z.re + (lg o.f o.time (Complex.exp (Complex.I * z))).im := by rw [lift_eq h hz]; simp
  have h2 : (lift o.f o.time z).re = -z.im + (lg o.f o.time (Complex.exp (Complex.I * z))).re := by rw [lift_eq h hz]; simp
  unfold tw Et thE
  rw [h1, h2]
  show -(p.A * (lg o.f o.time _).im + p.b * (lg o.f o.time _).re + _) = _
  ring

end IGBlueprint.Lib.N53_3Fin.Ch
