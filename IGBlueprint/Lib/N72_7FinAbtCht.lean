import IGBlueprint.Lib.N72_7FinAbtCal
import IGBlueprint.Lib.N72_7FinAbtCov

/-!
# Node 72.7, `AbvTurn`: the chart of the walk in the lifted chart

`chart_id`: the chart `f` of `Near` is `z ↦ -1/F (y + ρ mu z)`, `F` the lifted chart, as soon as this holds at one point. `aa`: the calibrated argument, with no choice in it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_7Fin.Abt

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N23_1 (radialCoverInv radialCoverInv_spec)
open IGBlueprint.Lib.N23_1Fin (AllGen)
open IGBlueprint.Lib.N72_5Fin (mE)
open IGBlueprint.Lib.N72_3Fin.Lap (dn cu cu_dn dn_cu cone_dn)
open IGBlueprint.Lib.N72_6Fin (up_sub)
open IGBlueprint.Lib.N47_2FinLaw (ar0 ar0_argOf ar0_cont argMul argDiv argInv)
open IGBlueprint.Lib.N72_7Fin.Abf (mu mu_mem mu_cont mu_deriv sq_slit)
open QuantumZipper (Hbar)

variable {W : Angle} {v : ℝ≥0} {p : ConeProfile} {x : DiskPair} {y ρ : ℝ} {f : SphereMap}

/-- **The calibrated argument** of the chart `z ↦ -1/F (y + ρ mu z)`. -/
def aa (W : Angle) (v : ℝ≥0) (y ρ : ℝ) (z : ℂ) : ℝ :=
  th W v (yy y ρ z) - 2 * ar0 (radialCoverInv W v (yy y ρ z)) + (2 * (1 + mu z ^ 2).arg - (1 - mu z ^ 2).arg)

/-- It is the joint turn on the diagonal. -/
theorem tn_diag {J : ℂ → ℂ → ℝ} (j3 : ∀ w ∈ H, J w w = th W v w) (hρ : 0 < ρ) {z : ℂ} (hz : z ∈ H) :
    tn (radialCoverInv W v) J y ρ z z = aa W v y ρ z := by
  unfold tn aa jm
  rw [j3 _ (yy_H hρ hz), ← sq]; ring

/-- The full turns can be moved. -/
theorem near_turn (h : Near p x v y ρ f) (m : ℤ) : Near p x v (y + 2 * π * m) ρ f := by
  have e : ∀ θ : ℝ, cis (θ - 2 * π * m) = cis θ := fun θ => by
    unfold cis
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-m, ?_⟩
    push_cast; ring
  refine ⟨h.pos, h.chart, h.sub, h.inj, fun z hz => (h.cov z hz).trans ?_, h.off, fun θ hθ => ?_, fun θ hθ => ?_⟩
  · congr 2
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-m, ?_⟩
    push_cast; ring
  · rw [← e θ]; exact h.tip _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  · rw [← e θ]; exact h.mark _ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩

/-- **The chart.** -/
theorem chart_id (hA : AllGen x.1.W) (h : Near p x v y ρ f) {s : ℂ} (hs : 0 ≤ s.im) (e : f (pt s) = dn (radialCoverInv x.1.W v (yy y ρ s))) :
    ∀ z : ℂ, 0 ≤ z.im → radialCoverInv x.1.W v (yy y ρ z) ∈ H ∧ f (pt z) = pt (-(radialCoverInv x.1.W v (yy y ρ z))⁻¹) := by
  obtain ⟨s1, -, -, -, -, s6, -⟩ := radialCoverInv_spec hA.cont (hA.gen0 v)
  set F := radialCoverInv x.1.W v with hF
  have hcl : ∀ {z : ℂ}, 0 ≤ z.im → pt z ∈ closure half := fun hz => N4_5.pt_mem_closure_half hz
  have hf0 : ∀ {z : ℂ}, 0 ≤ z.im → f (pt z) ≠ pt 0 := fun hz => N72_5Fin.cone_ne (h.off _ (hcl hz)).2
  have hE : ∀ {z : ℂ}, 0 ≤ z.im → Complex.exp (Complex.I * cu (f (pt z))) = Complex.exp (Complex.I * F (yy y ρ z)) := fun {z} hz => by
    have h1 := h.cov _ (hcl hz)
    rw [N72_5Fin.cone_cu (hf0 hz)] at h1
    rw [s6 _ (yy_up h.pos hz)]
    exact OnePoint.coe_injective h1
  have cf : ContinuousOn (fun z : ℂ => cu (f (pt z))) {z | 0 ≤ z.im} := fun z hz => by
    have h1 : ContinuousWithinAt (fun z : ℂ => f (pt z)) {z | 0 ≤ z.im} z :=
      (h.chart.1.2.comp OnePoint.continuous_coe.continuousOn fun z hz => hcl hz) z hz
    exact ContinuousAt.comp_continuousWithinAt (g := cu) (f := fun z : ℂ => f (pt z)) (N72_3Fin.Lap.cu_cont (hf0 hz)) h1
  have cF : ContinuousOn (fun z : ℂ => F (yy y ρ z)) {z | 0 ≤ z.im} := s1.comp yy_cont fun z hz => yy_up h.pos hz
  have hconn : IsPreconnected {z : ℂ | 0 ≤ z.im} := (convex_halfSpace_im_ge 0).isPreconnected
  intro z hz
  have h2 := N51_3Fin.log_const hconn (F := fun z => Complex.I * cu (f (pt z)) - Complex.I * F (yy y ρ z))
    ((continuousOn_const.mul cf).sub (continuousOn_const.mul cF)) (fun z hz => by rw [Complex.exp_sub, hE hz, div_self (Complex.exp_ne_zero _)]) hz hs
  rw [e, cu_dn, sub_self] at h2
  have h3 : cu (f (pt z)) = F (yy y ρ z) := mul_left_cancel₀ Complex.I_ne_zero (sub_eq_zero.1 h2)
  have h4 : F (yy y ρ z) ∈ H := by
    obtain ⟨⟨w, hw, e1⟩, -⟩ := h.off _ (hcl hz)
    rw [N72_5Fin.cone_cu (hf0 hz), h3] at e1
    rw [OnePoint.coe_injective e1] at hw
    have h5 := mem_ball_zero_iff.1 hw
    rw [Complex.norm_exp, Real.exp_lt_one_iff] at h5
    have h6 : (Complex.I * F (yy y ρ z)).re = -(F (yy y ρ z)).im := by simp
    rw [h6] at h5; exact neg_lt_zero.1 h5
  refine ⟨h4, ?_⟩
  rw [← dn_cu (hf0 hz), h3]
  unfold N72_3Fin.Lap.dn; rw [N33_1Fin.exchange_pt (ne_of_H h4)]

/-- **The calibrated argument is an argument of the derivative.** -/
theorem aa_lift (hA : AllGen W) (hρ : 0 < ρ) (h : ∀ z : ℂ, 0 ≤ z.im → radialCoverInv W v (yy y ρ z) ∈ H ∧ f (pt z) = pt (-(radialCoverInv W v (yy y ρ z))⁻¹)) :
    Lift H (localCoord f) (aa W v y ρ) := by
  have hP := (cov (v := v) hA).plate
  set F := radialCoverInv W v with hF
  have hH : IsOpen H := N59_2Fin.isOpen_uh
  have cy : ContinuousOn (yy y ρ) H := yy_cont.mono fun z hz => up_sub hz
  have cm : ContinuousOn mu H := mu_cont.mono fun z hz => up_sub hz
  refine ⟨((hP.lift.1.comp cy fun z hz => yy_H hρ hz).sub (continuousOn_const.mul ((ar_F_cont hP).comp cy fun z hz => yy_H hρ hz))).add fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨a, b⟩ := sq_slit (mu_H hz).2
    have c1 : ContinuousWithinAt (fun z => 1 + mu z ^ 2) H z := (continuousOn_const.add (cm.pow 2)) z hz
    have c2 : ContinuousWithinAt (fun z => 1 - mu z ^ 2) H z := (continuousOn_const.sub (cm.pow 2)) z hz
    exact (continuousWithinAt_const.mul (ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun z => 1 + mu z ^ 2) (Complex.continuousAt_arg a) c1)).sub
      (ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (f := fun z => 1 - mu z ^ 2) (Complex.continuousAt_arg b) c2)
  · obtain ⟨a, b⟩ := sq_slit (mu_H hz).2
    have hY := yy_H (y := y) hρ hz
    have n1 : F (yy y ρ z) ≠ 0 := ne_of_H (hP.up hY)
    have d1 : HasDerivAt F (deriv F (yy y ρ z)) (yy y ρ z) := (hP.hol.differentiableAt (hH.mem_nhds hY)).hasDerivAt
    have d2 : HasDerivAt (yy y ρ) (ρ * ((1 + mu z ^ 2) ^ 2 / (1 - mu z ^ 2))) z := ((mu_deriv hz).const_mul (ρ : ℂ)).const_add (y : ℂ)
    have d3 := ((d1.comp z d2).fun_inv n1).neg
    have d4 : deriv (localCoord f) z = deriv F (yy y ρ z) / (F (yy y ρ z) * F (yy y ρ z)) * (((1 + mu z ^ 2) * (1 + mu z ^ 2) / (1 - mu z ^ 2)) * ρ) := by
      have h1 : localCoord f =ᶠ[𝓝 z] fun z => -((F ∘ yy y ρ) z)⁻¹ := by
        filter_upwards [hH.mem_nhds hz] with u hu
        exact congrArg value (h u (up_sub hu)).2
      rw [(d3.congr_of_eventuallyEq h1).deriv]
      simp only [Function.comp]
      ring
    rw [d4]
    have e1 := argMul (argDiv (hP.lift.2 _ hY) (argMul (ar0_argOf n1) (ar0_argOf n1)))
      (argMul (argDiv (argMul (N27_1Fin.argOf_arg (Complex.slitPlane_ne_zero a)) (N27_1Fin.argOf_arg (Complex.slitPlane_ne_zero a))) (N27_1Fin.argOf_arg (Complex.slitPlane_ne_zero b)))
        (N27_1Fin.argOf_arg (Complex.ofReal_ne_zero.2 hρ.ne')))
    rw [Complex.arg_ofReal_of_nonneg hρ.le, add_zero] at e1
    convert e1 using 1
    unfold aa; ring

end IGBlueprint.Lib.N72_7Fin.Abt
