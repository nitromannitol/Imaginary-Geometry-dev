import IGBlueprint.Lib.N72_7FinAcnMob
import IGBlueprint.Lib.N72_7FinAcnRed
import IGBlueprint.Lib.N63_1FinOut

/-!
# Node 72.7, `FldStep`: the angles

`far_gt`: the tip is not on the closed arc about `y`. `sm_arg`: the argument of the derivative of `sm`. `jj_eq`: on the half disc `cap` the change of the target, the exchange
and the coordinate `et` of `kh` compose to the inverse chart of the far point after `ph`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_5Fin (opb)
open IGBlueprint.Lib.N72_2Fin.Fo (chS ze ze_im)
open IGBlueprint.Lib.N72_7Fin.Abf (ph mu)
open IGBlueprint.Lib.N63_1Fin (Ji Ji_map Ji_inj Ji_diff arg_J)

variable {p : ConeProfile} {y ρ e τ : ℝ} {b : CircleWord}

/-- One factor of `Clean` as a quotient of sines. -/
theorem gt_sin {θ φ : ℝ} (h1 : Real.sin θ ≠ 0) (h2 : Real.cos φ ≠ 0) :
    1 - Real.cos θ / Real.sin θ * Real.tan φ = Real.sin (θ - φ) / (Real.sin θ * Real.cos φ) := by
  rw [Real.tan_eq_sin_div_cos, Real.sin_sub]; field_simp

/-- The tip is not on the closed arc. -/
theorem far_gt (h0 : 0 < ρ) (h1 : ρ < 1) (h : Far p y ρ e b) : Gt ρ (tp y b.w) := by
  intro s hs
  have hp := Real.pi_gt_three
  have g1 := h.wd.gap
  have g2 := h.wd.tip
  have a1 : ρ * s ≤ ρ := by nlinarith [hs.2]
  have a2 : -ρ ≤ ρ * s := by nlinarith [hs.1]
  have s1 : Real.sin ((b.w - y) / 2) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have s2 : Real.sin ((b.w - y) / 2 - ρ * s / 2) < 0 := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have c1 : 0 < Real.cos (ρ * s / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  unfold tp
  rw [gt_sin s1.ne c1.ne']
  exact div_pos_of_neg_of_neg s2 (mul_neg_of_neg_of_pos s1 c1)

theorem far_im (h0 : 0 < ρ) (h : Far p y ρ e b) : 0 < (opb b e).z.im := ze_im ⟨by linarith [h.lo, h.wd.gap], h.hi⟩

/-! ### The change of the target -/

theorem sm_arg {x c : ℝ} (hx : 0 < x) (hc : 0 < c) {ζ : ℂ} (hζ : ζ ∈ H) : ArgOf (sa x c ζ) (deriv (sm x c) ζ) := by
  have hn := sm_ne (x := x) hc hζ
  have d1 : HasDerivAt (fun ζ : ℂ => (x : ℂ) * (c * ζ)) (x * (c * 1)) ζ := ((hasDerivAt_id ζ).const_mul (c : ℂ)).const_mul (x : ℂ)
  have d2 : HasDerivAt (fun ζ : ℂ => (x : ℂ) + c * ζ) (c * 1) ζ := ((hasDerivAt_id ζ).const_mul (c : ℂ)).const_add (x : ℂ)
  have d3 : HasDerivAt (sm x c) (((x ^ 2 * c : ℝ) : ℂ) * (((x : ℂ) + c * ζ)⁻¹ * ((x : ℂ) + c * ζ)⁻¹)) ζ := by
    refine (d1.div d2 hn).congr_deriv ?_
    push_cast; field_simp; ring
  rw [d3.deriv]
  have a1 : ArgOf 0 ((x ^ 2 * c : ℝ) : ℂ) := by
    have h0 : 0 < x ^ 2 * c := by positivity
    refine ⟨Complex.ofReal_ne_zero.2 h0.ne', ?_⟩
    rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; simp [cis]
  have a2 := argOf_neg hn
  have a3 := N4_5X.argOf_mul a1 (N4_5X.argOf_mul a2 a2)
  convert a3 using 1
  unfold sa; ring

/-! ### The composition -/

/-- The composition, with its argument. -/
def jj (ρ τ x c : ℝ) (z : ℂ) : ℂ := sm x c (Ji (et ρ τ z))

def ja (ρ τ x c : ℝ) (z : ℂ) : ℝ := sa x c (Ji (et ρ τ z)) + (-2 * (et ρ τ z).arg + ea ρ τ z)

theorem et_H (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) : MapsTo (et ρ τ) (points cap) H := fun z hz => (et_sym h0 h1 hτ).up z (cap_sub hz) (cap_im hz)

theorem jj_arg (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) {x c : ℝ} (hx : 0 < x) (hc : 0 < c) {z : ℂ} (hz : z ∈ points cap) :
    DifferentiableAt ℂ (jj ρ τ x c) z ∧ ArgOf (ja ρ τ x c z) (deriv (jj ρ τ x c) z) := by
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have m1 := et_H h0 h1 hτ hz
  have m2 := Ji_map m1
  have d1 := (et_sym h0 h1 hτ).hasDerivAt (cap_sub hz)
  have d2 := (Ji_diff.differentiableAt (hH.mem_nhds m1)).hasDerivAt
  have d3 := ((sm_diff (x := x) hc).differentiableAt (hH.mem_nhds m2)).hasDerivAt
  have d4 : HasDerivAt (jj ρ τ x c) (deriv (sm x c) (Ji (et ρ τ z)) * (deriv Ji (et ρ τ z) * deriv (et ρ τ) z)) z := d3.comp z (d2.comp z d1)
  refine ⟨d4.differentiableAt, ?_⟩
  rw [d4.deriv]
  exact N4_5X.argOf_mul (sm_arg hx hc m2) (N4_5X.argOf_mul (arg_J m1) ((ea_lift h0 h1 hτ).2 z (cap_sub hz)))

theorem ja_cont (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) {x c : ℝ} (hc : 0 < c) : ContinuousOn (ja ρ τ x c) (points cap) := by
  have c1 : ContinuousOn (et ρ τ) (points cap) := (et_sym h0 h1 hτ).diff.continuousOn.mono cap_sub
  have m1 := et_H h0 h1 hτ
  exact ((sa_cont hc).comp (Ji_diff.continuousOn.comp c1 m1) (Ji_map.comp m1)).add
    ((continuousOn_const.mul (N57_2Fin.arg_contH.comp c1 m1)).add ((ea_lift h0 h1 hτ).1.mono cap_sub))

/-- `kh` and the coordinate of the circle. -/
theorem circ_kh (h0 : 0 < ρ) {z : ℂ} (hz : 0 < z.im) : circ y τ (kh ρ τ (pt z)) = pt (ph y ρ z) := by
  have hz' : z ∈ H := hz
  have e1 : kh ρ τ (pt z) = pt (localCoord (kh ρ τ) z) := rfl
  have h1 := Complex.slitPlane_ne_zero (ku_ne τ)
  have h2 := Complex.slitPlane_ne_zero (ku_slit (τ := τ) h0 hz)
  rw [e1, circ_pt, kh_E h0 hz]
  refine congrArg pt ?_
  have e2 : ph y ρ z = cis y * ph 0 ρ z := by
    unfold ph cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [e2]
  congr 1
  set E := ph 0 ρ z
  have h3 : (1 - Complex.I * τ) * (1 + ku τ * E) = (1 - Complex.I * τ) + (1 + Complex.I * τ) * E := by unfold ku; field_simp
  have h4 : (1 - Complex.I * τ) + (1 + Complex.I * τ) * E ≠ 0 := h3 ▸ mul_ne_zero h1 h2
  rw [h3]
  set N := (1 - Complex.I * τ) + (1 + Complex.I * τ) * E with hN
  have h5 : 1 + τ * (-Complex.I * (E - 1) / N) - Complex.I * (-Complex.I * (E - 1) / N) = 2 / N := by
    rw [eq_div_iff h4]; field_simp; rw [hN]; linear_combination (E - 1) * Complex.I_sq
  have h6 : 1 + τ * (-Complex.I * (E - 1) / N) + Complex.I * (-Complex.I * (E - 1) / N) = 2 * E / N := by
    rw [eq_div_iff h4]; field_simp; rw [hN]; linear_combination -(E - 1) * Complex.I_sq
  rw [h5, h6]; field_simp

/-- **The composition is the inverse chart after `ph`.** -/
theorem jj_eq (h0 : 0 < ρ) (h1 : ρ < 1) (h : Far p y ρ e b) {z : ℂ} (hz : z ∈ points cap) :
    jj ρ (tp y b.w) (px y e b.w) (pc y e b.w) z = (opb b e).inv (ph y ρ z) := by
  obtain ⟨s1, s2, s3⟩ := h.sins h0
  have hτ := far_gt h0 h1 h
  have hi := cap_im hz
  have m1 := et_H h0 h1 hτ hz
  have m2 := Ji_map m1
  have hc := h.pc_pos h0
  have e1 := circ_eq s1 s2 s3 (N4_5.pt_mem_closure_half (le_of_lt (show 0 < (Ji (et ρ (tp y b.w) z)).im from m2)))
  have e2 : exchange (pt (Ji (et ρ (tp y b.w) z))) = kh ρ (tp y b.w) (pt z) := by
    have n1 : et ρ (tp y b.w) z ≠ 0 := Abf.ne0 m1
    rw [N33_1Fin.exchange_pt (Abf.ne0 m2), kh_et hi.le (mem_ball_zero_iff.1 (cap_sub hz))]
    exact congrArg pt (N63_1Fin.Ji_Ji _)
  rw [e2, circ_kh h0 hi] at e1
  have n4 := sm_ne (x := px y e b.w) hc m2
  have e3 : targetMap (px y e b.w) (dilation (pc y e b.w) (pt (Ji (et ρ (tp y b.w) z)))) = pt (jj ρ (tp y b.w) (px y e b.w) (pc y e b.w) z) :=
    ite_eq_right fun h => n4 (by rw [show ((pc y e b.w : ℝ) : ℂ) * Ji (et ρ (tp y b.w) z) = -(px y e b.w : ℝ) from h]; ring)
  rw [e3] at e1
  have e4 : ph y ρ z = (opb b e).f (jj ρ (tp y b.w) (px y e b.w) (pc y e b.w) z) := OnePoint.coe_injective e1
  rw [e4]
  exact (N24_1Fin.inv_f (far_im h0 h) (le_of_lt (sm_maps (h.px_pos h0) hc m2))).symm

end IGBlueprint.Lib.N72_7Fin.Acn
