import IGBlueprint.Lib.N72_7FinAcnNear
import IGBlueprint.Lib.N72_7FinAbfId

/-!
# Node 72.7, `AbsCut`: from the field `rd` back to `Reads`

`kb_lift`: an argument of the derivative of `kh` on the whole half-plane. `reads_of`: a field which is `rd` satisfies `Reads`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped ENNReal Real Classical

namespace IGBlueprint.Lib.N72_7Fin.Acn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2Fin
open IGBlueprint.Lib.N72_7Fin.Abf (ph ph_D ph_deriv ph_cont ph_diff mu ta ta_lift argOf_exp)

variable {ρ τ k : ℝ}

/-- The unit number of the pole. -/
def ku (τ : ℝ) : ℂ := (1 + Complex.I * τ) / (1 - Complex.I * τ)

theorem ku_ne (τ : ℝ) : (1 : ℂ) - Complex.I * τ ∈ Complex.slitPlane := by left; simp

theorem ku_norm (τ : ℝ) : ‖ku τ‖ = 1 := by
  have h0 := Complex.slitPlane_ne_zero (ku_ne τ)
  have h1 : (starRingEnd ℂ) (1 - Complex.I * τ) = 1 + Complex.I * τ := by simp
  rw [ku, norm_div, ← h1, Complex.norm_conj, div_self (norm_ne_zero_iff.2 h0)]

theorem ku_slit (h0 : 0 < ρ) {z : ℂ} (hz : 0 < z.im) : 1 + ku τ * ph 0 ρ z ∈ Complex.slitPlane := by
  have h1 : ‖ku τ * ph 0 ρ z‖ < 1 := by rw [norm_mul, ku_norm, one_mul]; exact mem_ball_zero_iff.1 (ph_D h0 hz)
  left
  have h2 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)).1
  rw [Complex.add_re, Complex.one_re]; linarith

theorem kh_E (h0 : 0 < ρ) {z : ℂ} (hz : 0 < z.im) :
    localCoord (kh ρ τ) z = -Complex.I * (ph 0 ρ z - 1) / ((1 - Complex.I * τ) * (1 + ku τ * ph 0 ρ z)) := by
  have h1 := Complex.slitPlane_ne_zero (ku_ne τ)
  have h2 : ‖ph 0 ρ z‖ < 1 := mem_ball_zero_iff.1 (ph_D h0 hz)
  have h3 : ph 0 ρ z + 1 ≠ 0 := fun e => by
    rw [eq_neg_of_add_eq_zero_left e, norm_neg, norm_one] at h2; exact lt_irrefl _ h2
  set w : ℂ := ρ * mu z / 2 with hw
  have h4 : ph 0 ρ z = Complex.exp (w * Complex.I) * Complex.exp (w * Complex.I) := by
    rw [← Complex.exp_add]; unfold ph; congr 1; rw [hw]; push_cast; ring
  have h5 : Complex.exp (w * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have h6 : Complex.exp (-w * Complex.I) = (Complex.exp (w * Complex.I))⁻¹ := by rw [← Complex.exp_neg]; congr 1; ring
  have h7 : Complex.tan w = -Complex.I * (ph 0 ρ z - 1) / (ph 0 ρ z + 1) := by
    rw [Complex.tan, Complex.sin, Complex.cos, h6]
    rw [h4] at h3 ⊢
    set e := Complex.exp (w * Complex.I)
    have h8 : e + e⁻¹ ≠ 0 := fun h => h3 (by
      have := congrArg (· * e) h
      simp only [add_mul, inv_mul_cancel₀ h5, zero_mul] at this
      exact this)
    rw [div_div_div_cancel_right₀ two_ne_zero, div_eq_div_iff h8 h3]
    field_simp
    ring
  show Complex.tan w / (1 - τ * Complex.tan w) = _
  have h9 : (1 - Complex.I * τ) * (1 + ku τ * ph 0 ρ z) = (ph 0 ρ z + 1) - τ * (-Complex.I * (ph 0 ρ z - 1)) := by
    unfold ku; field_simp; ring
  rw [h7, h9]
  set N := -Complex.I * (ph 0 ρ z - 1)
  rw [show 1 - τ * (N / (ph 0 ρ z + 1)) = ((ph 0 ρ z + 1) - τ * N) / (ph 0 ρ z + 1) by field_simp, div_div_div_cancel_right₀ h3]

/-- An argument of the derivative of `kh`. -/
def kb (ρ τ : ℝ) (z : ℂ) : ℝ := ta 0 ρ z + (-(π / 2) - 2 * ((1 - Complex.I * τ : ℂ).arg + (1 + ku τ * ph 0 ρ z).arg))

theorem kb_lift (h0 : 0 < ρ) : Lift H (localCoord (kh ρ τ)) (kb ρ τ) := by
  have ht := ta_lift (y := 0) h0
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  refine ⟨ht.1.add (continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.add fun z hz => ?_))), fun z hz => ?_⟩
  · exact ContinuousAt.comp_continuousWithinAt (g := Complex.arg) (Complex.continuousAt_arg (ku_slit h0 hz))
      (continuousWithinAt_const.add (continuousWithinAt_const.mul (ph_diff.continuousOn z hz)))
  · have hz' : 0 < z.im := hz
    have n1 := Complex.slitPlane_ne_zero (ku_ne τ)
    have n2 := Complex.slitPlane_ne_zero (ku_slit (τ := τ) h0 hz')
    have d1 := (ph_deriv (y := 0) (ρ := ρ) hz').differentiableAt.hasDerivAt
    have d2 : HasDerivAt (fun z => -Complex.I * (ph 0 ρ z - 1) / ((1 - Complex.I * τ) * (1 + ku τ * ph 0 ρ z)))
        (deriv (ph 0 ρ) z * (-(2 * Complex.I) / ((1 - Complex.I * τ) * (1 + ku τ * ph 0 ρ z)) ^ 2)) z := by
      refine (((d1.sub_const 1).const_mul (-Complex.I)).div (((d1.const_mul (ku τ)).const_add 1).const_mul (1 - Complex.I * τ)) (mul_ne_zero n1 n2)).congr_deriv ?_
      have e1 : (1 - Complex.I * τ) * ku τ = 1 + Complex.I * τ := by unfold ku; field_simp
      rw [← mul_div_assoc]
      congr 1
      linear_combination (Complex.I * deriv (ph 0 ρ) z * (ph 0 ρ z - 1) - Complex.I * deriv (ph 0 ρ) z * ph 0 ρ z) * e1
    have d3 := (d2.congr_of_eventuallyEq (eventuallyEq_of_mem (hH.mem_nhds hz) fun u hu => kh_E (τ := τ) h0 hu)).deriv
    have e2 := argOf_exp (ht.2 z hz)
    have e3 : Complex.exp ((Real.log 2 : ℝ) - π / 2 * Complex.I - 2 * (Complex.log (1 - Complex.I * τ) + Complex.log (1 + ku τ * ph 0 ρ z))) =
        -(2 * Complex.I) / ((1 - Complex.I * τ) * (1 + ku τ * ph 0 ρ z)) ^ 2 := by
      rw [Complex.exp_sub, Complex.exp_sub, Complex.exp_pi_div_two_mul_I, ← Complex.ofReal_exp, Real.exp_log two_pos, two_mul, Complex.exp_add, Complex.exp_add,
        Complex.exp_log n1, Complex.exp_log n2, ← sq, Complex.div_I]
      push_cast; ring
    rw [d3, ← e2, ← e3, ← Complex.exp_add]
    have h1 := N21_2Fin.argOf_exp_im_copy (((Real.log ‖deriv (ph 0 ρ) z‖ : ℝ) + ta 0 ρ z * Complex.I) +
      ((Real.log 2 : ℝ) - π / 2 * Complex.I - 2 * (Complex.log (1 - Complex.I * τ) + Complex.log (1 + ku τ * ph 0 ρ z))))
    refine (congrArg (fun t => ArgOf t _) ?_).mp h1
    have e4 : ((2 : ℂ) * (Complex.log (1 - Complex.I * τ) + Complex.log (1 + ku τ * ph 0 ρ z))).im =
        2 * ((1 - Complex.I * τ : ℂ).arg + (1 + ku τ * ph 0 ρ z).arg) := by
      rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul, Complex.add_im, Complex.log_im, Complex.log_im]
    have e5 : ((π : ℂ) / 2 * Complex.I).im = π / 2 := by
      rw [show (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul, Complex.I_im, mul_one]
    rw [Complex.add_im, Complex.sub_im, Complex.sub_im, e4, e5]
    simp only [Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, Complex.ofReal_im, zero_add]
    unfold kb; ring

/-- **The converse of `reads_eq`.** -/
theorem reads_of (h0 : 0 < ρ) (h1 : ρ < 1) (hτ : Gt ρ τ) {F : Fld cap} {g : HField} (h : F = rd k ρ τ (centeredOut k g)) : Reads k ρ τ F g := by
  set U : Set ℂ := H ∩ ball 0 (1/2) with hU
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hUo : IsOpen U := hH.inter isOpen_ball
  have hUc : Convex ℝ U := (convex_halfSpace_im_gt 0).inter (convex_ball 0 (1/2))
  have hb := kb_lift (τ := τ) h0
  have l1 : Lift U (et ρ τ) (kb ρ τ) := lift_congr hUo (lift_mono hb inter_subset_left) fun z hz => kh_coord (le_of_lt hz.1) (mem_ball_zero_iff.1 hz.2)
  have l2 := lift_mono (ea_lift h0 h1 hτ) (inter_subset_right : U ⊆ _)
  have hc : ∀ z ∈ U, ∀ z' ∈ U, kb ρ τ z - ea ρ τ z = kb ρ τ z' - ea ρ τ z' := fun z hz z' hz' =>
    N4_1Gap.lifts_sub_const hUc.isPreconnected l1.1 l2.1 (v := deriv (et ρ τ)) (fun t ht => ⟨l1.2 t ht, l2.2 t ht⟩) hz hz'
  have hu : ((1/4 : ℝ) : ℂ) * Complex.I ∈ U := by
    refine ⟨?_, ?_⟩
    · show 0 < (((1/4 : ℝ) : ℂ) * Complex.I).im
      rw [Complex.im_ofReal_mul, Complex.I_im]; norm_num
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real]; norm_num
  set u := ((1/4 : ℝ) : ℂ) * Complex.I
  obtain ⟨n, hn⟩ : ∃ n : ℤ, kb ρ τ u = ea ρ τ u + 2 * π * n := by
    have e1 := argOf_exp (l1.2 u hu)
    have e2 := argOf_exp (l2.2 u hu)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (e1.trans e2.symm)
    refine ⟨n, ?_⟩
    have := congrArg Complex.im hn
    rw [show (n : ℂ) * (2 * π * Complex.I) = ((2 * π * n : ℝ) : ℂ) * Complex.I by push_cast; ring] at this
    simpa using this
  have hn' : ∀ z ∈ U, kb ρ τ z + 2 * π * ((-n : ℤ) : ℝ) = ea ρ τ z := fun z hz => by
    have := hc z hz u hu
    push_cast; linarith
  refine ⟨fun z => kb ρ τ z + 2 * π * ((-n : ℤ) : ℝ), ⟨hb.1.add continuousOn_const, fun z hz => ?_⟩, fun s hs => ?_, ?_⟩
  · have := (N29_1.argOf_add_int_mul (-n)).2 (hb.2 z hz)
    rw [show ((-n : ℤ) : ℝ) * fullTurn = 2 * π * ((-n : ℤ) : ℝ) by rw [show fullTurn = 2 * π from rfl]; ring] at this
    exact this
  · have hs' : |s| < 1/2 := abs_lt.2 hs
    have hsb : (s : ℂ) ∈ ball (0 : ℂ) (1/2) := by rw [mem_ball_zero_iff, Complex.norm_real]; exact hs'
    have h2 := ((ea_lift h0 h1 hτ).1.continuousAt (isOpen_ball.mem_nhds hsb)).tendsto
    rw [ea_real h0 h1 hτ hs'] at h2
    refine (h2.mono_left (nhdsWithin_le_nhds (s := H))).congr' ?_
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (isOpen_ball.mem_nhds hsb)] with z a1 a2
    exact (hn' z ⟨a1, a2⟩).symm
  · rw [h]; unfold rd; rw [ct_eq hτ]
    exact (N14_1.pullAdd_congrOn (fun z hz => kh_coord (cap_im hz).le (mem_ball_zero_iff.1 (cap_sub hz)))
      (fun z hz => congrArg (-chi k * ·) (hn' z ⟨cap_im hz, cap_sub hz⟩)) _).symm

end IGBlueprint.Lib.N72_7Fin.Acn
