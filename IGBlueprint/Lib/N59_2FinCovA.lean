import IGBlueprint.Lib.N59_2FinCover
import IGBlueprint.Lib.N4_5X

/-!
# Node 59.2: the cover on the half-plane

`lift_cover` (first clause of 59.2), values at real points and at infinity, and the limit `0` of
`coverArgument` at far real points.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N59_2Fin

/-- The exponential `exp (-I / v)`. -/
def ec (v : ℂ) : ℂ := Complex.exp (coverTurn v)

theorem ne_zero_of_im {v : ℂ} (hv : 0 < v.im) : v ≠ 0 := by rintro rfl; simp at hv

theorem pt_ne {v : ℂ} (hv : v ≠ 0) : pt v ≠ pt 0 := fun h => hv (OnePoint.coe_injective h)

theorem coverTurn_re (v : ℂ) : (coverTurn v).re = -(v.im / Complex.normSq v) := by
  unfold coverTurn
  rw [div_eq_mul_inv, Complex.mul_re, Complex.inv_re, Complex.inv_im]
  simp
  ring

theorem norm_ec (v : ℂ) : ‖ec v‖ = Real.exp (-(v.im / Complex.normSq v)) := by
  unfold ec; rw [Complex.norm_exp, coverTurn_re]

theorem norm_ec_lt {v : ℂ} (hv : 0 < v.im) : ‖ec v‖ < 1 := by
  rw [norm_ec, Real.exp_lt_one_iff, neg_lt_zero]
  exact div_pos hv (Complex.normSq_pos.2 (ne_zero_of_im hv))

theorem norm_ec_le {v : ℂ} (hv : 0 ≤ v.im) : ‖ec v‖ ≤ 1 := by
  rw [norm_ec, Real.exp_le_one_iff, neg_nonpos]
  exact div_nonneg hv (Complex.normSq_nonneg v)

theorem re_one_sub_pos {E : ℂ} (h : ‖E‖ < 1) : 0 < (1 - E).re := by
  have := (Complex.re_le_norm E).trans_lt h
  simp; linarith

theorem ne_one_of_norm {E : ℂ} (h : ‖E‖ < 1) : E ≠ 1 := by rintro rfl; simp at h

theorem hasDerivAt_ec {v : ℂ} (hv : v ≠ 0) : HasDerivAt ec (ec v * (Complex.I / v^2)) v := by
  have h1 : HasDerivAt coverTurn (Complex.I / v^2) v := by
    have := (hasDerivAt_inv hv).const_mul (-Complex.I)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq ?_
    · ring
    · exact Eventually.of_forall fun w => by simp [coverTurn, div_eq_mul_inv]
  exact h1.cexp

variable {u : ℂ}

theorem cover_eq (hu : u ∈ H) {v : ℂ} (hv : v ≠ 0) (hE : ec v ≠ 1) :
    coverOut u (pt v) = pt (mob u (ec v)) := by
  have h : ex (pt v) = ec v := ex_pt hv
  rw [coverOut_of_ne hu (pt_ne hv) (by rw [h]; exact hE), h]

/-- The cover in the coordinate of the half-plane. -/
def cv (u v : ℂ) : ℂ := localCoord (coverOut u) v

theorem cv_eq (hu : u ∈ H) {v : ℂ} (hv : v ≠ 0) (hE : ec v ≠ 1) : cv u v = mob u (ec v) := by
  unfold cv localCoord
  rw [Function.comp_apply, Function.comp_apply, cover_eq hu hv hE]; rfl

theorem pt_cv (hu : u ∈ H) {v : ℂ} (hv : v ≠ 0) (hE : ec v ≠ 1) : coverOut u (pt v) = pt (cv u v) := by
  rw [cv_eq hu hv hE, cover_eq hu hv hE]

theorem hasDerivAt_mob (u : ℂ) {E : ℂ} (hE : E ≠ 1) :
    HasDerivAt (mob u) (kap u * Complex.I * ((1 - E)^2)⁻¹) E := by
  have h1 : 1 - E ≠ 0 := fun h => hE (by linear_combination -h)
  have h2 := (((hasDerivAt_id E).div ((hasDerivAt_id E).const_sub 1) h1).const_mul
    ((kap u : ℂ) * Complex.I)).const_add (-u⁻¹)
  refine h2.congr_deriv ?_
  simp only [id]
  field_simp
  ring

theorem hasDerivAt_cv (hu : u ∈ H) {v : ℂ} (hv : v ≠ 0) (hE : ec v ≠ 1) :
    HasDerivAt (cv u) (-1 * (kap u * (ec v * ((v^2)⁻¹ * ((1 - ec v)^2)⁻¹)))) v := by
  have h1 := (hasDerivAt_mob u hE).comp v (hasDerivAt_ec hv)
  have hc : ContinuousAt ec v := (hasDerivAt_ec hv).continuousAt
  have h2 : cv u =ᶠ[𝓝 v] mob u ∘ ec := by
    filter_upwards [isOpen_ne.mem_nhds hv, hc.eventually_ne hE] with w h h' using cv_eq hu h h'
  refine (h1.congr_of_eventuallyEq h2).congr_deriv ?_
  have h3 : 1 - ec v ≠ 0 := fun h => hE (by linear_combination -h)
  have := Complex.I_sq
  field_simp
  linear_combination (kap u : ℂ) * ec v * this

theorem im_mob (hu : u ∈ H) {E : ℂ} (hE : E ≠ 1) :
    (mob u E).im = kap u / 2 * (1 - ‖E‖^2) / Complex.normSq (1 - E) := by
  have h1 : 1 - E ≠ 0 := fun h => hE (by linear_combination -h)
  have h2 : 0 < Complex.normSq (1 - E) := Complex.normSq_pos.2 h1
  have h3 : (-u⁻¹).im = kap u / 2 := by
    unfold kap; rw [Complex.neg_im, Complex.inv_im]; ring
  have h4 : ((kap u : ℂ) * Complex.I * (E / (1 - E))).im = kap u * (E / (1 - E)).re := by
    rw [mul_assoc, Complex.im_ofReal_mul, Complex.I_mul_im]
  unfold mob
  rw [Complex.add_im, h3, h4, Complex.div_re, ← Complex.normSq_eq_norm_sq]
  field_simp
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
  ring

theorem cv_mem (hu : u ∈ H) {v : ℂ} (hv : 0 < v.im) : 0 < (cv u v).im := by
  have h := norm_ec_lt hv
  have h1 := ne_one_of_norm h
  rw [cv_eq hu (ne_zero_of_im hv) h1, im_mob hu h1]
  have h2 : 1 - ec v ≠ 0 := fun h => h1 (by linear_combination -h)
  refine div_pos (mul_pos (half_pos (kap_pos hu)) ?_) (Complex.normSq_pos.2 h2)
  nlinarith [norm_nonneg (ec v)]

theorem cv_real (hu : u ∈ H) {x : ℝ} (hx : x ≠ 0) (hE : ec x ≠ 1) : (cv u x).im = 0 := by
  rw [cv_eq hu (Complex.ofReal_ne_zero.2 hx) hE, im_mob hu hE, norm_ec]
  simp

theorem coverOut_half (hu : u ∈ H) {x : Sph} (hx : x ∈ closure half) (h0 : x ≠ pt 0) :
    coverOut u x ∈ closure half := by
  have h1 : MapsTo (coverOut u) half half := by
    rintro _ ⟨v, hv, rfl⟩
    have h2 : 0 < v.im := hv
    exact ⟨cv u v, cv_mem hu h2, (pt_cv hu (ne_zero_of_im h2) (ne_one_of_norm (norm_ec_lt h2))).symm⟩
  exact ((continuousAt_coverOut hu h0).continuousWithinAt).mem_closure hx h1

theorem argOf_neg_one : ArgOf π (-1 : ℂ) := by
  refine ⟨by simp, ?_⟩
  unfold cis
  rw [Complex.exp_pi_mul_I]; simp

/-- **59.2, first clause.** -/
theorem lift_cover (hu : u ∈ H) : Lift H (localCoord (coverOut u)) coverArgument := by
  constructor
  · intro v hv
    have hv' : 0 < v.im := hv
    have h0 := ne_zero_of_im hv'
    have h1 := re_one_sub_pos (norm_ec_lt hv')
    have h2 : ContinuousAt (fun v : ℂ => v.arg) v :=
      Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inr hv'.ne'))
    have h3 : ContinuousAt (fun v : ℂ => (coverTurn v).im) v :=
      Complex.continuous_im.continuousAt.comp (continuousAt_const.div continuousAt_id h0)
    have h4 : ContinuousAt (fun v : ℂ => (1 - ec v).arg) v :=
      ContinuousAt.comp (g := Complex.arg) (f := fun v => 1 - ec v)
        (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl h1)))
        (continuousAt_const.sub (hasDerivAt_ec h0).continuousAt)
    exact (((continuousAt_const.sub (h2.const_mul 2)).add h3).sub (h4.const_mul 2)).continuousWithinAt
  · intro v hv
    have hv' : 0 < v.im := hv
    have h0 := ne_zero_of_im hv'
    have hE := ne_one_of_norm (norm_ec_lt hv')
    have h1 : 1 - ec v ≠ 0 := fun h => hE (by linear_combination -h)
    rw [show localCoord (coverOut u) = cv u from rfl, (hasDerivAt_cv hu h0 hE).deriv]
    have h2 : ArgOf (v.arg + v.arg) (v^2) := by
      rw [sq]; exact N25_6Fin.argOf_mul (N25_6Fin.argOf_arg h0) (N25_6Fin.argOf_arg h0)
    have h3 : ArgOf ((1 - ec v).arg + (1 - ec v).arg) ((1 - ec v)^2) := by
      rw [sq]; exact N25_6Fin.argOf_mul (N25_6Fin.argOf_arg h1) (N25_6Fin.argOf_arg h1)
    have h4 := N25_6Fin.argOf_mul argOf_neg_one (N25_6Fin.argOf_mul (N4_5X.argOf_pos (kap_pos hu))
      (N25_6Fin.argOf_mul (N4_5X.argOf_exp (coverTurn v))
        (N25_6Fin.argOf_mul (N25_6Fin.argOf_inv h2) (N25_6Fin.argOf_inv h3))))
    have h5 : coverArgument v = π + (0 + ((coverTurn v).im +
        (-(v.arg + v.arg) + -((1 - ec v).arg + (1 - ec v).arg)))) := by
      unfold coverArgument ec; ring
    rw [h5]
    exact h4

theorem coverTurn_real (x : ℝ) : coverTurn x = ((-x⁻¹ : ℝ) : ℂ) * Complex.I := by
  unfold coverTurn
  rw [div_eq_mul_inv]; push_cast; ring

theorem one_sub_ec_real {q : ℝ} :
    1 - ec q = ((2 * Real.sin (q⁻¹ / 2) : ℝ) : ℂ) *
      (Complex.cos ((π / 2 - q⁻¹ / 2 : ℝ) : ℂ) + Complex.sin ((π / 2 - q⁻¹ / 2 : ℝ) : ℂ) * Complex.I) := by
  unfold ec
  rw [coverTurn_real, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub,
    Real.cos_neg, Real.sin_neg]
  have h1 : Real.cos q⁻¹ = 1 - 2 * Real.sin (q⁻¹ / 2)^2 := by
    have := Real.cos_sq_add_sin_sq (q⁻¹ / 2)
    have h2 := Real.cos_two_mul (q⁻¹ / 2)
    rw [mul_div_cancel₀ _ (two_ne_zero)] at h2
    linarith
  have h2 : Real.sin q⁻¹ = 2 * Real.sin (q⁻¹ / 2) * Real.cos (q⁻¹ / 2) := by
    have h2 := Real.sin_two_mul (q⁻¹ / 2)
    rwa [mul_div_cancel₀ _ (two_ne_zero)] at h2
  rw [h1, h2]
  push_cast
  ring

theorem sin_half_pos {q : ℝ} (hq : 1 < q) : 0 < Real.sin (q⁻¹ / 2) := by
  have h1 : 0 < q⁻¹ := by positivity
  have h2 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_gt_three])

theorem ec_real_ne {q : ℝ} (hq : 1 < q) : 0 < (1 - ec q).re := by
  have h := sin_half_pos hq
  rw [one_sub_ec_real, Complex.re_ofReal_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
    Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
  positivity

theorem ec_real_ne_one {q : ℝ} (hq : 1 < q) : ec q ≠ 1 := by
  intro h
  have := ec_real_ne hq
  rw [h] at this
  simp at this

/-- `coverArgument` tends to `0` at a real point beyond `1`. -/
theorem tendsto_coverArgument {q : ℝ} (hq : 1 < q) : Tendsto coverArgument (𝓝 (q : ℂ)) (𝓝 0) := by
  have hq0 : 0 < q := by linarith
  have h0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq0.ne'
  have h1 := ec_real_ne hq
  have h2 : ContinuousAt (fun v : ℂ => v.arg) (q : ℂ) :=
    Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using hq0)))
  have h3 : ContinuousAt (fun v : ℂ => (coverTurn v).im) (q : ℂ) :=
    Complex.continuous_im.continuousAt.comp (continuousAt_const.div continuousAt_id h0)
  have h4 : ContinuousAt (fun v : ℂ => (1 - ec v).arg) (q : ℂ) :=
    ContinuousAt.comp (g := Complex.arg) (f := fun v => 1 - ec v)
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl h1)))
      (continuousAt_const.sub (hasDerivAt_ec h0).continuousAt)
  have h5 := ((continuousAt_const (y := π)).sub (h2.const_mul 2)).add h3 |>.sub (h4.const_mul 2)
  have h6 : coverArgument q = 0 := by
    have h7 : (1 - ec q).arg = π / 2 - q⁻¹ / 2 := by
      have h8 : 0 < q⁻¹ := by positivity
      have h9 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
      have := Real.pi_gt_three
      rw [one_sub_ec_real, Complex.arg_mul_cos_add_sin_mul_I (mul_pos two_pos (sin_half_pos hq))
        ⟨by linarith, by linarith⟩]
    unfold coverArgument
    rw [show Complex.exp (coverTurn (q : ℂ)) = ec q from rfl, h7, Complex.arg_ofReal_of_nonneg hq0.le,
      coverTurn_real]
    simp
    ring
  rw [← h6]
  exact h5

end IGBlueprint.Lib.N59_2Fin
