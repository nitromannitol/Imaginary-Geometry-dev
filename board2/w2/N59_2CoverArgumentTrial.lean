import IGBlueprint.Lib.N5_3LiftDivide
import IGBlueprint.Lib.N4_5X

set_option autoImplicit false
noncomputable section
open Set Topology Complex ComplexConjugate
namespace IGBlueprint.Lib.N59_2
open N4_5X N4_2 N5_3LiftDivide

private theorem cover_exp_small {z : ℂ} (hz : z∈H) : ‖exp (-I/z)‖ < 1 := by
  have hz0 : z≠0 := fun e => by simpa [e,H,QuantumZipper.H] using hz
  rw [norm_exp,← Real.exp_zero]
  apply Real.exp_lt_exp.mpr
  rw [div_re, neg_re, I_re, neg_zero, zero_mul, neg_im, I_im, neg_one_mul, zero_div, zero_add]
  exact div_neg_of_neg_of_pos (neg_neg_of_pos (show 0<z.im from hz)) (normSq_pos.mpr hz0)

private theorem cover_exp_pos {z : ℂ} (hz : z∈H) : 0 < (1-exp (-I/z)).re := by
  rw [sub_re,one_re,sub_pos]
  exact (re_le_norm _).trans_lt (cover_exp_small hz)

private theorem cover_exp_ne {z : ℂ} (hz : z∈H) : 1-exp (-I/z)≠0 :=
  fun h => by simpa [h] using cover_exp_pos hz

private theorem cover_turn_deriv {z : ℂ} (hz : z≠0) :
    HasDerivAt (fun v : ℂ => -I/v) (I/z^2) z := by
  have h : HasDerivAt (fun v : ℂ => (-I)*v⁻¹) ((-I)*(-(z^2)⁻¹)) z := (hasDerivAt_inv hz).const_mul (-I)
  simpa only [div_eq_mul_inv,neg_mul, mul_neg,neg_neg] using h

private theorem cover_exp_deriv {z : ℂ} (hz : z≠0) :
    HasDerivAt (fun v : ℂ => exp (-I/v)) (exp (-I/z)*(I/z^2)) z :=
  (cover_turn_deriv hz).cexp

private theorem cover_cis_ratio {u : ℂ} (hu : u≠0) : cis (2*u.arg)=u/conj u := by
  have h : cis u.arg=u/(‖u‖:ℂ) := by
    apply (eq_div_iff (ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu))).2
    rw [mul_comm]
    exact norm_mul_exp_arg_mul_I u
  have h2 : cis (2*u.arg)=(cis u.arg)^2 := by
    unfold cis
    rw [show ((2*u.arg:ℝ):ℂ)*I=(u.arg:ℂ)*I+(u.arg:ℂ)*I by push_cast; ring,exp_add,pow_two]
  rw [h2,h]
  have hnorm : (‖u‖:ℂ)^2=u*conj u := by
    rw [← ofReal_pow, Complex.sq_norm, mul_conj]
  rw [div_pow,hnorm]
  field_simp [hu,star_ne_zero.mpr hu]

private theorem cover_deriv_constant {u : ℂ} (hu : u∈H) :
    (cis (2*u.arg)-1)/u=I*(2*u.im/‖u‖^2:ℝ) := by
  have h0 : u≠0 := fun e => by simpa [e,H,QuantumZipper.H] using hu
  rw [cover_cis_ratio h0]
  have hc : conj u≠0 := star_ne_zero.mpr h0
  rw [show u/conj u-1=(u-conj u)/conj u by field_simp]
  rw [show (u-conj u)/conj u/u=(u-conj u)/(conj u*u) by ring,mul_comm (conj u) u,mul_conj,← Complex.sq_norm]
  have he : u-conj u=2*(u.im:ℂ)*I := by apply Complex.ext <;> simp [mul_re,mul_im] <;> ring
  rw [he]
  push_cast
  ring

/-- The explicit outward exponential chart has the designated continuous argument of its derivative. -/
theorem outward_exp_lift {u : ℂ} (hu : u∈H) :
    Lift H (fun v : ℂ => (cis (2*u.arg)*exp (-I/v)-1)/(u*(1-exp (-I/v))))
      (fun v => Real.pi-2*v.arg+(-I/v).im-2*(1-exp (-I/v)).arg) := by
  have hu0 : u≠0 := fun e => by simpa [e,H,QuantumZipper.H] using hu
  have h0 (z : ℂ) (hz : z∈H) : z≠0 := fun e => by simpa [e,H,QuantumZipper.H] using hz
  have hc : ContinuousOn (fun z : ℂ => -I/z) H := continuousOn_const.div continuousOn_id h0
  have he : ContinuousOn (fun z : ℂ => exp (-I/z)) H := continuous_exp.comp_continuousOn hc
  have harg : ContinuousOn (fun z : ℂ => z.arg) H := continuousOn_arg.mono (fun z hz => Or.inr (ne_of_gt (show 0<z.im from hz)))
  have harg' : ContinuousOn (fun z : ℂ => (1-exp (-I/z)).arg) H :=
    continuousOn_arg.comp (continuousOn_const.sub he) (fun z hz => Or.inl (cover_exp_pos hz))
  refine ⟨((continuousOn_const.sub (continuousOn_const.mul harg)).add (continuous_im.comp_continuousOn hc)).sub (continuousOn_const.mul harg'),?_⟩
  intro z hz
  have hd := cover_exp_deriv (h0 z hz)
  have hD := ((hd.const_mul (cis (2*u.arg))).sub_const 1).div
    (( (hasDerivAt_const z 1).sub hd).const_mul u) (mul_ne_zero hu0 (cover_exp_ne hz))
  have hD' : HasDerivAt (fun v : ℂ => (cis (2*u.arg)*exp (-I/v)-1)/(u*(1-exp (-I/v))))
      (((cis (2*u.arg)*(exp (-I/z)*(I/z^2)))* (u*(1-exp (-I/z))) -
      (cis (2*u.arg)*exp (-I/z)-1)*(u*(0-exp (-I/z)*(I/z^2))))/(u*(1-exp (-I/z)))^2) z := by
    exact hD
  rw [hD'.deriv]
  have hc' := cover_deriv_constant hu
  have hder : ((cis (2*u.arg)*(exp (-I/z)*(I/z^2)))* (u*(1-exp (-I/z))) -
      (cis (2*u.arg)*exp (-I/z)-1)*(u*(0-exp (-I/z)*(I/z^2))))/(u*(1-exp (-I/z)))^2 =
      (-((2*u.im/‖u‖^2:ℝ):ℂ))*exp (-I/z)/(z^2*(1-exp (-I/z))^2) := by
    calc _ = ((cis (2*u.arg)-1)/u)*(exp (-I/z)*(I/z^2))/(1-exp (-I/z))^2 := by
            field_simp [hu0,h0 z hz,cover_exp_ne hz]; ring
      _ = _ := by rw [hc']; field_simp [h0 z hz,cover_exp_ne hz]; ring_nf; simp [I_sq]
  rw [hder]
  have hn : 0<2*u.im/‖u‖^2 := div_pos (mul_pos (by norm_num) (show 0<u.im from hu)) (pow_pos (norm_pos_iff.2 hu0) 2)
  have hneg : ArgOf Real.pi (-((2*u.im/‖u‖^2:ℝ):ℂ)) := by
    have hπ : ArgOf Real.pi (-1:ℂ) := by rw [← arg_neg_one]; exact argOf_arg (by norm_num)
    simpa using argOf_mul hπ (argOf_pos hn)
  have hZ := argOf_arg (h0 z hz)
  have hE := argOf_arg (cover_exp_ne hz)
  convert argOf_quotient (argOf_mul hneg (argOf_exp (-I/z)))
    (argOf_mul (argOf_mul hZ hZ) (argOf_mul hE hE)) using 1 <;> ring

end IGBlueprint.Lib.N59_2
