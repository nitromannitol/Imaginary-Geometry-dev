import IGBlueprint.Lib.N21_1DiskDrift
import IGBlueprint.Lib.N21_3First

set_option autoImplicit false
noncomputable section

open Complex Set
open scoped Real

namespace IGBlueprint.Lib.N21_1Pair

/-- The analytic angular term of a single force label. The driver
is the same expression with weight two. -/
def diskAngleTerm (q ρ w : ℝ) (z : ℂ) : ℂ :=
  -I*((ρ/(2*Real.sqrt q):ℝ):ℂ)*(w:ℂ)-((ρ/Real.sqrt q:ℝ):ℂ)*Complex.log (1-z*cis (-w))

theorem diskAngleTerm_im (q ρ w : ℝ) (z : ℂ) :
    (diskAngleTerm q ρ w z).im = -ρ*w/(2*Real.sqrt q)-ρ/Real.sqrt q*(1-z*cis (-w)).arg := by
  unfold diskAngleTerm
  simp only [Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.neg_im,Complex.neg_re,Complex.I_im,Complex.I_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.log_im,zero_mul,mul_zero,mul_one,add_zero,zero_add,neg_zero]
  ring

/-- Differentiating the negative-angle phase uses the real angular
clock and the complex derivative on its genuine sheet. -/
theorem hasDerivAt_cis_neg (w : ℝ) : HasDerivAt (fun v : ℝ => cis (-v)) (-I*cis (-w)) w := by
  have h : HasDerivAt (fun v : ℂ => -v*I) (-I) (w:ℂ) := by
    simpa using ((hasDerivAt_id (w:ℂ)).neg.mul_const I)
  have hh := h.cexp.comp_ofReal
  convert hh using 1 <;> simp [cis,Complex.ofReal_neg] <;> ring

/-- The first angular derivative is the full complex radial Poisson
factor, with the original signed mark weight. -/
theorem diskAngleTerm_hasDerivAt_angle {q ρ w : ℝ} (hq : 0<q) {z : ℂ} (hz : ‖z‖<1) :
    HasDerivAt (fun v : ℝ => diskAngleTerm q ρ v z)
      (-I*((ρ/(2*Real.sqrt q):ℝ):ℂ)*radQ (z*cis (-w))) w := by
  let x := z*cis (-w)
  have hx : ‖x‖<1 := by simp [x,norm_mul,norm_cis,hz]
  have hx1 : 1-x≠0 := by intro he;have h := sub_eq_zero.1 he;rw [← h,norm_one] at hx;exact lt_irrefl _ hx
  have hphase : HasDerivAt (fun v : ℝ => z*cis (-v)) (-I*x) w := by
    exact ((hasDerivAt_cis_neg w).const_mul z).congr_deriv (by dsimp [x];ring)
  have hlog := (hphase.const_sub 1).clog_real (IGBlueprint.Lib.N21_3.mem_slitPlane_one_sub (norm_cis _) hz)
  have hl : HasDerivAt (fun v : ℝ => Complex.log (1-z*cis (-v))) (I*x/(1-x)) w := by
    convert hlog using 1 <;> simp [x] <;> ring
  have hw := (hasDerivAt_id (w:ℂ)).comp_ofReal
  have h := (hw.const_mul (-I*((ρ/(2*Real.sqrt q):ℝ):ℂ))).sub (hl.const_mul ((ρ/Real.sqrt q:ℝ):ℂ))
  refine h.congr_deriv ?_
  change -I*((ρ/(2*Real.sqrt q):ℝ):ℂ)*1-((ρ/Real.sqrt q:ℝ):ℂ)*(I*x/(1-x)) = _
  change _ = -I*((ρ/(2*Real.sqrt q):ℝ):ℂ)*radQ x
  have hs : (Real.sqrt q:ℂ)≠0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hq)
  unfold radQ
  push_cast
  field_simp [hx1,hs]
  ring

/-- The complex radial Poisson function differentiates with its genuine
analytic derivative throughout the disk. -/
theorem radQ_hasDerivAt {x : ℂ} (hx : x≠1) : HasDerivAt radQ (2/(1-x)^2) x := by
  have h := ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) (sub_ne_zero.2 hx.symm)
  exact (show HasDerivAt radQ _ x from h).congr_deriv (by simp only [id_eq];ring)

/-- The second angular derivative is exactly the term of the variance
correction in the disk field's Itô drift. -/
theorem diskAngleTerm_hasDerivAt_second {q ρ w : ℝ} (hq : 0<q) {z : ℂ} (hz : ‖z‖<1) :
    HasDerivAt (fun v : ℝ => -I*((ρ/(2*Real.sqrt q):ℝ):ℂ)*radQ (z*cis (-v)))
      (-((ρ/Real.sqrt q:ℝ):ℂ)*(z*cis (-w))/(1-z*cis (-w))^2) w := by
  let x := z*cis (-w)
  have hx : ‖x‖<1 := by simp [x,norm_mul,norm_cis,hz]
  have hx1 : x≠1 := by intro he;rw [he,norm_one] at hx;exact lt_irrefl _ hx
  have hphase : HasDerivAt (fun v : ℝ => z*cis (-v)) (-I*x) w := by
    exact ((hasDerivAt_cis_neg w).const_mul z).congr_deriv (by dsimp [x];ring)
  have h := ((radQ_hasDerivAt hx1).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt w hphase
  have h' := h.const_mul (-I*((ρ/(2*Real.sqrt q):ℝ):ℂ))
  refine h'.congr_deriv ?_
  simp only [ContinuousLinearMap.coe_restrictScalars',ContinuousLinearMap.toSpanSingleton_apply,smul_eq_mul]
  change -I*((ρ/(2*Real.sqrt q):ℝ):ℂ)*((-I*x)*(2/(1-x)^2)) = _
  change _ = -((ρ/Real.sqrt q:ℝ):ℂ)*x/(1-x)^2
  have hs : (Real.sqrt q:ℂ)≠0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hq)
  push_cast
  field_simp [hs,sub_ne_zero.2 hx1.symm]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Spatial differentiation of a force term gives its analytic radial
factor, which combines with the time derivative of the Loewner map. -/
theorem diskAngleTerm_hasDerivAt_space (q ρ w : ℝ) {z : ℂ} (hz : ‖z‖<1) :
    HasDerivAt (diskAngleTerm q ρ w)
      (((ρ/Real.sqrt q:ℝ):ℂ)*cis (-w)/(1-z*cis (-w))) z := by
  have hl := IGBlueprint.Lib.N21_3.hasDerivAt_log_one_sub (norm_cis (-w)) hz
  have h := (hasDerivAt_const z (-I*((ρ/(2*Real.sqrt q):ℝ):ℂ)*(w:ℂ))).sub
    (hl.const_mul ((ρ/Real.sqrt q:ℝ):ℂ))
  exact h.congr_deriv (by ring)

/-- The Brownian angular coefficient in the actual real mean is the
negative radial Poisson factor, independent of all other labels. -/
theorem diskAngleTerm_driver_noise {q : ℝ} (hq : 0<q) (x : ℂ) :
    ((Real.sqrt q:ℂ)*(-I*((2/(2*Real.sqrt q):ℝ):ℂ)*radQ x)).im = -(radQ x).re := by
  have hs : (Real.sqrt q:ℂ)≠0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hq)
  have he : (Real.sqrt q:ℂ)*(-I*((2/(2*Real.sqrt q):ℝ):ℂ)*radQ x)=-I*radQ x := by
    push_cast
    field_simp [hs]
  rw [he,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.I_re,Complex.I_im]
  ring

end IGBlueprint.Lib.N21_1Pair
