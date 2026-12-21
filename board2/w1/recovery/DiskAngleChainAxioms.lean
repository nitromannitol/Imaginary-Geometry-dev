import IGBlueprint.Lib.N21_1DiskAngleDeriv

set_option autoImplicit false
noncomputable section

open Set Complex
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- Simultaneous angular and spatial derivative of the labelled analytic
profile along an arbitrary real differentiable curve. -/
theorem diskAngleTerm_hasDerivAt_curve {q ρ t v' : ℝ} {v : ℝ → ℝ} {z : ℝ → ℂ} {z' : ℂ}
    (hq : 0<q) (hv : HasDerivAt v v' t) (hz : HasDerivAt z z' t) (hD : ‖z t‖<1) :
    HasDerivAt (fun u : ℝ => diskAngleTerm q ρ (v u) (z u))
      ((-I*((ρ/(2*Real.sqrt q):ℝ):ℂ)*radQ (z t*cis (-v t)))*(v':ℂ)+
        (((ρ/Real.sqrt q:ℝ):ℂ)*cis (-v t)/(1-z t*cis (-v t)))*z') t := by
  let x := z t*cis (-v t)
  have hx : ‖x‖<1 := by simp [x,norm_mul,norm_cis,hD]
  have hx1 : 1-x≠0 := by intro he; have h := sub_eq_zero.1 he; rw [← h,norm_one] at hx; exact lt_irrefl _ hx
  have hphase := (hasDerivAt_cis_neg (v t)).scomp t hv
  have hx' := hz.mul hphase
  have hlog := (hx'.const_sub 1).clog_real (IGBlueprint.Lib.N21_3.mem_slitPlane_one_sub (norm_cis _) hD)
  have hvC := (hasDerivAt_id (v t:ℂ)).comp_ofReal.scomp t hv
  have h := (hvC.const_mul (-I*((ρ/(2*Real.sqrt q):ℝ):ℂ))).sub (hlog.const_mul ((ρ/Real.sqrt q:ℝ):ℂ))
  refine h.congr_deriv ?_
  simp only [Complex.real_smul,Function.comp_apply,Pi.mul_apply]
  change -I*((ρ/(2*Real.sqrt q):ℝ):ℂ)*((v':ℂ)*1)-((ρ/Real.sqrt q:ℝ):ℂ)*
    (-(z' * cis (-v t) + z t * ((v':ℂ)*(-I*cis (-v t)))) / (1-x)) = _
  have hs : (Real.sqrt q:ℂ)≠0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hq)
  unfold radQ
  push_cast
  have hx1' : 1-z t*cis (-v t)≠0 := hx1
  dsimp [x]
  have hx1'' : 1-cis (-v t)*z t≠0 := by simpa only [mul_comm] using hx1'
  field_simp [hx1',hx1'',hs]
  ring

end IGBlueprint.Lib.N21_1Pair

#print axioms IGBlueprint.Lib.N21_1Pair.diskAngleTerm_hasDerivAt_curve
