import IGBlueprint.Lib.N24_3AbsoluteBankLift
import IGBlueprint.Lib.N24_3OldPointLimit
import Mathlib.Analysis.Calculus.LocalExtr.Basic

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

set_option maxHeartbeats 1000000 in
/-- Local circle preservation and the inner disk side force the
complex derivative to have positive oriented stretch. This pins
the phase used in the absolute-bank correction. -/
theorem oriented_circle_stretch {F : ℂ→ℂ} {q : ℂ}
    (hq : ‖q‖=1) (hFq : ‖F q‖=1)
    (hd : DifferentiableAt ℂ F q) (hder : deriv F q≠0)
    (hcirc : ∀ᶠ t : ℝ in 𝓝 0,‖F (q*cis t)‖=1)
    (hinside : ∀ᶠ r : ℝ in 𝓝[<] 1,‖F ((r:ℂ)*q)‖≤1) :
    ∃ d : ℝ,0< d∧deriv F q=(d:ℂ)*(F q/q) := by
  have hq0 : q≠0 := norm_pos_iff.1 (by rw [hq];norm_num)
  have hF0 : F q≠0 := norm_pos_iff.1 (by rw [hFq];norm_num)
  let A := deriv F q*q/F q
  have hA0 : A≠0 := div_ne_zero (mul_ne_zero hder hq0) hF0
  let c := fun t : ℝ=>(F (q*cis t)/F q).re
  have hcis := ((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const Complex.I).cexp
  have hcis' : HasDerivAt (fun t : ℝ=>q*cis t) (q*Complex.I) 0 := by
    simpa [cis] using hcis.const_mul q
  have hcd : HasDerivAt c (-(A.im)) 0 := by
    have hF' : HasDerivAt F (deriv F q) (q*cis 0) := by simpa [cis] using hd.hasDerivAt
    have hh : HasDerivAt (fun t : ℝ=>F (q*cis t)) (deriv F q*(q*Complex.I)) 0 := by
      simpa only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,smul_eq_mul,Function.comp_def] using
        hF'.complexToReal_fderiv.comp_hasDerivAt 0 hcis'
    have h := hh.div_const (F q)
    have h' := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 h
    apply h'.congr_deriv
    change (deriv F q*(q*Complex.I)/F q).re= -A.im
    rw [show deriv F q*(q*Complex.I)/F q=A*Complex.I by dsimp [A];ring]
    simp [Complex.mul_re]
  have hc0 : c 0=1 := by simp [c,cis,hF0]
  have hmax : IsLocalMax c 0 := by
    filter_upwards [hcirc] with t ht
    rw [hc0]
    have hnorm : ‖F (q*cis t)/F q‖=1 := by rw [norm_div,ht,hFq,div_one]
    exact (Complex.re_le_norm _).trans_eq hnorm
  have him : A.im=0 := neg_eq_zero.mp (hmax.hasDerivAt_eq_zero hcd)
  let f := fun r : ℝ=>(F ((r:ℂ)*q)/F q).re
  have hfd : HasDerivAt f A.re 1 := by
    have hx : HasDerivAt (fun r : ℝ=>(r:ℂ)*q) q 1 := by
      simpa using ((hasDerivAt_id (1:ℝ)).ofReal_comp).mul_const q
    have hF' : HasDerivAt F (deriv F q) (((1:ℝ):ℂ)*q) := by simpa using hd.hasDerivAt
    have hh : HasDerivAt (fun r : ℝ=>F ((r:ℂ)*q)) (deriv F q*q) 1 := by
      simpa only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply,smul_eq_mul,Function.comp_def] using
        hF'.complexToReal_fderiv.comp_hasDerivAt 1 hx
    have h := hh.div_const (F q)
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt 1 h
  have hf1 : f 1=1 := by simp [f,hF0]
  have hsl := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (1:ℝ)∉Iio 1)).1
    (hfd.hasDerivWithinAt (s:=Iio 1))
  have hre : 0≤A.re := by
    apply ge_of_tendsto hsl
    filter_upwards [hinside,self_mem_nhdsWithin] with t ht ht'
    have ht1 : t<1 := ht'
    have hfn : f t≤1 := by
      have he := Complex.re_le_norm (F ((t:ℂ)*q)/F q)
      rw [norm_div,hFq,div_one] at he
      exact he.trans ht
    rw [slope_def_field,hf1]
    exact div_nonneg_of_nonpos (sub_nonpos.2 hfn) (sub_nonpos.2 ht1.le)
  have hAre : A=(A.re:ℂ) := Complex.ext (by simp) (by simpa using him)
  have hp : 0<A.re := by
    by_contra! h
    have hz : A.re=0 := le_antisymm h hre
    exact hA0 (by rw [hAre,hz,Complex.ofReal_zero])
  refine ⟨A.re,hp,?_⟩
  rw [←hAre]
  dsimp [A]
  field_simp [hq0,hF0]

end IGBlueprint.Lib.N24_3
