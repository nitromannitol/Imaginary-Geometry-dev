import IGBlueprint.Lib.RadialFlow
import IGBlueprint.Lib.N4_1CorrA

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- Real-oriented differentiation of the transition on the circle.
The derivative argument is the actual difference of lifted angles,
with the positive real stretch supplying its modulus. -/
theorem circle_transition_argument {F : ℂ → ℂ} {ell : ℝ → ℝ} {x d : ℝ}
    (hF : DifferentiableAt ℂ F (cis x)) (hd : HasDerivAt ell d x) (hdp : 0<d)
    (he : (fun y=>F (cis y))=ᶠ[𝓝 x] (fun y=>cis (ell y))) :
    ArgOf (ell x-x) (deriv F (cis x)) := by
  have hcis (y : ℝ) : HasDerivAt (fun θ : ℝ=>cis θ) (cis y*Complex.I) y := by
    have H := ((hasDerivAt_id y).ofReal_comp.mul_const Complex.I).cexp
    simpa [cis] using H
  have hleft := hF.hasDerivAt.comp x (hcis x)
  have hright := (hcis (ell x)).scomp x hd
  have heq := hleft.unique (hright.congr_of_eventuallyEq he)
  have hcisne (y : ℝ) : cis y≠0 := Complex.exp_ne_zero _
  have hm : deriv F (cis x)=(d:ℂ)*cis (ell x-x) := by
    have he' : deriv F (cis x)*(cis x*Complex.I)=(d:ℂ)*(cis (ell x)*Complex.I) := by
      simpa [smul_eq_mul] using heq
    apply mul_right_cancel₀ (mul_ne_zero (hcisne x) Complex.I_ne_zero)
    rw [he']
    have hphase : cis (ell x-x)*cis x=cis (ell x) := by
      unfold cis
      rw [←Complex.exp_add]
      congr 1
      push_cast
      ring
    calc (d:ℂ)*(cis (ell x)*Complex.I)=(d:ℂ)*((cis (ell x-x)*cis x)*Complex.I) := by rw [hphase]
    _=(d:ℂ)*cis (ell x-x)*(cis x*Complex.I) := by ring
  refine ⟨?_,?_⟩
  · rw [hm]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hdp.ne') (hcisne _)
  · rw [hm]
    simp [norm_mul,norm_cis,Complex.norm_real,abs_of_pos hdp]

/-- The argument-jump quotient at a marked circle point has a nonzero
finite extension there. This is the actual divided difference used
when coincident mark jumps cancel. -/
theorem circle_mark_ratio_limit {F : ℂ → ℂ} {y : ℂ}
    (hy : y≠0) (hFy : F y≠0) (hF : DifferentiableAt ℂ F y)
    (hder : deriv F y≠0) :
    Tendsto (fun z=>(1-F z/F y)/(1-z/y)) (𝓝[≠] y)
      (𝓝 (y/F y*deriv F y)) ∧ y/F y*deriv F y≠0 := by
  refine ⟨?_,mul_ne_zero (div_ne_zero hy hFy) hder⟩
  have h := (hF.hasDerivAt.tendsto_slope.const_mul (y/F y))
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hzy : z≠y := hz
  simp only [slope,smul_eq_mul,vsub_eq_sub]
  have hden : 1-z/y≠0 := by
    intro hh
    have he : z/y=1 := by linear_combination -hh
    have he' := (div_eq_iff hy).1 he
    exact hzy (by simpa using he')
  field_simp [hy,hFy,hzy,sub_ne_zero.mpr hzy,hden] <;> ring

end IGBlueprint.Lib.N24_3
