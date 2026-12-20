import IGBlueprint.Lib.N59_2CoverArgument
import IGBlueprint.Lib.N5_3LiftEdge

set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex
namespace IGBlueprint.Lib.N59_2
open N4_5X N4_2 N5_3LiftDivide N5_3LiftEdge

/-- The real lift of the outward exponential chart is calibrated at its
positive end. This is a real limit, without an integer ambiguity. -/
theorem cover_argument_infinity :
    Tendsto (fun v : ℂ => Real.pi-2*v.arg+(-I/v).im-2*(1-exp (-I/v)).arg)
      (cocompact ℂ⊓𝓟 H) (𝓝 0) := by
  let l := cocompact ℂ⊓𝓟 H
  let T (v : ℂ) := -I/v
  have hH : ∀ᶠ v in l,v∈H := mem_inf_of_right (mem_principal_self _)
  have hT0 : Tendsto T l (𝓝 0) := by
    have hi : Tendsto (fun v : ℂ => v⁻¹) l (𝓝 0) := by
      change Tendsto (fun v : ℂ => v⁻¹) (cocompact ℂ⊓𝓟 H) (𝓝 0)
      rw [←Metric.cobounded_eq_cocompact]
      exact tendsto_inv₀_cobounded.mono_left inf_le_left
    simpa only [T,div_eq_mul_inv,mul_zero] using (tendsto_const_nhds (x:=(-I:ℂ))).mul hi
  have hT : Tendsto T l (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hT0,hH.mono fun v hv => ?_⟩
    have hv0 : v≠0 := fun h => by simpa [h,H,QuantumZipper.H] using hv
    exact div_ne_zero (neg_ne_zero.mpr I_ne_zero) hv0
  have hexp : Tendsto (fun w : ℂ => (exp w-1)/w) (𝓝[≠] (0:ℂ)) (𝓝 1) := by
    have hd := (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_exp 0))
    have he : slope Complex.exp 0 = (fun w : ℂ => (exp w-1)/w) := by
      funext w
      rw [slope_def_field,sub_zero,exp_zero]
    rw [he] at hd
    simpa only [exp_zero] using hd
  let P (v : ℂ) := v*(1-exp (T v))
  have hP : Tendsto P l (𝓝 I) := by
    have h := (tendsto_const_nhds (x:=I)).mul (hexp.comp hT : Tendsto (fun v => (exp (T v)-1)/T v) l (𝓝 1))
    have he : (fun v => I*((exp (T v)-1)/T v))=ᶠ[l] P := hH.mono fun v hv => by
      have hv0 : v≠0 := fun h => by simpa [h,H,QuantumZipper.H] using hv
      dsimp [T,P]
      field_simp [hv0,I_ne_zero]
      ring
    simpa using h.congr' he
  have harg : Tendsto (fun v => (P v).arg) l (𝓝 (Real.pi/2)) := by
    simpa only [Function.comp_def,arg_I] using (continuousAt_arg (x:=I) (Or.inr (by simp))).tendsto.comp hP
  have him : ∀ᶠ v in l,0<(P v).im := (continuous_im.tendsto I).comp hP |>.eventually (Ioi_mem_nhds (show 0<I.im by simp))
  have heq : (fun v => v.arg+(1-exp (T v)).arg) =ᶠ[l] (fun v => (P v).arg) := by
    filter_upwards [hH,him] with v hv hp
    have hv0 : v≠0 := fun h => by simpa [h,H,QuantumZipper.H] using hv
    have hw0 : 1-exp (T v)≠0 := cover_exp_ne hv
    have hpos : 0<(1-exp (T v)).re := by
      rw [sub_re,one_re,sub_pos]
      exact (re_le_norm _).trans_lt (cover_exp_small hv)
    have h1 := arg_nonneg_iff.2 (le_of_lt (show 0<v.im from hv))
    have h2 := arg_lt_pi_iff.2 (Or.inr (ne_of_gt (show 0<v.im from hv)))
    have h3 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hpos)
    have h4 := arg_nonneg_iff.2 hp.le
    have h5 := arg_lt_pi_iff.2 (Or.inr hp.ne')
    apply eq_of_argOf_of_abs_sub_lt (argOf_mul (argOf_arg hv0) (argOf_arg hw0))
      (argOf_arg (mul_ne_zero hv0 hw0))
    rw [abs_lt] at h3 ⊢
    constructor <;> linarith [Real.pi_pos]
  have hsum : Tendsto (fun v => v.arg+(1-exp (T v)).arg) l (𝓝 (Real.pi/2)) :=
    harg.congr' heq.symm
  have hIm := continuous_im.tendsto 0 |>.comp hT0
  have hL := (tendsto_const_nhds (x:=Real.pi)).sub ((tendsto_const_nhds (x:=(2:ℝ))).mul hsum) |>.add hIm
  have he : (fun v => Real.pi-2*(v.arg+(1-exp (T v)).arg)+(T v).im)=
      fun v => Real.pi-2*v.arg+(-I/v).im-2*(1-exp (-I/v)).arg := by
    funext v
    dsimp [T]
    ring
  rw [←he]
  convert hL using 1 <;> norm_num <;> ring

end IGBlueprint.Lib.N59_2
