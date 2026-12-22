import IGBlueprint.Lib.N24_3LogGenerator
import Mathlib.Analysis.Calculus.DSlope

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N24_3

/-- The inverse-transition logarithmic increment gives the
mapping-out right derivative, including a moving evaluation point
and a generator which can vanish. -/
theorem mapping_out_increment_limit {ι : Type*} {l : Filter ι}
    {h : ι→ℝ} {y q : ι→ℂ} {y₀ q₀ : ℂ}
    (hh : Tendsto h l (𝓝 0)) (hpos : ∀ᶠ i in l,0< h i)
    (hy : Tendsto y l (𝓝 y₀)) (hq : Tendsto q l (𝓝 q₀))
    (he : ∀ᶠ i in l,y₀=y i*Complex.exp (-(h i:ℂ)*q i)) :
    Tendsto (fun i=>(y i-y₀)/(h i:ℂ)) l (𝓝 (y₀*q₀)) := by
  let v := fun i=> -(h i:ℂ)*q i
  have hhC : Tendsto (fun i=>(h i:ℂ)) l (𝓝 0) := by
    simpa only [Complex.ofReal_zero,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hh
  have hv : Tendsto v l (𝓝 0) := by
    simpa only [neg_zero,zero_mul] using hhC.neg.mul hq
  have hc : ContinuousAt (dslope Complex.exp 0) 0 :=
    continuousAt_dslope_same.2 (Complex.hasDerivAt_exp 0).differentiableAt
  have hd : Tendsto (fun i=>dslope Complex.exp 0 (v i)) l (𝓝 1) := by
    have hlim := hc.tendsto.comp hv
    simpa only [dslope_same,Complex.deriv_exp,Complex.exp_zero,Function.comp_def] using hlim
  have hprod := (hy.mul hq).mul hd
  rw [mul_one] at hprod
  apply hprod.congr'
  filter_upwards [hpos,he] with i hi hei
  have hn : (h i:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hi.ne'
  by_cases hz : q i=0
  · rw [hz,mul_zero,zero_mul]
    simp [hei,hz]
  · have hvn : v i≠0 := mul_ne_zero (neg_ne_zero.mpr hn) hz
    rw [dslope_of_ne _ hvn,slope_def_field,sub_zero,Complex.exp_zero,hei]
    change y i*q i*((Complex.exp (-(h i:ℂ)*q i)-1)/(-(h i:ℂ)*q i))=
      (y i-y i*Complex.exp (-(h i:ℂ)*q i))/(h i:ℂ)
    field_simp [hn,hz]
    ring

/-- The limit of the complete increment quotient is the right
derivative of the actual continuous mapping-out trajectory. -/
theorem mapping_out_right_derivative {s : ℝ} {g q : ℝ→ℂ} {q₀ : ℂ}
    (hg : Tendsto g (𝓝[Ioi s] s) (𝓝 (g s)))
    (hq : Tendsto q (𝓝[Ioi s] s) (𝓝 q₀))
    (he : ∀ᶠ t in 𝓝[Ioi s] s,g s=g t*Complex.exp (-((t-s:ℝ):ℂ)*q t)) :
    HasDerivWithinAt g (g s*q₀) (Ioi s) s := by
  apply (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl s)).2
  have hh : Tendsto (fun t : ℝ=>t-s) (𝓝[Ioi s] s) (𝓝 0) := by
    simpa only [id_eq,sub_self] using (continuousAt_id.tendsto.mono_left (nhdsWithin_le_nhds (a:=s) (s:=Ioi s))).sub
      (tendsto_const_nhds (x:=s))
  have hp : ∀ᶠ t in 𝓝[Ioi s] s,0< t-s :=
    eventually_mem_nhdsWithin.mono fun t ht=>sub_pos.mpr ht
  have hl := mapping_out_increment_limit hh hp hg hq he
  apply hl.congr'
  exact Eventually.of_forall fun t=>by
    dsimp only
    rw [slope_def_module,Complex.real_smul,Complex.ofReal_inv,div_eq_inv_mul]

end IGBlueprint.Lib.N24_3
