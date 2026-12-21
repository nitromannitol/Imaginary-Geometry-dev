import IGBlueprint.Lib.N21_3TestMean
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Complex.RealDeriv

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib

/-- Differentiate a Gaussian conditional character in an integrable,
mass-zero real direction. Integrability of the tested field suffices;
the random conditional mean need not be bounded. -/
theorem condExp_twisted_mean {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {X : Ω→ℝ} (hX : Integrable X P) {Z : Ω→ℂ} (hZ : Measurable[mΩ] Z) (hZb : ∀ x,‖Z x‖≤1)
    {m c V C P₀ : Ω→ℝ}
    (hchar : ∀ ξ : ℝ,P[fun x=>Z x*cis (ξ*X x)|G]=ᵐ[P]
      fun x=>charGaussian (c x+ξ*m x) (ξ^2*V x+2*ξ*C x+P₀ x)) :
    P[fun x=>Z x*(Complex.I*(X x:ℂ))|G]=ᵐ[P]
      fun x=>charGaussian (c x) (P₀ x)*(Complex.I*(m x:ℂ)-(C x:ℂ)) := by
  let ε (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hε (n : ℕ) : 0<ε n := by unfold ε;positivity
  have hεlim : Tendsto ε atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n=>(hε n).ne'⟩
  let F (ξ : ℝ) (x : Ω) := Z x*cis (ξ*X x)
  let D (n : ℕ) (x : Ω) := (ε n)⁻¹ • (F (ε n) x-F 0 x)
  have hFm (ξ : ℝ) : AEStronglyMeasurable[mΩ] (F ξ) P :=
    hZ.aestronglyMeasurable.mul ((N21_2.continuous_cis.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hX.aestronglyMeasurable)
  have hFb (ξ : ℝ) (x : Ω) : ‖F ξ x‖≤1 := by
    unfold F
    rw [norm_mul,IGBlueprint.Lib.norm_cis,mul_one]
    exact hZb x
  have hFi (ξ : ℝ) : Integrable (F ξ) P := Integrable.of_bound (hFm ξ) 1 (ae_of_all _ (hFb ξ))
  have hDm (n : ℕ) : AEStronglyMeasurable[mΩ] (D n) P := by
    change AEStronglyMeasurable[mΩ] ((ε n)⁻¹ • (F (ε n)-F 0)) P
    exact ((hFm _).sub (hFm 0)).const_smul _
  have hDb (n : ℕ) (x : Ω) : ‖D n x‖≤‖X x‖ := by
    have hδ : 0≤ε n := (hε n).le
    have he : F (ε n) x-F 0 x=Z x*(Complex.exp (Complex.I*((ε n*X x:ℝ):ℂ))-1) := by
      unfold F cis
      simp only [zero_mul,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
      rw [mul_sub,mul_one,mul_comm Complex.I]
    unfold D
    rw [he,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos (hε n),norm_mul]
    calc
      _ ≤ (ε n)⁻¹*(1*‖ε n*X x‖) := by
        gcongr
        · exact hZb x
        · exact Real.norm_exp_I_mul_ofReal_sub_one_le
      _ = ‖X x‖ := by rw [one_mul,norm_mul,Real.norm_eq_abs (ε n),abs_of_pos (hε n),← mul_assoc,inv_mul_cancel₀ (hε n).ne',one_mul]
  have hDlim : ∀ᵐ x∂P,Tendsto (fun n=>D n x) atTop (𝓝 (Z x*(Complex.I*(X x:ℂ)))) := by
    apply Eventually.of_forall
    intro x
    have hd := (((hasDerivAt_id (0:ℝ)).mul_const (X x)).ofReal_comp.mul_const Complex.I).cexp.const_mul (Z x)
    have hh : HasDerivAt (fun ξ=>F ξ x) (Z x*(Complex.I*(X x:ℂ))) 0 := by
      have heq : (fun ξ=>F ξ x)=fun ξ : ℝ=>Z x*Complex.exp ((ξ:ℂ)*(X x:ℂ)*Complex.I) := by
        funext ξ
        simp [F,cis]
      rw [heq]
      simpa [mul_comm] using hd
    have ht := (hasDerivAt_iff_tendsto_slope_zero.1 hh).comp hεlim
    simpa [D,Function.comp_def,zero_add] using ht
  have hL := tendsto_condExpL1_of_dominated_convergence hG (fun x=>‖X x‖)
    hDm hX.norm (fun n=>ae_of_all _ (hDb n)) hDlim
  obtain ⟨k,hk,hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  have hcond (n : ℕ) : (condExpL1 hG P (D n) : Ω→ℂ)=ᵐ[P]
      fun x=>(ε n)⁻¹ • (charGaussian (c x+ε n*m x) ((ε n)^2*V x+2*ε n*C x+P₀ x)-
        charGaussian (c x) (P₀ x)) := by
    refine (condExp_ae_eq_condExpL1 hG _).symm.trans ?_
    change P[(ε n)⁻¹ • (F (ε n)-F 0) | G]=ᵐ[P] _
    refine (condExp_smul _ _ _).trans ?_
    refine ((condExp_sub (hFi (ε n)) (hFi 0) G).const_smul _).trans ?_
    filter_upwards [hchar (ε n),hchar 0] with x h1 h0
    change (ε n)⁻¹ • (P[F (ε n)|G] x-P[F 0|G] x)=_
    unfold F at *
    rw [h1,h0]
    simp
  have hclin (x : Ω) : Tendsto (fun n=>(ε n)⁻¹ •
      (charGaussian (c x+ε n*m x) ((ε n)^2*V x+2*ε n*C x+P₀ x)-charGaussian (c x) (P₀ x)))
      atTop (𝓝 (charGaussian (c x) (P₀ x)*(Complex.I*(m x:ℂ)-(C x:ℂ)))) := by
    have hm := ((hasDerivAt_id (0:ℝ)).mul_const (m x)).const_add (c x)
    have hv := ((((hasDerivAt_pow 2 (0:ℝ)).mul_const (V x)).add
      (((hasDerivAt_id (0:ℝ)).const_mul 2).mul_const (C x))).add_const (P₀ x))
    have hd := (hm.ofReal_comp.const_mul Complex.I).sub (hv.ofReal_comp.div_const 2)
    have hh := hd.cexp
    have h' : HasDerivAt (fun ξ : ℝ=>charGaussian (c x+ξ*m x) (ξ^2*V x+2*ξ*C x+P₀ x))
        (charGaussian (c x) (P₀ x)*(Complex.I*(m x:ℂ)-(C x:ℂ))) 0 := by
      convert hh using 1 <;> simp [charGaussian] <;> ring
    have ht := (hasDerivAt_iff_tendsto_slope_zero.1 h').comp hεlim
    simpa [Function.comp_def,zero_add] using ht
  filter_upwards [hlim,ae_all_iff.2 hcond,condExp_ae_eq_condExpL1 hG (fun x=>Z x*(Complex.I*(X x:ℂ)))] with x hx hc he
  rw [he]
  have hh := (hclin x).comp hk.tendsto_atTop
  exact tendsto_nhds_unique hx (hh.congr fun n=>(hc (k n)).symm)

end IGBlueprint.Lib.N21_3
