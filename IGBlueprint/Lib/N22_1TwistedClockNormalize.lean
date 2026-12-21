import IGBlueprint.Lib.N22_1CenterExp
import IGBlueprint.Lib.N22_1TwistedDifference

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Real
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_3

/-- Convert the absolute Gaussian twisted difference tower to the
normalized characteristic martingale of the center increment. The
initial absolute phase is removed by a bounded initial observation. -/
theorem twisted_clock_normalize {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {N D : ℝ≥0→Ω→ℝ} {T : Ω→ℝ≥0} (hN : StronglyAdapted F N)
    (hD : StronglyAdapted F D) (hDi : ∀ t,Integrable (D t) P)
    (hℓ : ∀ t,Measurable[F t] (fun x=>min t (T x))) (C a : ℝ)
    (hTw : ∀ s t : ℝ≥0,s≤t→
      P[fun x=>cis (a*N t x)*(Real.exp (-(a^2*(C-(min t (T x):ℝ)))/2):ℂ)*I*(D t x:ℂ)|F s]=ᵐ[P]
      fun x=>cis (a*N s x)*(Real.exp (-(a^2*(C-(min s (T x):ℝ)))/2):ℂ)*I*(D s x:ℂ)) :
    ∀ s t : ℝ≥0,s≤t→
      P[fun x=>cis (a*(N t x-N 0 x))*(Real.exp (a^2*(min t (T x):ℝ)/2):ℂ)*(D t x:ℂ)|F s]=ᵐ[P]
      fun x=>cis (a*(N s x-N 0 x))*(Real.exp (a^2*(min s (T x):ℝ)/2):ℂ)*(D s x:ℂ) := by
  let Z (t : ℝ≥0) (x : Ω) :=
    cis (a*N t x)*(Real.exp (-(a^2*(C-(min t (T x):ℝ)))/2):ℂ)*I*(D t x:ℂ)
  let w (x : Ω) := (-I)*cis (-a*N 0 x)*(Real.exp (a^2*C/2):ℂ)
  have hW (t : ℝ≥0) : StronglyMeasurable[F t] w :=
    (((N21_2.continuous_cis.measurable.comp (((hN 0).measurable.const_mul (-a)).mono
      (F.mono bot_le) le_rfl)).const_mul (-I)).mul_const _).stronglyMeasurable
  have hb : ∀ᵐ x∂P,‖w x‖≤Real.exp (a^2*C/2) := ae_of_all _ fun x=>by
    change ‖(-I)*cis (-a*N 0 x)*(Real.exp (a^2*C/2):ℂ)‖≤_
    rw [norm_mul,norm_mul,norm_neg,Complex.norm_I,IGBlueprint.Lib.norm_cis,one_mul,one_mul,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  have hZi (t : ℝ≥0) : Integrable (Z t) P := by
    let f (x : Ω) := cis (a*N t x)*(Real.exp (-(a^2*(C-(min t (T x):ℝ)))/2):ℂ)*I
    have hf : Measurable f := by
      apply Measurable.mul_const
      apply Measurable.mul
      · exact N21_2.continuous_cis.measurable.comp (((hN t).measurable.mono (F.le t) le_rfl).const_mul a)
      · have he : Measurable (fun x=> -(a^2*(C-(min t (T x):ℝ)))/2) := by
          exact ((measurable_const.mul (measurable_const.sub (NNReal.continuous_coe.measurable.comp
            ((hℓ t).mono (F.le t) le_rfl)))).neg.div_const 2)
        exact Complex.measurable_ofReal.comp (Real.measurable_exp.comp he)
    have hD' : Integrable (fun x=>(D t x:ℂ)) P := (hDi t).ofReal
    apply hD'.bdd_mul hf.aestronglyMeasurable (c:=Real.exp (a^2*((t:ℝ)-C)/2))
    exact ae_of_all _ fun x=>by
      rw [norm_mul,norm_mul,IGBlueprint.Lib.norm_cis,Complex.norm_I,one_mul,mul_one,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.2
      have hh := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 (min_le_left t (T x))) (sq_nonneg a)
      have hmul : a^2*(min t (T x):ℝ)≤a^2*(t:ℝ) := hh
      nlinarith
  have hEq (t : ℝ≥0) (x : Ω) : w x*Z t x=
      cis (a*(N t x-N 0 x))*(Real.exp (a^2*(min t (T x):ℝ)/2):ℂ)*(D t x:ℂ) := by
    dsimp [w,Z]
    rw [show (-I)*cis (-a*N 0 x)*(Real.exp (a^2*C/2):ℂ)*
      (cis (a*N t x)*(Real.exp (-(a^2*(C-(min t (T x):ℝ)))/2):ℂ)*I*(D t x:ℂ))=
      ((-I)*I)*(cis (-a*N 0 x)*cis (a*N t x))*
      ((Real.exp (a^2*C/2):ℂ)*(Real.exp (-(a^2*(C-(min t (T x):ℝ)))/2):ℂ))*(D t x:ℂ) by ring,
      neg_mul,Complex.I_mul_I,neg_neg,one_mul,←cis_add,←Complex.ofReal_mul,←Real.exp_add]
    congr 2 <;> ring
  intro s t hst
  have hprod (u : ℝ≥0) : Integrable (fun x=>w x*Z u x) P :=
    (hZi u).bdd_mul ((hW u).mono (F.le u)).aestronglyMeasurable hb
  have hCE := condExp_bilin_of_aestronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
    (hW s).aestronglyMeasurable (hprod t) (hZi t)
  have hRead (u : ℝ≥0) : (fun x=>w x*Z u x)=
      (fun x=>cis (a*(N u x-N 0 x))*(Real.exp (a^2*(min u (T x):ℝ)/2):ℂ)*(D u x:ℂ)) :=
    funext (hEq u)
  change P[fun x=>w x*Z t x|F s]=ᵐ[P] (fun x=>w x*P[Z t|F s] x) at hCE
  rw [hRead t] at hCE
  refine hCE.trans ?_
  filter_upwards [hTw s t hst] with x hx
  change P[Z t|F s] x=Z s x at hx
  rw [hx,hEq s x]

end IGBlueprint.Lib.N22_1
