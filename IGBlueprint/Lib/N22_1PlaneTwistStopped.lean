import IGBlueprint.Lib.N22_1PlanePredictorPin
import IGBlueprint.Lib.N21_3TwistedMean

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped Real NNReal ENNReal RealInnerProductSpace
namespace IGBlueprint.Lib.N22_1
open IGBlueprint N21_3 N21_2 QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB

/-- The ambient plane covariance is bilinear in the actual full tests,
including those that meet the drawn trace. -/
theorem plane_cov_linear_combination {V : Window} (hV : ZBAdmissible V)
    (hVne : (points V).Nonempty) (φ α : PlaneTest) (u a : ℝ) :
    greenCov (points V) (u • φ+a • α : PlaneTest) (u • φ+a • α : PlaneTest)=
      u^2*greenCov (points V) φ φ+2*u*a*greenCov (points V) φ α+
        a^2*greenCov (points V) α α := by
  let L := plane_ambientVectorLin hV hVne
  simp_rw [plane_ambient_cov_eq_inner hV]
  change ⟪L (u • φ+a • α),L (u • φ+a • α)⟫=
      u^2*⟪L φ,L φ⟫+2*u*a*⟪L φ,L α⟫+a^2*⟪L α,L α⟫
  rw [map_add,map_smul,map_smul,inner_add_left,inner_add_right,inner_add_right]
  have hscale (r t : ℝ) (x y : gradClosure V (zeroSpace V)) :
      ⟪r • x,t • y⟫=r*t*⟪x,y⟫ := by
    calc
      ⟪r • x,t • y⟫=r*⟪x,t • y⟫ := real_inner_smul_left x (t • y) r
      _=r*(t*⟪x,y⟫) := congrArg (fun z=>r*z) (real_inner_smul_right x y t)
      _=_ := by ring
  rw [hscale,hscale,hscale,hscale]
  rw [real_inner_comm (L α) (L φ)]
  ring

/-- Differentiation of the full Gaussian conditional law supplies the
absolute (rather than periodic) twisted mean identity at a stopped
history, for any real Fourier parameter and any compact test. -/
theorem plane_twisted_mean_stopped {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {F M : Ω→PlaneField} (hF : Measurable[mΩ] F)
    (V : Ω→Window)
    (hV : ∀ᵐ x∂P,ZBAdmissible (V x) ∧ (points (V x)).Nonempty)
    (hField : GreenGiven (mΩ:=mΩ) P G F M (fun x=>points (V x)))
    (φ α : PlaneTest) (hφ : Integrable (fun x=>F x φ) P) (a : ℝ) :
    P[fun x=>cis (a*F x α)*(Complex.I*(F x φ:ℂ))|G]=ᵐ[P]
      fun x=>charGaussian (a*M x α) (a^2*greenCov (points (V x)) α α)*
        (Complex.I*(M x φ:ℂ)-(a*greenCov (points (V x)) φ α:ℝ)) := by
  have hz : Measurable[mΩ] (fun x=>cis (a*F x α)) :=
    N21_2.continuous_cis.measurable.comp (measurable_const.mul ((measurable_distOn_apply α).comp hF))
  apply @condExp_twisted_mean Ω mΩ P _ G hG _ hφ _ hz (fun x=>by rw [IGBlueprint.Lib.norm_cis])
  intro u
  have hEval : (fun x=>cis (a*F x α)*cis (u*F x φ))=fun x=>cis (F x (u • φ+a • α)) := by
    funext x
    rw [←cis_add,map_add,map_smul,map_smul]
    ring_nf
  rw [hEval]
  refine (hField.2.2 (u • φ+a • α)).trans ?_
  filter_upwards [hV] with x hx
  rw [map_add,map_smul,map_smul,plane_cov_linear_combination hx.1 hx.2]
  congr 1 <;> ring

end IGBlueprint.Lib.N22_1
