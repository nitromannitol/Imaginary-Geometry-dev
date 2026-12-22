import IGBlueprint.Lib.N22_1AmbientGaussian
import IGBlueprint.Lib.N21_2ConditionalGaussianAll
import IGBlueprint.Lib.N22_1GreenPush
import IGBlueprint.Lib.N30_2AmbientCov

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal RealInnerProductSpace
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N22_1 N21_2 LQGMetric N30_2AmbientCov

/-- The actual proper kernel has the full grounded character on one
common event. Its equality to the intrinsic shifted ambient law needs
only the countable determining family. -/
theorem grounded_kernel_chars {U : Window} (hU : ZBAdmissible U)
    {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω→X} {F M : Ω→Fld U}
    {K : Kernel X (Fld U)} [IsMarkovKernel K] (hGiven : Given P R F K) {A : Ω→Window}
    (hAU : ∀ᵐ ω∂P,A ω≤U)
    (hG : GreenGiven P (readSigma P R) F M (fun ω=>points (A ω))) :
    ∀ᵐ ω∂P,∀ φ : Test U,
      (∫ f,cis (f φ)∂K (R ω))=
        charGaussian (M ω φ) (greenCov (points (A ω)) φ φ) := by
  have hComb (c : CoordJ) : ∀ᵐ ω∂P,
      (∫ f,cis (f (comb U c))∂K (R ω))=
        charGaussian (M ω (comb U c)) (greenCov (points (A ω)) (comb U c) (comb U c)) := by
    let u (f:Fld U):=cis (f (comb U c))
    have hu : Measurable u:=(show Measurable cis from by unfold cis;fun_prop).comp (measurable_distOn_apply _)
    exact (condExp_readSigma_given_ae hGiven hu (fun _=>(norm_cis _).le)).symm.trans (hG.2.2 _)
  filter_upwards [ae_all_iff.2 hComb,hAU] with ω hω hsub
  obtain ⟨ν,hν,_,hChar⟩:=exists_ambient_zb_law hU hsub
  letI := hν
  haveI : IsProbabilityMeasure (ν.map (fun T=>T+M ω)) := inferInstance
  have hEq : K (R ω)=ν.map (fun T=>T+M ω) := by
    apply fld_measure_eq_of_comb_char
    intro c
    rw [hω c,ambient_shift_char hChar]
  intro φ
  rw [hEq,ambient_shift_char hChar]

end IGBlueprint.Lib.N25_6
