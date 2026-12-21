import IGBlueprint.Lib.N21_2WPZeroMass
import IGBlueprint.Lib.N21_2PlaneCovVec
import IGBlueprint.Lib.N21_3CutNoise
import Mathlib.MeasureTheory.Function.FactorsThrough

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib N21_2 LQGMetric

theorem tested_field_zeroMass_law {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (f : PlaneTest) (hf : mass f=0) :
    HasLaw (fun x : PlanePair p=>x.2.rep f) (gaussianReal 0 (planeCov f f).toNNReal) J := by
  have hr := seed_r_pos hp
  have hFm : Measurable (fun g : WPField p.r=>g.rep f) :=
    (measurable_distOn_apply f).comp (measurable_rep hr)
  have hmap := isWPField_unique hr hJ.2.1 (wpField_isWP p hp)
  have he (g : WPField p.r) : g.rep f=anchorLift hr mass_entrancePlaneAnchor g f := by
    obtain ⟨k,hk⟩ := reduce_eq_iff_window.1 ((reduce_rep hr g).trans (reduce_anchorLift hr mass_entrancePlaneAnchor g).symm)
    rw [hk,shift_apply_window,hf,mul_zero,add_zero]
  refine ⟨(hFm.comp measurable_snd).aemeasurable,?_⟩
  change J.map ((fun g : WPField p.r=>g.rep f) ∘ Prod.snd)=_
  rw [← Measure.map_map hFm measurable_snd,hmap]
  rw [Measure.map_congr (ae_of_all _ he)]
  exact wp_anchored_zeroMass p hp f hf

theorem integrable_tested_field_zeroMass {p : Seed} (hp : p.good) {J : Measure (PlanePair p)}
    (hJ : PlanePrescription p J) (f : PlaneTest) (hf : mass f=0) :
    Integrable (fun x : PlanePair p=>x.2.rep f) J :=
  (tested_field_zeroMass_law hp hJ f hf).integrable (by
    exact (memLp_id_gaussianReal (μ:=0) (v:=(planeCov f f).toNNReal) 1).integrable le_rfl)

theorem mass_lin_test (f g : PlaneTest) (a : ℝ) : mass (a • f+g)=a*mass f+mass g := by
  unfold mass
  change (∫ z,a*f z+g z)=_
  rw [integral_add (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport |>.const_mul a)
    (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport),integral_const_mul]

theorem plane_greenCov_lin {e : PlaneRay} (he : e.generated) (t : ℝ) (f g : PlaneTest) (a : ℝ) :
    greenCov (e.outside t) (a • f+g) (a • f+g)=
      a^2*greenCov (e.outside t) f f+2*a*greenCov (e.outside t) f g+greenCov (e.outside t) g g := by
  calc
    _ = ⟪QuantumZipper.Thm11Asm.covVec (e.outside t) (a • f+g : PlaneTest),
      QuantumZipper.Thm11Asm.covVec (e.outside t) (a • f+g : PlaneTest)⟫ := plane_greenCov_inner he t _ _
    _ = _ := by
      rw [plane_covVec_linear he t f g (a • f+g) a (fun _=>rfl)]
      rw [plane_greenCov_inner he t f f,plane_greenCov_inner he t f g,plane_greenCov_inner he t g g]
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
      rw [real_inner_comm (QuantumZipper.Thm11Asm.covVec (e.outside t) g) (QuantumZipper.Thm11Asm.covVec (e.outside t) f)]
      ring

/-- Conditional expectations in the completed read sigma field can be
computed in the original observation sigma field. -/
theorem condExp_read_eq_observed {Ω H E : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω→H} (hF : Measurable F) {g : Ω→E} (hg : Integrable g P) :
    P[g|readSigma P F]=ᵐ[P] P[g|observed F] := by
  have hO : observed F≤(inferInstance : MeasurableSpace Ω) := hF.comap_le
  have hle : observed F≤readSigma P F := by
    intro A hA
    exact MeasurableSpace.measurableSet_generateFrom ⟨hO _ hA,A,hA,ae_of_all _ fun _=>Iff.rfl⟩
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq (readSigma_le P F) hg
    (fun _ _ _=>integrable_condExp.integrableOn) (fun A hA _=>?_ )
    (stronglyMeasurable_condExp.mono hle).aestronglyMeasurable
  obtain ⟨B,hB,hAB⟩ := known_of_readSigma P F hA
  have hAB' : A=ᵐ[P] B := hAB.mono fun _ h=>propext h
  rw [setIntegral_congr_set hAB',setIntegral_condExp hO hg hB,setIntegral_congr_set hAB']

theorem exists_record_condExp {Ω H E : Type} [MeasurableSpace Ω] [MeasurableSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω→H} (hF : Measurable F) {g : Ω→E} (hg : Integrable g P) :
    ∃ c : H→E,Measurable c ∧ P[g | readSigma P F]=ᵐ[P] c ∘ F := by
  obtain ⟨c,hcm,hc⟩ := (stronglyMeasurable_condExp (m:=observed F) (μ:=P) (f:=g)).measurable.exists_eq_measurable_comp
  exact ⟨c,hcm,(condExp_read_eq_observed hF hg).trans (ae_of_all _ fun x=>congrFun hc x)⟩

end IGBlueprint.Lib.N21_3
