import IGBlueprint.Lib.N25_2GffLaw
import LQGMetric.Field.CircleAvgIndep
import QuantumZipper.Proofs.LQG.WedgeRestriction

/-! Gaussian process laws of the actual bounded-domain smooth test
readings and their coordinatewise almost sure limits. No change to the
original field probability space is needed. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory QuantumZipper LQGMetric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N76_1ProcessLaw

/-- An arbitrary measurable coordinatewise limit of the same actual
zero-boundary sample's smooth test evaluations is centered Gaussian,
and has the limiting Green covariances. -/
theorem actual_process_limit {U : Window} (hU : ZBAdmissible U) {T : Type*}
    (φ : ℕ→T→Test U) (X : T→Fld U→ℝ) (hXm : ∀ t,Measurable (X t))
    (hlim : ∀ t,∀ᵐ g∂gffLaw U (fun _=>0),Tendsto (fun n=>g (φ n t)) atTop (𝓝 (X t g))) :
    let P := gffLaw U (fun _=>0)
    IsGaussianProcess X P ∧ (∀ t,∫ g,X t g∂P=0) ∧
    ∀ s t,Tendsto (fun n=>zeroGFFTestCov U (φ n s) (φ n t)) atTop (𝓝 cov[X s,X t;P]) := by
  let P := gffLaw U (fun _=>0)
  letI : IsProbabilityMeasure P := N25_2.isProbabilityMeasure_gffLaw hU locallyIntegrableOn_zero
  have hg := (N25_2.isZeroBoundaryGFF_gffLaw_zero hU).process
  let Y (n : ℕ) (t : T) (g : Fld U) := g (φ n t)
  have hG (n : ℕ) : IsGaussianProcess (Y n) P := by
    exact hg.gaussian.comp_right (φ n)
  have h0 (n : ℕ) (t : T) : P[Y n t]=0 := hg.centered (φ n t)
  have hcov (n : ℕ) (s t : T) : cov[Y n s,Y n t;P]=zeroGFFTestCov U (φ n s) (φ n t) := hg.covariance_eq _ _
  refine ⟨CircleAvgIndep.isGaussianProcess_of_ae_tendsto hG h0 hXm hlim,fun t=>?_,fun s t=>?_⟩
  · exact (CircleAvgIndep.gaussian_of_ae_tendsto (fun n=>(hG n).hasGaussianLaw_eval t) (fun n=>h0 n t)
      (hXm t).aemeasurable (hlim t)).2.1
  · exact (CircleAvgIndep.tendsto_covariance_of_ae_tendsto hG h0 hXm hlim s t).congr (fun n=>hcov n s t)

/-- Centered Gaussian processes with the same pair covariances have
exactly the same law on the full coordinate path space. -/
theorem path_law_eq {Ω Ω' T : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : T→Ω→ℝ} {Y : T→Ω'→ℝ} (hX : IsGaussianProcess X P) (hY : IsGaussianProcess Y Q)
    (hXm : ∀ t,Measurable (X t)) (hYm : ∀ t,Measurable (Y t))
    (hX0 : ∀ t,∫ ω,X t ω∂P=0) (hY0 : ∀ t,∫ ω,Y t ω∂Q=0)
    (hcov : ∀ s t,cov[X s,X t;P]=cov[Y s,Y t;Q]) :
    P.map (fun ω t=>X t ω)=Q.map (fun ω t=>Y t ω) := by
  have hmX : Measurable (fun ω t=>X t ω) := measurable_pi_iff.2 hXm
  have hmY : Measurable (fun ω t=>Y t ω) := measurable_pi_iff.2 hYm
  have hfin (I : Finset T) : (P.map (fun ω t=>X t ω)).map I.restrict=
      (Q.map (fun ω t=>Y t ω)).map I.restrict := by
    rw [Measure.map_map (Finset.measurable_restrict I) hmX,Measure.map_map (Finset.measurable_restrict I) hmY]
    exact WedgeRes.map_eq_of_gaussian_vec (U:=fun i : I=>X i.val) (V:=fun i : I=>Y i.val)
      (hX.hasGaussianLaw I) (hY.hasGaussianLaw I) (fun i=>hXm _) (fun i=>hYm _)
      (fun i=>(hX.hasGaussianLaw_eval i.val).memLp_two) (fun i=>(hY.hasGaussianLaw_eval i.val).memLp_two)
      (fun i=>hX0 _) (fun i=>hY0 _) (fun i j=>hcov _ _)
  exact IsProjectiveLimit.unique (P:=fun I=>(Q.map (fun ω t=>Y t ω)).map I.restrict) hfin (fun _=>rfl)

end IGBlueprint.Lib.N76_1ProcessLaw

#print axioms IGBlueprint.Lib.N76_1ProcessLaw.actual_process_limit
#print axioms IGBlueprint.Lib.N76_1ProcessLaw.path_law_eq
