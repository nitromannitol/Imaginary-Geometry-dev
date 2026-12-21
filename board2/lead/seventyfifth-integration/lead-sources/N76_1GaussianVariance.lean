import IGBlueprint.Lib.N76_1EnergyCompare
import IGBlueprint.Lib.N25_2GffLaw

/-! The actual zero-boundary distribution increments are centered
Gaussian with the exact Green variance bounded by the smooth test
coupling energy. -/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory ProbabilityTheory Metric LQGMetric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N76_1GaussianVariance

open N76_1LogCov N76_1EnergyCompare GaussianLQG

/-- The actual distribution coordinate is a centered Gaussian with the
specified zero-boundary Green variance. -/
theorem scalar_law {U : Window} (hU : ZBAdmissible U) (φ : Test U) :
    (gffLaw U (fun _=>0)).map (fun g=>g φ)=gaussianReal 0 (QuantumZipper.zeroGFFTestCov U φ φ).toNNReal := by
  let P := gffLaw U (fun _=>0)
  haveI : IsProbabilityMeasure P := N25_2.isProbabilityMeasure_gffLaw hU locallyIntegrableOn_zero
  have h := (N25_2.isZeroBoundaryGFF_gffLaw_zero hU).process
  have hg := h.gaussian.hasGaussianLaw_eval φ
  change (gffLaw U (fun _=>0)).map (fun g=>(id g) φ)=_
  rw [hg.map_eq_gaussianReal,h.centered φ,←covariance_self (h.gaussian.aemeasurable φ),h.covariance_eq φ φ]

/-- Two smooth probability tests with a controlled transport coupling
have the corresponding variance estimate for their signed difference. -/
theorem covariance_bound {U : Window} (hU : ZBAdmissible U) (p q : Test U)
    (hp : ∫ z,p z=1) (hq : ∫ z,q z=1) (hp0 : ∀ z,0≤p z) (hq0 : ∀ z,0≤q z)
    [IsProbabilityMeasure (weight volume p)] [IsProbabilityMeasure (weight volume q)]
    (hpr : IsRegular (weight volume p)) (hqr : IsRegular (weight volume q))
    {m D : ℝ} (hm : 0 < m) (hD : 0 < D) (hsmall : D*m≤1)
    (hpb : ∀ u : ℂ,∀ r : ℝ,0<r → r≤1 → ((weight volume p) (ball u r)).toReal≤(6/m)*r)
    (hqb : ∀ u : ℂ,∀ r : ℝ,0<r → r≤1 → ((weight volume q) (ball u r)).toReal≤(6/m)*r)
    {P : Measure (ℂ × ℂ)} (hP1 : P.map Prod.fst=weight volume p) (hP2 : P.map Prod.snd=weight volume q)
    (hdisp : P {z | D<‖z.1-z.2‖}=0) :
    QuantumZipper.zeroGFFTestCov U (p-q:Test U) (p-q:Test U)≤14*Real.sqrt (D/m) := by
  let p' : TestC := ⟨p,p.contDiff,p.hasCompactSupport,subset_univ _⟩
  let q' : TestC := ⟨q,q.contDiff,q.hasCompactSupport,subset_univ _⟩
  have hpq : ∫ z,(p-q:Test U) z=0 := by
    simp only [TestFunction.coe_sub,Pi.sub_apply]
    rw [integral_sub (p.continuous.integrable_of_hasCompactSupport p.hasCompactSupport)
      (q.continuous.integrable_of_hasCompactSupport q.hasCompactSupport),hp,hq,sub_self]
  have hV := (variance_le hU (p-q) hpq).2
  change QuantumZipper.zeroGFFTestCov U (p-q:Test U) (p-q:Test U)≤logCov (p'-q':TestC) (p'-q':TestC) at hV
  rw [logCov_sub_self,←logCov_density_eq p' p' hp0 hp0,←logCov_density_eq p' q' hp0 hq0,
    ←logCov_density_eq q' p' hq0 hp0,←logCov_density_eq q' q' hq0 hq0] at hV
  exact hV.trans (coupling_logEnergy_bound hpr hqr hm hD hsmall hpb hqb hP1 hP2 hdisp)

/-- The actual increment of the sample between the pair of tests is
one scalar Gaussian, since every sample is a linear functional. -/
theorem difference_law {U : Window} (hU : ZBAdmissible U) (p q : Test U) :
    (gffLaw U (fun _=>0)).map (fun g=>g p-g q)=
      gaussianReal 0 (QuantumZipper.zeroGFFTestCov U (p-q:Test U) (p-q:Test U)).toNNReal := by
  simpa only [map_sub] using scalar_law hU (p-q)

end IGBlueprint.Lib.N76_1GaussianVariance

#print axioms IGBlueprint.Lib.N76_1GaussianVariance.scalar_law
#print axioms IGBlueprint.Lib.N76_1GaussianVariance.covariance_bound
#print axioms IGBlueprint.Lib.N76_1GaussianVariance.difference_law
