import IGBlueprint.Fields
import SupercriticalConformalCovariance.ZBConformal.Covariance
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Transport the sealed Green form through the common initial chart.
The tests are on the whole observation and may cross the stopped trace;
only their measures are restricted to the sealed open subset. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set TopologicalSpace QuantumZipper QuantumZipper.K3
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

namespace IGBlueprint.Lib.N4_1

private theorem restrict_transport {U V : Opens ℂ} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {D E : Set ℂ} (hDU : D ⊆ U)
    (hD : IsOpen D) (hE : IsOpen E) (hDE : f '' D = E)
    (μ : Measure ℂ) : (((μ.restrict U).map f).restrict E) = (μ.restrict D).map f := by
  have hm : AEMeasurable f (μ.restrict U) := hf.1.continuousOn.aemeasurable U.isOpen.measurableSet
  rw [Measure.restrict_map_of_aemeasurable hm hE.measurableSet,
    Measure.restrict_restrict₀ (hm.nullMeasurableSet_preimage hE.measurableSet)]
  congr 1
  congr 1
  ext x
  constructor
  · rintro ⟨hx,hxU⟩
    obtain ⟨y,hy,he⟩ := hDE.symm ▸ hx
    exact (hf.2.injOn hxU (hDU hy) he.symm) ▸ hy
  · intro hx
    exact ⟨hDE ▸ ⟨x,hx,rfl⟩,hDU hx⟩

private theorem dual_cov_transport_subdomain {U V : Opens ℂ} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {D E : Set ℂ} (hDU : D ⊆ U)
    (hD : IsOpen D) (hE : IsOpen E) (hDE : f '' D = E)
    (μ ν : Measure ℂ) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    dualCov E (zeroSpace E) ((μ.restrict U).map f) ((ν.restrict U).map f) =
      dualCov D (zeroSpace D) μ ν := by
  have hconf : IsConformalOnto f D E :=
    ⟨hD,hf.1.mono hDU,hf.2.injOn.mono hDU,hDE,
      fun z hz => (isConformalOnto hf).deriv_ne z (hDU hz)⟩
  have hnorm (η : Measure ℂ) [IsFiniteMeasure η] :
      dualNormSq E (zeroSpace E) ((η.restrict U).map f) = dualNormSq D (zeroSpace D) η := by
    rw [dualNormSq_zeroSpace_restrict hE, restrict_transport hf hDU hD hE hDE,
      ← dualNormSq_conformal hconf]
  have hm : AEMeasurable f (μ.restrict U) := hf.1.continuousOn.aemeasurable U.isOpen.measurableSet
  have hn : AEMeasurable f (ν.restrict U) := hf.1.continuousOn.aemeasurable U.isOpen.measurableSet
  unfold dualCov
  rw [← AEMeasurable.map_add₀ hm hn, ← Measure.restrict_add, hnorm (μ+ν), hnorm μ, hnorm ν]

/-- Subdomain covariance is invariant for arbitrary ambient tests under a
conformal chart. The sealed set need only be open inside the chart. -/
theorem greenCov_subdomain_transport {U V : Window} {f : ℂ → ℂ}
    (hf : IsConformalBijection f U V) {D E : Set ℂ} (hDU : D ⊆ points U)
    (hD : IsOpen D) (hE : IsOpen E) (hDE : f '' D = E) (φ ψ : Test U) :
    greenCov E (confPushTest hf φ) (confPushTest hf ψ) = greenCov D φ ψ := by
  haveI (ξ : Test U) : IsFiniteMeasure (testMeasPos ξ) :=
    (isGoodMeas_withDensity ξ.continuous ξ.hasCompactSupport).1
  haveI (ξ : Test U) : IsFiniteMeasure (testMeasNeg ξ) :=
    (isGoodMeas_withDensity ξ.continuous.neg ξ.hasCompactSupport.neg).1
  haveI (ξ : Test U) : IsFiniteMeasure (testMeasPos (confPushTest hf ξ)) :=
    (isGoodMeas_withDensity (confPushTest hf ξ).continuous (confPushTest hf ξ).hasCompactSupport).1
  haveI (ξ : Test U) : IsFiniteMeasure (testMeasNeg (confPushTest hf ξ)) :=
    (isGoodMeas_withDensity (confPushTest hf ξ).continuous.neg (confPushTest hf ξ).hasCompactSupport.neg).1
  have hp (ξ : Test U) : testMeasPos (confPushTest hf ξ) = ((testMeasPos ξ).restrict U).map f := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro g
    exact integral_pos_transport_measure hf ξ g g.continuous
  have hn (ξ : Test U) : testMeasNeg (confPushTest hf ξ) = ((testMeasNeg ξ).restrict U).map f := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro g
    exact integral_neg_transport_measure hf ξ g g.continuous
  unfold greenCov zeroGFFTestCov
  simp only [hp, hn, dual_cov_transport_subdomain hf hDU hD hE hDE]

end IGBlueprint.Lib.N4_1
