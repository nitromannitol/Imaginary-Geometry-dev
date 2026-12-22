import IGBlueprint.Lib.N29_1V
import IGBlueprint.Lib.N25_6MaxGeneratedSource
import IGBlueprint.Lib.N25_1Root
import IGBlueprint.Lib.N25_1RecordMeas
import IGBlueprint.Lib.N27_1Law

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N29_1

/-- A stopped record of a proper log ray with an arbitrary index of the lift. -/
def logStage (W : Window) (r : PlaneRay) : Prop :=
  ∃ (a : PlaneRay) (j : ℤ), N29_1.LogProps a ∧ Continuous a.tipLog ∧
    r = (a.addIndex j).exitRay W

theorem ProperStage {p : Seed} (hp : p.good) (hq : p.q < 4) {U V : Window} {m : ℂ → ℝ}
    (hu : properData U m) (hv : exitWindow V U) :
    ∀ᵐ y ∂exitJoint p m V U, logStage V y.1 := by
  obtain ⟨Ω,mΩ,hΩ,hne,ν,hν,hν0,Φ,g,hΦ,hg,hProb,hLaw,hAC,hRead⟩ :=
    N22_1.exitFullWitness p hp U V m hu hv
  letI := mΩ
  letI := hΩ
  letI := hne
  letI := hProb
  letI : IsProbabilityMeasure (ν.map Φ) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.aemeasurable).2 inferInstance
  have hgGood : ∀ᵐ ω ∂ν, N29_1.LogProps (g ω) ∧ Continuous (g ω).tipLog :=
    ae_of_ae_map (p := fun a : PlaneRay => N29_1.LogProps a ∧ Continuous a.tipLog) hg.aemeasurable
      (hAC.ae_le ((N29_1.ae_logProps hp hq).and (N29_1.ae_continuous_tipLog hp hq)))
  have hSource : ∀ᵐ ω ∂ν, logStage V (Φ ω).1 := by
    filter_upwards [hRead, hgGood] with ω h hg'
    obtain ⟨i, hi⟩ := h.2
    exact ⟨g ω, i, hg'.1, hg'.2, hi⟩
  rw [← hLaw]
  exact N22_1.ae_map_continuous_pair_sigmaFinite hΦ.aemeasurable (hRead.mono fun _ h => h.1)
    (A := fun y => logStage V y.1) hSource

end IGBlueprint.Lib.N27_1
