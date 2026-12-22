import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_BankClock
import IGBlueprint.Lib.N8_1_LocalChange
import IGBlueprint.Lib.N7_3GeomBase

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem BankLabels {P : Pass} (hp : P.good) (hb : bank P.retained.chart P.side = P.arc.openTrace)
    {θ : ℝ → ℝ} (ht : BijOn θ (Ioi 0) (Ioo 0 1)) (hc : ContinuousOn θ (Ici 0))
    (he : ∀ r : ℝ, 0 < r → P.arc.run (θ r) = P.retained.chart (realPt (P.side.sign * r))) :
    ∀ r : ℝ, 0 < r → P.exposed r = local8 P.side P.data P.arc (θ r) := by
  intro r hr
  have hsq : P.side.sign * P.side.sign = 1 := by cases P.side <;> norm_num [Side.sign]
  have hiff : P.original r ↔ ∀ᶠ z in 𝓝 (θ r), P.arc.run z ∈ P.side.physicalRay := by
    constructor
    · intro horig
      exact eventually_run_mem_of_original (q := P.retained) hp.2.2.2.2.1 hp.2.2.1 hb
        (show 0 < P.side.sign * (P.side.sign * r) by rwa [← mul_assoc, hsq, one_mul])
        (ht.mapsTo hr) (he r hr) horig
    · intro h
      have hθc : ContinuousAt θ r := hc.continuousAt (Ici_mem_nhds hr)
      have h1 := hθc.eventually h
      filter_upwards [h1, Ioi_mem_nhds hr] with a h2 h3
      rw [← he a h3]; exact h2
  have hval : P.retained.atReal (P.side.sign * r) = (value (P.arc.run (θ r))).re := by
    unfold Pocket.atReal; rw [he r hr]
  unfold Pass.exposed local8
  rw [hval]
  by_cases h : P.original r
  · rw [if_pos h, if_pos (hiff.1 h)]
  · rw [if_neg h, if_neg (mt hiff.2 h)]

end IGBlueprint.Lib.N8_1StageAlign
