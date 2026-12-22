import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N8_2Couple
import IGBlueprint.Lib.N8_1_FullChart
import IGBlueprint.Lib.N8_1_TravelSub
/-! 8.1/111: the downward chart code reads the incident chart after the exchange. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
def downCode8 (s : Side) (C : Curve) : Chart8 :=
  compCode (N7_3Pocket.wallChartAt s.opp s.opp.sign C, N8_2From73.exCode)

theorem DownChart (s : Side) :
    Measurable (downCode8 s) ∧ ∀ C, Free8 s C →
      ∀ z : N42_1ChartRead.K, downCode8 s C z = inc8 s C (exchange z) := by
  refine ⟨?_, fun C hC z => ?_⟩
  · exact N42_1RecordOperations.measurable_compCode.comp
      ((N7_3Pocket.measurable_wallChartAt _ _).prodMk measurable_const)
  have hspec : N9_8.ispec C s.opp.sign (incident C s.opp.sign) :=
    (N7_3Pocket.full_ray_pocket hC.1 hC.2.1 hC.2.2).1
  have hfit := (N7_3Pocket.wallChartAt_and_fit (s := s.opp) (x := s.opp.sign)
    (N7_3OnePass.sign_mem_ray _) hspec).1
  have hz := N7_3Pocket.exchange_mem_closure_half z.2
  have h2 := hfit hz
  rw [N7_3Pocket.fill_at _ hz] at h2
  exact (N42_1RecordOperations.compCode_eq
    (fun w => N7_3Pocket.exchange_mem_closure_half w.2) z).trans h2

end IGBlueprint.Lib.N8_1StageAlign
