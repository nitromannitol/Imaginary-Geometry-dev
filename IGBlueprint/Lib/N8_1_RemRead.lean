import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_FullChart
import IGBlueprint.Lib.N7_3GeomBase
import IGBlueprint.Lib.N7_3GeomTermPiece

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

def rem8 (s : Side) (u : Wall) (C : Curve) : Wall :=
  remCode s u (fun _ => (C, passWord 4 s u, true, id))

def coWall8 {m : ℕ} (b : Fin m → ℝ) (L : Fin (m+1) → ℝ) : Wall := ⟨L 0, coalesceSteps b L⟩

theorem RemRead (s : Side) (u : Wall) : Measurable (rem8 s u) ∧
    ∀ P : Pass, P.side = s → P.data = u → P.good → rem8 s u P.arc = P.remaining := by
  constructor
  · have h : Measurable fun (C : Curve) (_ : ℕ) => (C, passWord 4 s u, true, (id : Sph → Sph)) :=
      measurable_pi_iff.2 fun _ => measurable_id.prodMk measurable_const
    exact (measurable_remCode s u).comp h
  · intro P hs hv hg
    exact remCode_eq_termArc (p := P.toTermArc) (s := s) (v := u)
      (hist := fun _ => (P.arc, passWord 4 s u, true, id)) hs hv ⟨trivial, hg.2⟩ rfl

end IGBlueprint.Lib.N8_1StageAlign
