import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N8_1_TravelSub
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem AttachTip {p : CodedCursor} (hp : AtTip p) {a : Curve} (ha : a.trace ⊆ closure half)
    (h0 : a.start = pt 0) {G : Chart8} (hr : ∀ z, G z ∈ closure half)
    (he : foldChart G (pt 0) = a.finish) (w : Word) :
    AtTip (compCode (p.1,G),w,false,p.2.2.2.join (mapCurve p.1 a)) := by
  have hf : ∀ (F : Chart8) (z : Sph) (hz : z ∈ closure half), foldChart F z = F ⟨z,hz⟩ := by
    intro F z hz
    unfold foldChart
    rw [Function.comp_apply, foldS_eqOn hz]
    simp [N42_1ChartRead.eval, hz]
  have hm := N7_3OnePass.map_ends (continuous_foldChart p.1).continuousOn ha
  have hj : p.2.2.2.finish = (a.map (foldChart p.1)).start := by
    rw [hm.1, h0]; exact hp
  have h00 : pt 0 ∈ closure half := N1_1.pt_mem_cl le_rfl
  have hG : foldChart G (pt 0) = G ⟨pt 0,h00⟩ := hf G _ h00
  have haf : a.finish ∈ closure half := by rw [← he, hG]; exact hr _
  change (p.2.2.2.join (mapCurve p.1 a)).finish = foldChart (compCode (p.1,G)) (pt 0)
  rw [mapCurve_eq_foldChart _ ha, N1_1.join_finish _ _ hj, hm.2, hf p.1 _ haf,
    hf _ _ h00, compCode_eq hr]
  congr 1
  apply Subtype.ext
  change a.finish = G ⟨pt 0,h00⟩
  rw [← he, hG]

end IGBlueprint.Lib.N8_1StageAlign
