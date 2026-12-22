import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N1_1RestartJoin
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

abbrev Chart8 := C(N42_1ChartRead.K,Sph)

def AtTip (p : CodedCursor) : Prop :=
  p.2.2.2.finish = foldChart p.1 (pt 0)

/-- Cursors that converge along one pass, all still alive and at their tips. -/
structure Travels (k : ℝ) (s : Side) (p : CodedCursor) (q : ℕ → CodedCursor) : Prop where
  live : p.2.2.1 = false
  lives : ∀ n, (q n).2.2.1 = false
  tip : AtTip p
  tips : ∀ n, AtTip (q n)
  good : PassWordOK k s p.2.1
  goods : ∀ n, PassWordOK k s (q n).2.1
  moving : PassMoving p.2.1 (fun n => (q n).2.1)
  charts : Tendsto (fun n => (q n).1) atTop (𝓝 p.1)
  pasts : Tendsto (fun n => (q n).2.2.2) atTop (𝓝 p.2.2.2)

theorem TravelSub {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : Travels k s p q) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) :
    Travels k s p (fun n => q (m n)) := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := h
  refine ⟨h1,fun n => h2 _,h3,fun n => h4 _,h5,fun n => h6 _,?_,h8.comp hm,h9.comp hm⟩
  obtain ⟨a,b,c,d⟩ := h7
  exact ⟨fun n s => a _ s,fun n s i => b _ s i,fun s i => (c s i).comp hm,
    fun s i j h0 he n => d s i j h0 he _⟩

end IGBlueprint.Lib.N8_1StageAlign
