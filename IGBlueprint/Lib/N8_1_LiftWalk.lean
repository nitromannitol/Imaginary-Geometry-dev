import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_2Couple
import IGBlueprint.Lib.N8_1_PassValueMeas
import IGBlueprint.Lib.N8_1_WalkValue
import IGBlueprint.Lib.N8_1_TravelSub
/-! 8.1/52: the continuation limit at a walked step. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem LiftWalk {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (hk : ordinary k) (h : Travels k s p q) (hr : ¬p.2.1.ready) (N : ℕ)
    {f : CodedCursor → ℝ} {g : ℕ → CodedCursor → ℝ}
    (hf : Measurable f) (hg : ∀ n, Measurable (g n)) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, |f x| ≤ C) (hd : ∀ n x, |g n x| ≤ C)
    (hl : Tendsto (fun n => passValue k s N (g n) (afterWalk k s (q n))) atTop
      (𝓝 (passValue k s N f (afterWalk k s p)))) :
    Tendsto (fun n => passValue k s (N+1) (g n) (q n)) atTop
      (𝓝 (passValue k s (N+1) f p)) := by
  obtain ⟨hready, -, -⟩ := pass_cases (k:=k) h.good h.goods h.moving
  have hqr : ∀ n, ¬(q n).2.1.ready := fun n hn => hr ((hready n).1 hn)
  rw [WalkValue hk h.good h.live hr N hf hC hb]
  have e : (fun n => passValue k s (N+1) (g n) (q n)) = fun n =>
      passValue k s N (g n) (afterWalk k s (q n)) :=
    funext fun n => WalkValue hk (h.goods n) (h.lives n) (hqr n) N (hg n) hC (hd n)
  rw [e]
  exact hl

end IGBlueprint.Lib.N8_1StageAlign
