import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_2Couple
import IGBlueprint.Lib.N8_1_TravelSub
import IGBlueprint.Lib.N8_1_ScaleSequence
import IGBlueprint.Lib.N8_1_FireTravel
import IGBlueprint.Lib.N8_1_EndMoving
/-! 8.1/53: a finite fired step keeps the travelling data. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem FiniteTravel {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (hk : ordinary k) (h : Travels k s p q)
    {a : Stage} {b : ℕ → Stage} (ha : FireOK k s p.2.1 a) (hb : ∀ n, FireOK k s (q n).2.1 (b n))
    (hp : 0 < a.life) (ht : a.life ≠ ⊤) {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hm : ∀ n, AlignAt p.2.1 (q n).2.1 (ε n) a (b n)) :
    ∃ M : ℕ, Travels k s (afterFire p a) (fun n => afterFire (q (n+M)) (b (n+M))) := by
  obtain ⟨d, hd, hs, -, -⟩ := ScaleSequence ha hb he hm
  obtain ⟨M, hM⟩ := EndMoving hk h.good.1 h.moving ha ht hp hb hd hs
  have hshift : Tendsto (fun n : ℕ => n + M) atTop atTop := tendsto_add_atTop_nat M
  refine ⟨M, ?_⟩
  exact FireTravel (TravelSub h hshift) ha (fun n => hb (n+M)) (ε := fun n => ε (n+M))
    (he.comp hshift) (fun n => hm (n+M)) ht hM

end IGBlueprint.Lib.N8_1StageAlign
