import IGBlueprint.Lib.N8_1_FireJoin
import IGBlueprint.Lib.N8_1_AppendSync
import IGBlueprint.Lib.N8_1_TravelSub
import IGBlueprint.Lib.N8_1_FireSource

/-! 8.1/94: firing preserves synchronization -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem FireSync {k : ℝ} {s : Side} {u : Wall} {v : ℕ → Wall} {p : CodedCursor}
    {q : ℕ → CodedCursor} (h : Travels k s p q)
    (hs : Sync8 s u v p.2.2.2 (fun n => (q n).2.2.2))
    {a : Stage} {b : ℕ → Stage} (ha : FireOK k s p.2.1 a)
    (hb : ∀ n, FireOK k s (q n).2.1 (b n))
    (hr : Source8 k s u p a) (ht : ∀ n, Source8 k s (v n) (q n) (b n)) :
    Sync8 s u v (afterFire p a).2.2.2 (fun n => (afterFire (q n) (b n)).2.2.2) := by
  obtain ⟨B, hB, hBP⟩ := FireJoin ha hr
  have h' : ∀ n, ∃ D : Curve, (afterFire (q n) (b n)).2.2.2 = (q n).2.2.2.join D ∧
      Piece8 s (v n) (q n).2.2.2 D 0 := fun n => FireJoin (hb n) (ht n)
  choose D hD hDP using h'
  rw [hB, funext hD]
  exact AppendSync hs h.pasts hBP hDP

end IGBlueprint.Lib.N8_1StageAlign
