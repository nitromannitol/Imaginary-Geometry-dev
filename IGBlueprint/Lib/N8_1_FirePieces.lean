import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_CursorMoves
import IGBlueprint.Lib.N8_1_PieceLimit
import IGBlueprint.Lib.N8_1_ScaleSequence

/-! The accumulated pieces of aligned fires converge. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont


theorem FirePieces {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : Travels k s p q)
    {a : Stage} {b : ℕ → Stage} (ha : FireOK k s p.2.1 a) (hb : ∀ n, FireOK k s (q n).2.1 (b n))
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hm : ∀ n, AlignAt p.2.1 (q n).2.1 (ε n) a (b n)) :
    Tendsto (fun n => (afterFire (q n) (b n)).2.2.2) atTop (𝓝 (afterFire p a).2.2.2) ∧
    ((afterFire p a).2.2.1 = true ↔ a.life = ⊤) ∧
    (∀ n, (afterFire (q n) (b n)).2.2.1 = true ↔ a.life = ⊤) := by
  obtain ⟨d, -, -, htop, hpath⟩ := ScaleSequence ha hb he hm
  have hpiece : ∀ (p : CodedCursor) (a : Stage), a.generated →
      (afterFire p a).2.2.2 = p.2.2.2.join (mapCurve p.1 a.path) := by
    intro p a hg
    rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg)]
    unfold afterFire
    split_ifs <;> rfl
  have hdone : ∀ (p : CodedCursor) (a : Stage), (afterFire p a).2.2.1 = true ↔ a.life = ⊤ := by
    intro p a
    unfold afterFire
    split_ifs with h
    · exact iff_of_true rfl h
    · exact iff_of_false (by simp) h
  have h0 : ∀ a : Stage, a.generated → a.path.start = pt 0 := by
    intro a hg
    rw [N4_3Start.path_start hg]
    simp [realPt]
  refine ⟨?_, hdone p a, fun n => (hdone (q n) (b n)).trans (htop n)⟩
  have := PieceLimit h hpath (path_in_closure_half ha.1)
    (fun n => path_in_closure_half (hb n).1) (h0 a ha.1) (fun n => h0 (b n) (hb n).1)
  rw [hpiece p a ha.1]
  simp only [fun n => hpiece (q n) (b n) (hb n).1]
  exact this

end IGBlueprint.Lib.N8_1StageAlign
