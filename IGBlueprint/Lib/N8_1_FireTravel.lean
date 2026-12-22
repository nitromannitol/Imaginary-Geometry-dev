import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_1_CursorMoves
import IGBlueprint.Lib.N8_1_CodeCompLimit
import IGBlueprint.Lib.N8_1_AttachTip
import IGBlueprint.Lib.N8_1_ZCodeTip
import IGBlueprint.Lib.N8_1_ScaleSequence
import IGBlueprint.Lib.N8_1_ZipLimit
import IGBlueprint.Lib.N8_1_FirePieces

/-! Cursors that travel together still do so after aligned finite fires. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N8_1StageAlign

open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont


theorem FireTravel {k : ℝ} {s : Side} {p : CodedCursor} {q : ℕ → CodedCursor}
    (h : Travels k s p q)
    {a : Stage} {b : ℕ → Stage} (ha : FireOK k s p.2.1 a) (hb : ∀ n, FireOK k s (q n).2.1 (b n))
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hm : ∀ n, AlignAt p.2.1 (q n).2.1 (ε n) a (b n)) (ht : a.life ≠ ⊤)
    (hw : PassMoving (a.reword p.2.1 a.life.toNNReal)
      (fun n => (b n).reword (q n).2.1 (b n).life.toNNReal)) :
    Travels k s (afterFire p a) (fun n => afterFire (q n) (b n)) := by
  have hpast := (FirePieces h ha hb he hm).1
  obtain ⟨d, -, -, htop, -⟩ := ScaleSequence ha hb he hm
  have htb : ∀ n, (b n).life ≠ ⊤ := fun n h => ht ((htop n).1 h)
  have single : ∀ (p : CodedCursor) (a : Stage), FireOK k s p.2.1 a → a.life ≠ ⊤ →
      afterFire p a = (compCode (p.1, zCode a), a.reword p.2.1 a.life.toNNReal, false,
        p.2.2.2.join (mapCurve p.1 a.path)) := by
    intro p a ha ht
    obtain ⟨hg, -, -, -, -, -, -, -, hfr⟩ := ha
    unfold afterFire
    rw [if_neg ht, N42_1WordReads.rewordC_eq hfr,
      ← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg)]
    rfl
  have good : ∀ (w : Word) (a : Stage), FireOK k s w a → a.life ≠ ⊤ →
      PassWordOK k s (a.reword w a.life.toNNReal) := by
    intro w a ha ht
    exact (ha.2.2.2.2.2.2.1 _ (ENNReal.coe_toNNReal ht)).1
  have tip : ∀ (p : CodedCursor), AtTip p → ∀ (w : Word) (a : Stage) (w' : Word),
      FireOK k s w a → a.life ≠ ⊤ →
      AtTip (compCode (p.1, zCode a), w', false, p.2.2.2.join (mapCurve p.1 a.path)) := by
    intro p hp w a w' ha ht
    have hz := ZCodeTip ha ht
    have h0 : a.path.start = pt 0 := by
      rw [N4_3Start.path_start ha.1]
      simp [realPt]
    exact AttachTip hp (path_in_closure_half ha.1) h0 hz.2.1 hz.2.2.1 w'
  have e0 := single p a ha ht
  have en := fun n => single (q n) (b n) (hb n) (htb n)
  rw [e0] at hpast ⊢
  simp only [en] at hpast ⊢
  exact ⟨rfl, fun _ => rfl, tip p h.tip _ a _ ha ht,
    fun n => tip (q n) (h.tips n) _ (b n) _ (hb n) (htb n),
    good _ a ha ht, fun n => good _ (b n) (hb n) (htb n), hw,
    CodeCompLimit h.charts (ZipLimit ha hb he hm ht) (ZCodeTip ha ht).2.1
      (fun n => (ZCodeTip (hb n) (htb n)).2.1),
    hpast⟩

end IGBlueprint.Lib.N8_1StageAlign
