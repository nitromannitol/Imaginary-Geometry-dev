import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N61_1B
import InteractingSLE.Spec.Supplement.GW2NuConv
import InteractingSLE.Spec.Supplement.GW2SmkMarks
import InteractingSLE.Spec.Sec7.ColCovIncoming
import InteractingSLE.Spec.Sec7.Lemma76EJunction
import InteractingSLE.Spec.Restart.FlowStopIdentLLTerminal
import InteractingSLE.Spec.Supplement.LPProbReflect
import IGBlueprint.Lib.N8_1_EndPointwise
import IGBlueprint.Lib.N8_1_EndUnsplit

/-! Card 50 of node 8.1: the end words move after dropping finitely many indices. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
open InteractingSLE.MartChar.RealFlow

theorem EndMoving {k : ℝ} {s : Side} {w : Word} {v : ℕ → Word} {a : Stage} {b : ℕ → Stage}
    (hk : ordinary k) (hw : w.ordered) (hv : PassMoving w v)
    (ha : FireOK k s w a) (ht : a.life ≠ ⊤) (hp : 0 < a.life)
    (hb : ∀ n, FireOK k s (v n) (b n)) {d : ℕ → ℝ≥0}
    (hd : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 1))
    (hs : ∀ n, ScaledHit w (v n) a (b n) (d n)) :
    ∃ M : ℕ, PassMoving (endWord a w) (fun n => endWord (b (n+M)) (v (n+M))) := by
  have hbt : ∀ n, (b n).life ≠ ⊤ := fun n => by
    rw [(hs n).life]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ht
  have hpt := EndPointwise hk hw hv ha ht hp hb hd hs
  have hside : ∀ r : Side, ∀ᶠ n in atTop, ∀ i : ℕ,
      position (endWord a w) r i = 0 ↔ position (endWord (b n) (v n)) r i = 0 := by
    intro r
    have h1 : ∀ᶠ n in atTop, ∀ i : Fin (w.atSide r).length,
        position (endWord a w) r i = 0 ↔ position (endWord (b n) (v n)) r i = 0 :=
      eventually_all.2 fun i => (hpt r i).2
    filter_upwards [h1] with n hn i
    rcases lt_or_ge i (w.atSide r).length with hi | hi
    · exact hn ⟨i, hi⟩
    · exact iff_of_true (position_of_le (by rw [length_endWord]; exact hi))
        (position_of_le (by rw [length_endWord, passMoving_length hv]; exact hi))
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((hside .left).and (hside .right))
  refine ⟨M, fun n r => ?_, fun n r i => ?_, fun r i => ?_, fun r i j h0 hij n => ?_⟩
  · rw [(EndCoordinates (hb (n+M)) (hbt _) r).1, (EndCoordinates ha ht r).1]
    exact hv.1 (n+M) r
  · have h := hM (n+M) (Nat.le_add_left M n)
    cases r
    · exact h.1 i
    · exact h.2 i
  · exact (hpt r i).1.comp (tendsto_add_atTop_nat M)
  · exact EndUnsplit hk hw hv ha ht hp hb hd hs r i j h0 hij (n+M)

end IGBlueprint.Lib.N8_1StageAlign
