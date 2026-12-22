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
import IGBlueprint.Lib.N8_1_EndCoordinates

/-! Card 41 of node 8.1: the gap at zero vanishes on the firing side. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
open InteractingSLE.MartChar.RealFlow

theorem ZeroGap {k : ℝ} {s : Side} {w : Word} {a : Stage}
    (ha : FireOK k s w a) (ht : a.life ≠ ⊤) (hw : w.ordered) (hk : ordinary k) :
    gapAt a s 0 = 0 := by
  obtain ⟨hok, _, hnr, _, _⟩ := ha.2.2.2.2.2.2.1 a.life.toNNReal (ENNReal.coe_toNNReal ht)
  change PassWordOK k s (endWord a w) at hok
  change ¬ (endWord a w).ready at hnr
  have hav : -2 < avoid k := by unfold avoid; linarith [hk.1]
  have hcum : (endWord a w).cum s 0 ≤ -2 := by
    by_contra hgt
    push_neg at hgt
    refine hnr (N61_1.ready_of hok.1 fun s' => ?_)
    have h2 : s' = s ∨ s' = s.opp := by cases s <;> cases s' <;> simp [Side.opp]
    rcases h2 with rfl | rfl
    · exact hgt
    · exact hav.trans_le (hok.2 0 le_rfl)
  have hex : ∃ i, ∃ hi : i < ((endWord a w).atSide s).length,
      (((endWord a w).atSide s)[i]'hi).1 = 0 := by
    by_contra hnone
    push_neg at hnone
    have h0 : (endWord a w).cum s 0 = 0 := by
      unfold Word.cum
      refine Finset.sum_eq_zero fun i _ => if_neg ?_
      exact not_le.2 (abs_pos.2 (hnone i.val i.isLt))
    linarith
  obtain ⟨i, hi, h0⟩ := hex
  have hiw : i < (w.atSide s).length := (length_endWord a w s) ▸ hi
  have hpos : position (endWord a w) s i = 0 := by
    unfold position
    rw [List.getD_eq_getElem _ _ hi]
    exact h0
  have hc := (EndCoordinates ha ht s).2 i hiw
  rw [hpos] at hc
  have hgx : gapAt a s (s.sign * position w s i) = 0 :=
    (mul_eq_zero.1 hc.symm).resolve_left (sign_ne_zero' s)
  have hx := sign_position_nonneg hw s i
  have hD := sideW_continuous ha.2.1 s
  have hle1 : sideW a s a.life.toNNReal ≤ rightImg (sideW a s) 0 a.life.toNNReal :=
    le_rightImg hD 0 a.life.toNNReal.coe_nonneg
  have hle2 : rightImg (sideW a s) 0 a.life.toNNReal ≤
      rightImg (sideW a s) (s.sign * position w s i) a.life.toNNReal :=
    rightImg_mono_index hD a.life.toNNReal.coe_nonneg hx
  unfold gapAt at hgx ⊢
  linarith

end IGBlueprint.Lib.N8_1StageAlign
