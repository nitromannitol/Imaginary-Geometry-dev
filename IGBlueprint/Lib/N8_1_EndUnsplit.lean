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
import IGBlueprint.Lib.N8_1_ScalePath
import IGBlueprint.Lib.N8_1_EndCoordinates
import IGBlueprint.Lib.N8_1_GapAlive
import IGBlueprint.Lib.N8_1_AliveGapLimit
import IGBlueprint.Lib.N8_1_EndPointwise

/-! Card 49 of node 8.1: coinciding nonzero end marks coincide along the sequence. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
open InteractingSLE.MartChar.RealFlow

theorem EndUnsplit {k : ℝ} {s : Side} {w : Word} {v : ℕ → Word} {a : Stage} {b : ℕ → Stage}
    (hk : ordinary k) (hw : w.ordered) (hv : PassMoving w v)
    (ha : FireOK k s w a) (ht : a.life ≠ ⊤) (hp : 0 < a.life)
    (hb : ∀ n, FireOK k s (v n) (b n)) {d : ℕ → ℝ≥0}
    (hd : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 1))
    (hs : ∀ n, ScaledHit w (v n) a (b n) (d n)) (r : Side) (i j : ℕ)
    (hi : position (endWord a w) r i ≠ 0)
    (hij : position (endWord a w) r i = position (endWord a w) r j) :
    ∀ n, position (endWord (b n) (v n)) r i = position (endWord (b n) (v n)) r j := by
  have _ := hd
  have hlt : ∀ m, position (endWord a w) r m ≠ 0 → m < (w.atSide r).length := fun m hm => by
    by_contra h
    exact hm (position_of_le (by rw [length_endWord]; exact not_lt.1 h))
  have hil := hlt i hi
  have hjl := hlt j (hij ▸ hi)
  have hXi := (EndCoordinates ha ht r).2 i hil
  have hXj := (EndCoordinates ha ht r).2 j hjl
  have hsg := sign_ne_zero' r
  have hg : gapAt a r (r.sign * position w r i) = gapAt a r (r.sign * position w r j) :=
    mul_left_cancel₀ hsg (by rw [← hXi, ← hXj]; exact hij)
  have hgi : gapAt a r (r.sign * position w r i) ≠ 0 := fun h => hi (by rw [hXi, h, mul_zero])
  have hxx : r.sign * position w r i = r.sign * position w r j := by
    rcases (sign_position_nonneg hw r i).eq_or_lt with hi0 | hipos
    · rcases (sign_position_nonneg hw r j).eq_or_lt with hj0 | hjpos
      · rw [← hi0, ← hj0]
      · have hal := GapAlive ha ht hw hk hp r hjpos (hg ▸ hgi)
        exact (AliveGapLimit ha.2.1 r hjpos hal).2 _ hg
    · have hal := GapAlive ha ht hw hk hp r hipos hgi
      exact ((AliveGapLimit ha.2.1 r hipos hal).2 _ hg.symm).symm
  have hww : position w r i = position w r j := mul_left_cancel₀ hsg hxx
  intro n
  have hvv : position (v n) r i = position (v n) r j := by
    by_cases h0 : position w r i = 0
    · exact (show position (v n) r i = 0 from (hv.2.1 n r i).1 h0).trans
        (show position (v n) r j = 0 from (hv.2.1 n r j).1 (show position w r j = 0 from hww.symm.trans h0)).symm
    · exact hv.2.2.2 r i j h0 hww n
  have hbt : (b n).life ≠ ⊤ := by
    rw [(hs n).life]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ht
  rw [(EndCoordinates (hb n) hbt r).2 i (by rw [passMoving_length hv]; exact hil),
    (EndCoordinates (hb n) hbt r).2 j (by rw [passMoving_length hv]; exact hjl), hvv]

end IGBlueprint.Lib.N8_1StageAlign
