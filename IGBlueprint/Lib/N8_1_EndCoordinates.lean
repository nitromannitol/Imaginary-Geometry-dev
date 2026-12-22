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
import IGBlueprint.Lib.N8_1_FireLaw

/-! Card 40 of node 8.1: the word read at the firing time. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
open InteractingSLE.MartChar.RealFlow

def sideW (a : Stage) (r : Side) (u : ℝ) := r.sign * a.toDrive.realDriver u

def gapAt (a : Stage) (r : Side) (x : ℝ) : ℝ :=
  MartChar.RealFlow.rightImg (sideW a r) x a.life.toNNReal - sideW a r a.life.toNNReal

def endWord (a : Stage) (w : Word) := a.reword w a.life.toNNReal

theorem sideW_continuous {a : Stage} (ha : Continuous a.W) (r : Side) : Continuous (sideW a r) :=
  continuous_const.mul (ha.comp continuous_real_toNNReal)

theorem sideW_coe (a : Stage) (r : Side) (t : ℝ≥0) : sideW a r t = r.sign * a.W t := by
  simp [sideW, Drive.realDriver]

theorem sign_ne_zero' (r : Side) : r.sign ≠ 0 := by
  cases r <;> norm_num [Side.sign]

theorem position_of_le {w : Word} {r : Side} {i : ℕ} (h : (w.atSide r).length ≤ i) :
    position w r i = 0 := by
  unfold position
  rw [List.getD_eq_default _ _ h]

theorem sign_position_nonneg {w : Word} (hw : w.ordered) (r : Side) (i : ℕ) :
    0 ≤ r.sign * position w r i := by
  rcases lt_or_ge i (w.atSide r).length with hi | hi
  · unfold position
    rw [List.getD_eq_getElem _ _ hi]
    cases r with
    | left =>
      have h : (w.left[i]'hi).1 ≤ 0 := hw.2.1 ⟨i, hi⟩
      change 0 ≤ (-1 : ℝ) * (w.left[i]'hi).1
      linarith
    | right =>
      have h : 0 ≤ (w.right[i]'hi).1 := hw.2.2.2 ⟨i, hi⟩
      change 0 ≤ (1 : ℝ) * (w.right[i]'hi).1
      linarith
  · rw [position_of_le hi, mul_zero]

theorem EndCoordinates {k : ℝ} {s : Side} {w : Word} {a : Stage}
    (ha : FireOK k s w a) (ht : a.life ≠ ⊤) (r : Side) :
    ((endWord a w).atSide r).map Prod.snd = (w.atSide r).map Prod.snd ∧
    ∀ i : ℕ, i < (w.atSide r).length →
      position (endWord a w) r i = r.sign * gapAt a r (r.sign * position w r i) := by
  obtain ⟨_, _, _, hL, hR⟩ := ha.2.2.2.2.2.2.1 a.life.toNNReal (ENNReal.coe_toNNReal ht)
  cases r with
  | left =>
    change (List.ofFn fun i => (a.toDrive.left w i a.life.toNNReal - a.W a.life.toNNReal, w.ρL i)).map
        Prod.snd = w.left.map Prod.snd ∧ ∀ i : ℕ, i < w.left.length →
      ((List.ofFn fun i => (a.toDrive.left w i a.life.toNNReal - a.W a.life.toNNReal, w.ρL i)).getD i
        (0,0)).1 = (-1 : ℝ) * gapAt a .left ((-1 : ℝ) * (w.left.getD i (0,0)).1)
    refine ⟨List.ext_getElem (by simp) fun i h1 h2 => ?_, fun i hi => ?_⟩
    · simp [Word.ρL]
    · have hfun : sideW a .left = fun u => -a.toDrive.realDriver u := by
        funext u; simp [sideW, Side.sign]
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
        List.getElem_ofFn]
      change a.toDrive.left w ⟨i, hi⟩ a.life.toNNReal - a.W a.life.toNNReal = _
      rw [hL ⟨i, hi⟩]
      have hD : a.toDrive.realDriver (a.life.toNNReal : ℝ) = a.W a.life.toNNReal := by
        simp [Drive.realDriver]
      unfold gapAt
      rw [hfun]
      have hx : (-1 : ℝ) * (w.left[i]'hi).1 = -w.xL ⟨i, hi⟩ := by simp [Word.xL]
      rw [hx]
      simp only [hD]
      ring
  | right =>
    change (List.ofFn fun i => (a.toDrive.right w i a.life.toNNReal - a.W a.life.toNNReal, w.ρR i)).map
        Prod.snd = w.right.map Prod.snd ∧ ∀ i : ℕ, i < w.right.length →
      ((List.ofFn fun i => (a.toDrive.right w i a.life.toNNReal - a.W a.life.toNNReal, w.ρR i)).getD i
        (0,0)).1 = (1 : ℝ) * gapAt a .right ((1 : ℝ) * (w.right.getD i (0,0)).1)
    refine ⟨List.ext_getElem (by simp) fun i h1 h2 => ?_, fun i hi => ?_⟩
    · simp [Word.ρR]
    · have hfun : sideW a .right = a.toDrive.realDriver := by
        funext u; simp [sideW, Side.sign]
      rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getD_eq_getElem _ _ hi,
        List.getElem_ofFn]
      change a.toDrive.right w ⟨i, hi⟩ a.life.toNNReal - a.W a.life.toNNReal = _
      rw [hR ⟨i, hi⟩]
      have hD : a.toDrive.realDriver (a.life.toNNReal : ℝ) = a.W a.life.toNNReal := by
        simp [Drive.realDriver]
      unfold gapAt
      rw [hfun, one_mul, one_mul, hD]
      rfl

theorem length_endWord (a : Stage) (w : Word) (r : Side) :
    ((endWord a w).atSide r).length = (w.atSide r).length := by
  cases r
  · exact List.length_ofFn
  · exact List.length_ofFn

end IGBlueprint.Lib.N8_1StageAlign
