import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N8_2From73
import IGBlueprint.Lib.N8_1_RemMoving
import IGBlueprint.Lib.N8_1_FlipMoving
import IGBlueprint.Lib.N8_1_PassWallMoving
import IGBlueprint.Lib.N8_1_WallCoords
import IGBlueprint.Lib.N8_1_DownCodesLimit
import IGBlueprint.Lib.N8_1_DownMeas
import IGBlueprint.Lib.N8_1_DownMeanValue
import IGBlueprint.Lib.N8_1_MovingTest
import IGBlueprint.Lib.N8_1_PassValueMeas
import IGBlueprint.Lib.N8_1_StartTravel

/-! 8.1/115: the test after the pass is continuous along finished cursors. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

theorem TerminalTest {k : ℝ} (hk : ordinary k) {s : Side} {u : Wall} {v : ℕ → Wall}
    {p : CodedCursor} {q : ℕ → CodedCursor}
    (hp : ArcGood8 s u p.2.2.2) (hq : ∀ n, ArcGood8 s (v n) (q n).2.2.2)
    (hs : Sync8 s u v p.2.2.2 (fun n => (q n).2.2.2))
    (hu : Uniform8 (inc8 s p.2.2.2) (fun n => inc8 s (q n).2.2.2))
    (hd : p.2.2.1 = true) (he : ∀ n, (q n).2.2.1 = true) (N : ℕ)
    {φ : Curve → ℝ} (hc : Continuous φ) {M : ℝ} (hm : 0 ≤ M) (hb : ∀ C, |φ C| ≤ M) :
    Tendsto (fun n => passValue k s N (downTest8 k s (v n) φ) (q n)) atTop
      (𝓝 (passValue k s N (downTest8 k s u φ) p)) := by
  have hdone : ∀ (w : Wall) (r : CodedCursor), r.2.2.1 = true →
      passValue k s N (downTest8 k s w φ) r = downTest8 k s w φ r := fun w r hr =>
    (PassValueMeas hk s N (DownMeas hk s w hc hm hb).2.2.1 hm
      (DownMeas hk s w hc hm hb).2.2.2).2.2.2.1 r hr
  rw [hdone u p hd]
  have e : (fun n => passValue k s N (downTest8 k s (v n) φ) (q n))
      = fun n => downTest8 k s (v n) φ (q n) := funext fun n => hdone _ _ (he n)
  rw [e]
  have free : ∀ (w : Wall) (C : Curve), ArcGood8 s w C → Free8 s C := by
    rintro w C ⟨P, rfl, -, hP, rfl⟩
    exact ⟨hP.2.2.1, hP.2.1, hP.2.2.2.1⟩
  have hw := RemMoving hp hq hs hu
  have hf := FlipMoving hw
  have hG := DownCodesLimit (free _ _ hp) (fun n => free _ _ (hq n)) hu
  have hlen := (WallCoords hf).1
  have hT := StartTravel (passWord_ok hk s.opp hf.1)
    (fun n => passWord_ok hk s.opp (hf.2.1 n).1) (PassWallMoving k s.opp hf)
  have hlim := MovingTest hk hT ((rem8 s u p.2.2.2).flip.steps.length + 1) hG hc hm hb
  have h0 : downTest8 k s u φ p = passValue k s.opp ((rem8 s u p.2.2.2).flip.steps.length + 1)
      (mapped8 φ (downCode8 s p.2.2.2)) (start8 (passWord k s.opp (rem8 s u p.2.2.2).flip)) :=
    DownMeanValue hk s p.2.2.2 hw.1 hc
  have h1 : ∀ n, downTest8 k s (v n) φ (q n) =
      passValue k s.opp ((rem8 s u p.2.2.2).flip.steps.length + 1)
        (mapped8 φ (downCode8 s (q n).2.2.2))
        (start8 (passWord k s.opp (rem8 s (v n) (q n).2.2.2).flip)) := fun n => by
    rw [← (hlen n).1]
    exact DownMeanValue hk s (q n).2.2.2 (hw.2.1 n).1 hc
  rw [h0, funext h1]
  exact hlim

end IGBlueprint.Lib.N8_1StageAlign
