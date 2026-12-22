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
import IGBlueprint.Lib.N8_1_GapAlive
import IGBlueprint.Lib.N8_1_AliveGapLimit
import IGBlueprint.Lib.N8_1_GapDilation
import IGBlueprint.Lib.N8_1_GapZeroStable

/-! Card 48 of node 8.1: each end position converges and keeps its zero pattern. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
open InteractingSLE.MartChar.RealFlow

theorem passMoving_length {w : Word} {v : ℕ → Word} (hv : PassMoving w v) (n : ℕ) (r : Side) :
    ((v n).atSide r).length = (w.atSide r).length := by
  simpa using congrArg List.length (hv.1 n r)

theorem EndPointwise {k : ℝ} {s : Side} {w : Word} {v : ℕ → Word} {a : Stage} {b : ℕ → Stage}
    (hk : ordinary k) (hw : w.ordered) (hv : PassMoving w v)
    (ha : FireOK k s w a) (ht : a.life ≠ ⊤) (hp : 0 < a.life)
    (hb : ∀ n, FireOK k s (v n) (b n)) {d : ℕ → ℝ≥0}
    (hd : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 1))
    (hs : ∀ n, ScaledHit w (v n) a (b n) (d n)) (r : Side) (i : ℕ) :
    let X := position (endWord a w) r i
    let Y := fun n => position (endWord (b n) (v n)) r i
    Tendsto Y atTop (𝓝 X) ∧ ∀ᶠ n in atTop, X = 0 ↔ Y n = 0 := by
  intro X Y
  have hbt : ∀ n, (b n).life ≠ ⊤ := fun n => by
    rw [(hs n).life]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) ht
  rcases lt_or_ge i (w.atSide r).length with hi | hi
  swap
  · have hX : X = 0 := position_of_le (by rw [length_endWord]; exact hi)
    have hY : ∀ n, Y n = 0 := fun n =>
      position_of_le (by rw [length_endWord, passMoving_length hv]; exact hi)
    refine ⟨?_, Eventually.of_forall fun n => by simp [hX, hY n]⟩
    rw [hX, show Y = fun _ => (0 : ℝ) from funext hY]
    exact tendsto_const_nhds
  have hX : X = r.sign * gapAt a r (r.sign * position w r i) := (EndCoordinates ha ht r).2 i hi
  have hY : ∀ n, Y n = r.sign * ((d n : ℝ) *
      gapAt a r (r.sign * position (v n) r i / d n)) := fun n => by
    have h1 := (EndCoordinates (hb n) (hbt n) r).2 i (by rw [passMoving_length hv]; exact hi)
    rw [show Y n = position (endWord (b n) (v n)) r i from rfl, h1,
      GapDilation ha (hb n) (hs n)]
  have hlim : Tendsto (fun n => position (v n) r i) atTop (𝓝 (position w r i)) := hv.2.2.1 r i
  have hdne : ∀ n, (d n : ℝ) ≠ 0 := fun n => (NNReal.coe_pos.2 (hs n).pos).ne'
  have hsg := sign_ne_zero' r
  rcases (sign_position_nonneg hw r i).eq_or_lt with hx0 | hxpos
  · have h1 : position w r i = 0 := (mul_eq_zero.1 hx0.symm).resolve_left hsg
    have h2 : ∀ n, position (v n) r i = 0 := fun n => (hv.2.1 n r i).1 h1
    have hY' : ∀ n, Y n = (d n : ℝ) * X := fun n => by
      rw [hY n, hX, h1, h2 n, mul_zero, zero_div]; ring
    refine ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have h3 := hd.mul_const X
      rw [one_mul] at h3
      exact h3.congr fun n => (hY' n).symm
    · rw [hY' n, mul_eq_zero, or_iff_right (hdne n)]
  by_cases hz : gapAt a r (r.sign * position w r i) = 0
  · have hX0 : X = 0 := by rw [hX, hz, mul_zero]
    have hev : ∀ᶠ n in atTop, Y n = 0 := by
      filter_upwards [GapZeroStable hk hw hv ha ht hp hb hd hs r i hi hz] with n hn
      have h1 := (EndCoordinates (hb n) (hbt n) r).2 i (by rw [passMoving_length hv]; exact hi)
      rw [show Y n = position (endWord (b n) (v n)) r i from rfl, h1, hn, mul_zero]
    refine ⟨?_, ?_⟩
    · rw [hX0]
      exact tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
    · filter_upwards [hev] with n hn
      simp [hX0, hn]
  · have hal := GapAlive ha ht hw hk hp r hxpos hz
    have hc := (AliveGapLimit ha.2.1 r hxpos hal).1
    have h3 : Tendsto (fun n => r.sign * position (v n) r i / d n) atTop
        (𝓝 (r.sign * position w r i / 1)) := (hlim.const_mul _).div hd one_ne_zero
    rw [div_one] at h3
    have h4 := (hd.mul (hc.tendsto.comp h3)).const_mul r.sign
    rw [one_mul, ← hX] at h4
    have h5 : Tendsto Y atTop (𝓝 X) := h4.congr fun n => (hY n).symm
    have hX0 : X ≠ 0 := by rw [hX]; exact mul_ne_zero hsg hz
    refine ⟨h5, ?_⟩
    filter_upwards [h5.eventually_ne hX0] with n hn
    exact iff_of_false hX0 hn

end IGBlueprint.Lib.N8_1StageAlign
