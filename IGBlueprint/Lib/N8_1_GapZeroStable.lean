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
import IGBlueprint.Lib.N8_1_ZCodeTip
import IGBlueprint.Lib.N8_1_HitInterval
import IGBlueprint.Lib.N8_1_OppositeAlive
import IGBlueprint.Lib.N8_1_GapDilation

/-! Card 47 of node 8.1: a vanishing gap stays vanishing along the sequence. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont
open InteractingSLE.MartChar.RealFlow

theorem GapZeroStable {k : ℝ} {s : Side} {w : Word} {v : ℕ → Word} {a : Stage} {b : ℕ → Stage}
    (hk : ordinary k) (hw : w.ordered) (hv : PassMoving w v)
    (ha : FireOK k s w a) (ht : a.life ≠ ⊤) (hp : 0 < a.life)
    (hb : ∀ n, FireOK k s (v n) (b n)) {d : ℕ → ℝ≥0}
    (hd : Tendsto (fun n => (d n : ℝ)) atTop (𝓝 1))
    (hs : ∀ n, ScaledHit w (v n) a (b n) (d n)) (r : Side) (i : ℕ) (hi : i < (w.atSide r).length)
    (hz : gapAt a r (r.sign * position w r i) = 0) :
    ∀ᶠ n in atTop, gapAt (b n) r (r.sign * position (v n) r i) = 0 := by
  have _ := hi
  have hdil : ∀ n, gapAt a r (r.sign * position (v n) r i / d n) = 0 →
      gapAt (b n) r (r.sign * position (v n) r i) = 0 := fun n h => by
    rw [GapDilation ha (hb n) (hs n), h, mul_zero]
  have hpos : ∀ n, position w r i = 0 ↔ position (v n) r i = 0 := fun n => hv.2.1 n r i
  have hlim : Tendsto (fun n => position (v n) r i) atTop (𝓝 (position w r i)) := hv.2.2.1 r i
  have hx := sign_position_nonneg hw r i
  rcases hx.eq_or_lt with hx0 | hxpos
  · have h1 : position w r i = 0 := (mul_eq_zero.1 hx0.symm).resolve_left (sign_ne_zero' r)
    refine Eventually.of_forall fun n => hdil n ?_
    rw [(hpos n).1 h1, mul_zero, zero_div]
    rw [h1, mul_zero] at hz
    exact hz
  have h2 : r = s ∨ r = s.opp := by cases s <;> cases r <;> simp [Side.opp]
  rcases h2 with rfl | rfl
  swap
  · exfalso
    have hD := sideW_continuous ha.2.1 s.opp
    have hT : (0 : ℝ) ≤ a.life.toNNReal := a.life.toNNReal.coe_nonneg
    have hal := OppositeAlive ha ht hp hxpos
    have h3 := hal.lt_gImg hD (s := (a.life.toNNReal : ℝ)) ⟨hT, le_rfl⟩
    unfold gapAt at hz
    rw [rightImg_eq_gImg hD hT hal] at hz
    linarith
  obtain ⟨him, hiff⟩ := HitInterval ha ht hw hk hp
  have hXle := (hiff _).1 hz
  rcases hXle.lt_or_eq with hlt | heq
  · have h3 : Tendsto (fun n => r.sign * position (v n) r i / d n) atTop
        (𝓝 (r.sign * position w r i / 1)) := (hlim.const_mul _).div hd one_ne_zero
    rw [div_one] at h3
    filter_upwards [h3.eventually_lt_const hlt] with n hn
    exact hdil n ((hiff _).2 hn.le)
  · refine Eventually.of_forall fun n => hdil n ((hiff _).2 ?_)
    have hre : (a.η a.life.toNNReal).re = position w r i := by
      have h3 := congrArg (fun t => r.sign * t) heq
      have hss : r.sign * r.sign = 1 := by cases r <;> norm_num [Side.sign]
      simp only [← mul_assoc, hss, one_mul] at h3
      exact h3.symm
    have hfin : a.path.finish = realPt (position w r i) := by
      rw [(ZCodeTip ha ht).2.2.2]
      exact congrArg pt (Complex.ext (by simpa using hre) (by simpa using him))
    have hne : position w r i ≠ 0 := fun h => by rw [h, mul_zero] at hxpos; exact lt_irrefl _ hxpos
    have hlab := (hs n).label r i hne hfin
    have hdn : (0 : ℝ) < d n := NNReal.coe_pos.2 (hs n).pos
    have h4 : r.sign * position (v n) r i / d n = r.sign * position w r i := by
      rw [hlab]; field_simp
    rw [h4]
    exact heq.le

end IGBlueprint.Lib.N8_1StageAlign
