import IGBlueprint.Lib.N27_4_JointData
import IGBlueprint.Lib.N27_4_WindowTip

/-! Joint views of equal charts agree (Node 27.4, card 199). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem joint_congr {a b A B : Stage} (ha : InnerStage a) (hb : InnerStage b)
    (hA : InnerStage A) (hB : InnerStage B) {u v : ℚ}
    (hu : 0 < (u : ℝ)) (hv : 0 < (v : ℝ)) (x y : ℝ) :
    let s := (u : ℝ).toNNReal
    let t := (v : ℝ).toNNReal
    a.track s = A.track s → b.track t = B.track t →
    (ActiveCapSep a b u v ↔ ActiveCapSep A B u v) ∧
    jointLo a b s t = jointLo A B s t ∧ jointHi a b s t = jointHi A B s t ∧
    jointF x y a b s t = jointF x y A B s t ∧
    jointAngle x y a b s t = jointAngle x y A B s t := by
  intro s t h1 h2
  have hs : 0 < (u : ℝ).toNNReal := Real.toNNReal_pos.2 hu
  have ht : 0 < (v : ℝ).toNNReal := Real.toNNReal_pos.2 hv
  have i1 : a.η '' Icc 0 (u : ℝ).toNNReal = A.η '' Icc 0 (u : ℝ).toNNReal := h1
  have i2 : b.η '' Icc 0 (v : ℝ).toNNReal = B.η '' Icc 0 (v : ℝ).toNNReal := h2
  have e1 : a.η (u : ℝ).toNNReal = A.η (u : ℝ).toNNReal :=
    (window_tip ha hA hs (congrArg (fun S => H \ S) h1)).2.1
  have e2 : b.η (v : ℝ).toNNReal = B.η (v : ℝ).toNNReal :=
    (window_tip hb hB ht (congrArg (fun S => H \ S) h2)).2.1
  have hJ : jointSet a b (u : ℝ).toNNReal (v : ℝ).toNNReal =
      jointSet A B (u : ℝ).toNNReal (v : ℝ).toNNReal := congrArg₂ Set.union i1 i2
  have hlo : jointLo a b (u : ℝ).toNNReal (v : ℝ).toNNReal =
      jointLo A B (u : ℝ).toNNReal (v : ℝ).toNNReal := by
    unfold jointLo
    rw [hJ, e1]
  have hhi : jointHi a b (u : ℝ).toNNReal (v : ℝ).toNNReal =
      jointHi A B (u : ℝ).toNNReal (v : ℝ).toNNReal := by
    unfold jointHi
    rw [hJ, e2]
  have hsc : jointScale x y a b (u : ℝ).toNNReal (v : ℝ).toNNReal =
      jointScale x y A B (u : ℝ).toNNReal (v : ℝ).toNNReal := by
    unfold jointScale
    rw [hlo, hhi]
  have hF : jointF x y a b (u : ℝ).toNNReal (v : ℝ).toNNReal =
      jointF x y A B (u : ℝ).toNNReal (v : ℝ).toNNReal := by
    simp only [jointF, hsc, hJ, hlo]
  have hG : jointAngle x y a b (u : ℝ).toNNReal (v : ℝ).toNNReal =
      jointAngle x y A B (u : ℝ).toNNReal (v : ℝ).toNNReal := by
    simp only [jointAngle, hsc, hJ, hlo]
  refine ⟨?_, hlo, hhi, hF, hG⟩
  unfold ActiveCapSep InteractingSLE.activeDomain
  rw [i1, i2, e1, e2]

end IGBlueprint.Lib.N27_4
