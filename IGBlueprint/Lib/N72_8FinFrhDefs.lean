import IGBlueprint.Lib.N72_2FinDefs
import IGBlueprint.S62ReceiverData

/-!
# Node 72.8, part R0: 62.8 for the listed rays of a frame

* `FrameHold`: 62.8 for the listed rays of a good frame of 72.2; the stage is held under the law of the pair (path, field) of the cone.
* `FrameHoldOn`: the same on a space `Ω` over the cone, with a finite measure whose image is absolutely continuous. So a stage may be given on an event only, and it may use
  extra randomness. This is the form in which the stages of 72.4 and 72.7 come.
* **`FrameHoldAng`**: the same for a list `θ` of angles which is fixed before the sample. On the sheet `m` of the cone the banks are rays of the frame field with the angles
  `±π/2 + (m * p.r + n * period k) / chi k`, and not `±π/2`; so at a landing of a wall `FrameHold` is empty for a general weight, and this form is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_8Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N72_2Fin (markedLaw)

/-- **R0: 62.8 for the listed rays of a frame.** -/
def FrameHold : Prop := ∀ (p : ConeProfile) (d : N72_2Fin.Frame) (z : ℕ → ℂ), p.good → -2 < p.c → d.Good p → denseList hWin z →
  ∀ Y : DiskPair → HeldStage, heldLaw (dual p.K) (markedLaw p) Y → ∀ᵐ x ∂markedLaw p, let g := centeredOut (dual p.K) (d.field x.2)
    let ray := fun (s : Side) (i : ℕ) => Passage.ray hWin (z i) (halfRay (dual p.K) s.θ (d.word.outerSteps p.K) (z i) g) (dual p.K) s.θ
    ∀ (i j : ℕ) (s s' : Side) (R : Receiver) (q : ℝ), -2 < q → R.meets (ray s i) (Y x).w q → R.transports (dual p.K) s'.θ g (Y x) →
      ∀ t ∈ Ioo (0 : ℝ) 1, (Y x).X.path.run t ∈ realPt '' R.base → ∀ v ∈ (ray s' j).I, (ray s' j).localArc v →
        R.F ((Y x).X.path.run t) = pt ((ray s' j).pos v) → R.continues (Y x).X.path (ray s' j) t v

/-- `FrameHold` on a space over the cone: `φ` is the pair of the cone, `P` need not be a probability. -/
def FrameHoldOn : Prop := ∀ (p : ConeProfile) (d : N72_2Fin.Frame) (z : ℕ → ℂ), p.good → -2 < p.c → d.Good p → denseList hWin z →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (φ : Ω → DiskPair), AEMeasurable φ P → P.map φ ≪ markedLaw p →
  ∀ Y : Ω → HeldStage, heldLaw (dual p.K) P Y → ∀ᵐ x ∂P, let g := centeredOut (dual p.K) (d.field (φ x).2)
    let ray := fun (s : Side) (i : ℕ) => Passage.ray hWin (z i) (halfRay (dual p.K) s.θ (d.word.outerSteps p.K) (z i) g) (dual p.K) s.θ
    ∀ (i j : ℕ) (s s' : Side) (R : Receiver) (q : ℝ), -2 < q → R.meets (ray s i) (Y x).w q → R.transports (dual p.K) s'.θ g (Y x) →
      ∀ t ∈ Ioo (0 : ℝ) 1, (Y x).X.path.run t ∈ realPt '' R.base → ∀ v ∈ (ray s' j).I, (ray s' j).localArc v →
        R.F ((Y x).X.path.run t) = pt ((ray s' j).pos v) → R.continues (Y x).X.path (ray s' j) t v

/-- `FrameHoldOn` for the rays of any list of angles. -/
def FrameHoldAng : Prop := ∀ (p : ConeProfile) (d : N72_2Fin.Frame) (z : ℕ → ℂ) (θ : ℕ → ℝ), p.good → -2 < p.c → d.Good p → denseList hWin z →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (φ : Ω → DiskPair), AEMeasurable φ P → P.map φ ≪ markedLaw p →
  ∀ Y : Ω → HeldStage, heldLaw (dual p.K) P Y → ∀ᵐ x ∂P, let g := centeredOut (dual p.K) (d.field (φ x).2)
    let ray := fun (m i : ℕ) => Passage.ray hWin (z i) (halfRay (dual p.K) (θ m) (d.word.outerSteps p.K) (z i) g) (dual p.K) (θ m)
    ∀ (i j m n : ℕ) (R : Receiver) (q : ℝ), -2 < q → R.meets (ray m i) (Y x).w q → R.transports (dual p.K) (θ n) g (Y x) →
      ∀ t ∈ Ioo (0 : ℝ) 1, (Y x).X.path.run t ∈ realPt '' R.base → ∀ v ∈ (ray n j).I, (ray n j).localArc v →
        R.F ((Y x).X.path.run t) = pt ((ray n j).pos v) → R.continues (Y x).X.path (ray n j) t v

end IGBlueprint.Lib.N72_8Fin
