import IGBlueprint.Lib.N11_4GateNear
import IGBlueprint.Lib.N11_4TrimAltParts

/-!
# Node 11.4: the completion is an arc up to the crossing
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4F IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- The completion at the chord `x` is simple, and it meets the segment from its finish to the start of the crossing only at its finish.  A
hypothesis beside `TrimCompleted`: without it a value on the line of the alternative chord may be taken infinitely often. -/
structure CompletionArc (J₀ J₁ : Junction) (κ : Shape) (R : MidRec → Curve) (x : MidChord) : Prop where
  simple : (R (trim J₀ J₁ κ x)).Simple
  joint : (R (trim J₀ J₁ κ x)).trace ∩ vSeg (J₀.box κ).F.box (vHeight (J₀.box κ).F.box (R (trim J₀ J₁ κ x)).finish)
    (vHeight (J₀.box κ).F.box (x.cross J₀ κ).start) ⊆ {(R (trim J₀ J₁ κ x)).finish}

end IGBlueprint.Lib.N11_4
