import IGBlueprint.S24Order

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N29_1
open IGBlueprint

/-- The actual dyadic dilation of the regular representative, before removal
of the integer height offset. -/
def scaledRepresentative (p : Seed) (y : WPField p.r) : PlaneField :=
  pullAdd ⊤ (fun z : ℂ => 2*z) (fun _ => -p.b*Real.log 2) y.rep

def scaledOffset (p : Seed) (y : WPField p.r) : ℤ := ⌊scaledRepresentative p y (unitTest ⊤)/p.r⌋


end IGBlueprint.Lib.N29_1
