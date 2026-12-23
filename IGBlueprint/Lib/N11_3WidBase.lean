import IGBlueprint.BoxData
import IGBlueprint.Lib.N11_1WidBase

/-! # Node 11.3 for wider gates: the shield condition for comparisons with tall gates -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.Wid

open IGBlueprint

variable [Tall]

/-- `IGBlueprint.Comparison.shieldsAll` for comparisons with tall gates. -/
def Comparison.shieldsAll {n : ℕ} (A : Wid.Comparison n) (useArc : Curve → Prop) :=
  ∀ t, let p := A.A t
       ∀ c : Curve, c.Simple → c.start = pt 0 → c.trace ⊆ closure half →
        useArc (c.map p.d.f) → c.trace ⊆ closure p.common ∧ Disjoint c.trace p.excluded

end IGBlueprint.Lib.Wid
