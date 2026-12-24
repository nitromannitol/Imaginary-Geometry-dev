import IGBlueprint.Lib.N11_4SrgRoot
import IGBlueprint.Lib.N11_4SqgARoot
import IGBlueprint.Lib.N11_4SraTop
import IGBlueprint.Lib.N11_4SrdTop
import IGBlueprint.Lib.N11_4SrbRoot

/-! # Node 11.4, the middle of a walk: `SetStepA` with the parts A1, A2, A4 and A7 put in; A3, A5, A6 remain -/

set_option autoImplicit false

noncomputable section

namespace IGBlueprint.Lib.N11_4Srg
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4Sqg

/-- **A1 in the words of `N11_4SqgA`**, from the earlier ones proof. -/
theorem hullStepA : HullStepA := fun J i s h1 h2 h3 h4 => by
  obtain ⟨N, C, h, k⟩ := N11_4Sra.hullStepB J i s h1 h2 h3 h4
  exact ⟨N, C, ⟨h.pair, h.deep, h.far, h.mid, h.front, h.box, h.cen, h.twin, h.flat⟩, k⟩

/-- **`SetStepA`** from the three parts which are still open. -/
theorem setStepA_rest {Adm : Profile → ℝ → Scheme → Prop} {i : Bool} {k : ℝ} {p : Profile}
    (h3 : SiteStepA) (h5 : OrderStep₀) (h6 : OrderStepBox) : SetStepA Adm i k p :=
  setStepA_of hullStepA N11_4Srb.keyStepA h3 N11_4Srd.heldStepA h5 h6 orderStepFree

end IGBlueprint.Lib.N11_4Srg
