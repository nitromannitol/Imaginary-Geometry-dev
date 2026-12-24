import IGBlueprint.Lib.N11_4TgpNod
import IGBlueprint.Lib.N12_2Fin
import IGBlueprint.Lib.N13_5Fin

/-! # Nodes 12.2 and 13.5 from the three open parts of node 11.4 -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter

namespace IGBlueprint.Lib.N11_4Tgp
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4

/-- **Node 12.2 from the three open parts of 11.4.** -/
theorem n12_2_ofThree (hC : TrimAltChoiceStep .redraw) (hU : TrimAltRegionStep .redraw) (hW : TrimAltWordStep .redraw)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none)
    (ν : Measure Curve) (A : Measure Update) (hA : p.stepLaw k ν A) (hs : A.map Update.new = ν) :
    A.map Update.swap = A ∧ Given A Update.draws Update.old (p.redraw k ∘ shields) :=
  N12_2Fin.n12_2_of (n11_4_ofThree hC hU hW) k hk p hp hw ν A hA hs

/-- **Node 13.5 from the three open parts of 11.4.** -/
theorem n13_5_ofThree (hC : TrimAltChoiceStep .redraw) (hU : TrimAltRegionStep .redraw) (hW : TrimAltWordStep .redraw)
    (k : ℝ) (hk : ordinary k) (p : Profile) (hp : p.valid) (hw : p.one = none) :
    ∀ μ, p.stationary k μ ↔ μ = p.Q k :=
  N13_5Fin.n13_5_of (n12_2_ofThree hC hU hW) k hk p hp hw

end IGBlueprint.Lib.N11_4Tgp
