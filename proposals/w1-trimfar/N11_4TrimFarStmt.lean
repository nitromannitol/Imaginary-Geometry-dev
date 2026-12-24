import IGBlueprint.Lib.N11_4TrimAltParts

/-! # Node 11.4: the far end of the alternative chord, the statement

`TrimAltFarStep` is the field `far₁` of `TrimRegionAt`, at every chord, under the premise `J₀.LabelRoom κ`. -/

set_option autoImplicit false
set_option linter.style.header false

noncomputable section

open MeasureTheory Set Filter Topology Complex Metric

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F

/-- **The far end.**  Near the pole the alternative chord is in the part of its region which the two gates leave joined to their base point. -/
def TrimAltFarStep (κ : Shape) : Prop := MidSetupAt κ fun J₀ J₁ r₀ r₁ ρ N₀ B₀ =>
  J₀.LabelRoom κ →
  ∀ (N : ℕ) phys W x₀ R Φ, TrimAltSetup J₀ J₁ κ r₀ r₁ ρ N₀ B₀ phys W x₀ R Φ →
    ∀ x : MidChord, x.OK J₀ J₁ κ r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
      ∀ᶠ w in 𝓝[half] pole, (farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)).f w ∈
        connectedComponentIn ((farAlt J₀ J₁ κ ρ r₀ r₁ N Φ (trim J₀ J₁ κ x)).region \
          ⋃ i, phys (x.key J₀ J₁ κ) i '' transverse) (basePt J₀ J₁ κ phys x)

end IGBlueprint.Lib.N11_4
