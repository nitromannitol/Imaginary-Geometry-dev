import IGBlueprint.Lib.N11_4TrimGeomParts
import IGBlueprint.Lib.N11_4TrimChoiceConn

/-! # Node 11.4: the region of the trimmed record and the other end

`OffOther` is the statement which is missing at the second end: some point of the crossed box of the chord is
joined, off the flank sets of the trimmed record, to points arbitrarily close to the end point of that end. -/

set_option autoImplicit false

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real unitInterval

noncomputable section

namespace IGBlueprint.Lib.N11_4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg IGBlueprint.Lib.N11_4F
open IGBlueprint.Lib.N11_4BorelChart

namespace Choice

/-- From the crossed box to the second end, off the flank sets of the trimmed record. -/
def OffOther : Prop := Every .redraw fun J₀ J₁ r₀ r₁ ρ N₀ B₀ _ _ _ x₀ =>
  ∀ x : MidChord, x.OK J₀ J₁ .redraw r₀ r₁ ρ N₀ B₀ → HalfFlanks x →
    ∃ p ∈ up J₀ .redraw x '' (J₀.box .redraw).F.box.area, ∃ θ : ℝ,
      ∀ᶠ r : ℝ in 𝓝[>] 0,
        J₁.e.turn (pt ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) ∈
          connectedComponentIn
            (halfᶜ ∪ ⋃ t, flankSet J₀ J₁ .redraw x₀ (trim J₀ J₁ .redraw x) t)ᶜ p

end Choice

end IGBlueprint.Lib.N11_4
