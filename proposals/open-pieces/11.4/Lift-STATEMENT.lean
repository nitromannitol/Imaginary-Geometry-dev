import IGBlueprint.Lib.N11_4ArrivalDesign
import IGBlueprint.Lib.N11_4DepartureDesign

/-!
# Node 11.4: shields — the fronts lie in the window, and are lifted from one chart to the other

`front_window`: the curves the shields are about stay below the level `4L`.
`lift_through_window`: two cuts which agree on an open set `W`; a curve which the first chart maps
into `W`, meeting the second region, is the image of a curve under the second chart, and the first
chart is injective along it.  `Lib/N11_4Access.preimage_unique` gives the points of the cuts.
-/

noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4F

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R

theorem front_window (J : Junction) (hJ : J.OK) (κ : Shape) (hκ : J.allows κ) (c : Curve)
    (hc : (J.box κ).F.front c ∨ (J.box κ).F.arrivalArc c) (hch : c.trace ⊆ closure half) :
    c.trace ⊆ J.e.near (-(4 * J.L)) := by
  sorry

theorem lift_through_window {C₁ C₂ U₁ U₂ W : Set Sph} (h1 : IsClosed C₁) (h2 : IsClosed C₂)
    (hh1 : halfᶜ ⊆ C₁) (hh2 : halfᶜ ⊆ C₂) (hU1 : IsComp C₁ᶜ U₁) (hU2 : IsComp C₂ᶜ U₂)
    (hW : IsOpen W) (hag : C₁ ∩ W = C₂ ∩ W)
    (hp1 : ∀ p ∈ C₁ ∩ W ∩ closure half, IsPreconnected (C₁ \ {p}))
    (hp2 : ∀ p ∈ C₂ ∩ W ∩ closure half, IsPreconnected (C₂ \ {p}))
    {f g : SphereMap} (hf : Extended f half U₁) (hg : Extended g half U₂)
    (h0 : g (pt 0) = f (pt 0)) {c : Curve} (hc : c.Simple) (hc0 : c.start = pt 0)
    (hch : c.trace ⊆ closure half) (hcW : f '' c.trace ⊆ W) (hmeet : ∃ u ∈ c.trace, f u ∈ U₂) :
    (∃ c' : Curve, c'.Simple ∧ c'.start = pt 0 ∧ c'.trace ⊆ closure half ∧ c'.map g = c.map f ∧
      f '' c.trace ⊆ g '' c'.trace) ∧
    ∀ u ∈ c.trace, ∀ v ∈ closure half, f v = f u → v = u := by
  sorry

end Lib.N11_4F
end IGBlueprint
