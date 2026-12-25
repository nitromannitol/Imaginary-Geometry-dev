import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.BoundaryTour

/-! Copies from `IGBlueprint/S51TourData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def tourInsertions (K : ℝ) (w : Word) (g : HField) (e : BoundaryList) (z : SeedList)
    (X : Curve) :=
  let B := boundaryTree K w e g
  let D := fusedAt K w g ∘ z
  ∃ (Z : Curve) (v : Curve → ℝ) (T : ℝ → ℝ),
    let t := B.position v ∘ D
    B.tours e Z v ∧ erasureClock T ∧ closure (range t) = unitInterval ∧
    (∀ i j, t i = t j ↔ (D i).cell = (D j).cell) ∧
    (∀ i, let d := D i
          B.decodes d ∧ d.inserted X ∧ Z.run (t i) = d.past.finish ∧
            ∀ s ∈ unitInterval, T s = t i ↔
              s ∈ Icc (X.firstIn d.cell) (X.lastIn d.cell)) ∧
    (∀ s ∈ unitInterval, ¬flatInterior T s → X.run s = Z.run (T s)) ∧
    ∀ s ∈ unitInterval, ∀ r ∈ unitInterval, s < r → T s = T r → T s ∈ range t

def toursBoundary (K : ℝ) (w : Word) (G : HGraph) :=
  jordanFilling K w G ∧
  ∀ e : BoundaryList, e.good → ∀ z, inHalf z →
    ∀ᵐ g ∂w.field K, tourInsertions K w g e z (G g)

def treeFill (K : ℝ) (w : Word) := Classical.epsilon (toursBoundary K w)

end IGBlueprint

end

end
