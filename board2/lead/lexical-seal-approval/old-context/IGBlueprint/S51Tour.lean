import IGBlueprint.BoundaryTour

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 51.2. A common prefix is compared as a directed curve.
The two limits are simultaneous over the whole remaining list. -/
theorem n51_2 (K : ℝ) (w : Word) (e : BoundaryList) (U : Window) (a b : Sph)
    (f : SphereMap) (hK : narrow K) (hw : w.twoEnded K) (he : e.good)
    (hb : Bornology.IsBounded (points U)) (hf : StripChart f (onSphere U) a b) :
    ∀ᵐ g ∂w.field K, (boundaryTree K w e g).smallSuffixes (onSphere U) f := by
  sorry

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

/-- 51.3. Use one common area curve for every prescribed list.
At this point the definition imposes no comparison with a
two-color stopped order. -/
theorem n51_3 (K : ℝ) (w : Word) (hK : narrow K) (hw : w.twoEnded K) :
    toursBoundary K w (treeFill K w) ∧
    (∀ G, toursBoundary K w G → G =ᵐ[w.field K] treeFill K w) ∧
    (w.filling K → treeFill K w =ᵐ[w.field K] insertedFill K w) := by
  sorry

end IGBlueprint
