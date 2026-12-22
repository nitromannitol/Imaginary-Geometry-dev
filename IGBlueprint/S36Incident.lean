import IGBlueprint.S36IncidentData
import IGBlueprint.Lib.N36_1Fin

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- 36.1. Apply also with V the open incident disk of 34.4.
Both given rays can be fresh representatives of other passages.
The test of the boundary graph may require any prescribed version. -/
theorem n36_1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ)
    (O : Window) (d c : Background) (p q : Seed) (l j : Sheet)
    (θ φ : ℝ) (h : Ω → Fld d.U) (g : Ω → Fld c.U) (γ δ : Ω → Ray)
    (hk : flowing k) (hp : IsProbabilityMeasure P)
    (ha : OnSheet P k d p θ h γ O l) (hb : OnSheet P k c q φ g δ O j)
    (T : GraphTest) (ht : usualGraph k T) :
    ∀ᵐ x ∂P, l.field O p (h x) = j.field O q (g x) →
      ∀ (m n : ℤ) (s t : ℝ) (e : Side),
        let A := Passage.fromRay d.U l.z (γ x) p θ m
        let B := Passage.fromRay c.U j.z (δ x) q φ n
        A.freshAt B s t → A.pos s ∈ points O →
        l.marked d.U (γ x) s m → j.marked c.U (δ x) t n →
        A.onSide B s t e → atOpenBank k T (l.field O p (h x)) A B s t e := by
  exact Lib.N36_1Fin.n36_1 P k O d c p q l j θ φ h g γ δ hk hp ha hb T ht

end IGBlueprint
