import IGBlueprint.S27CommonData
import IGBlueprint.CommonGate
import IGBlueprint.Lib.N27_5Final
import IGBlueprint.Lib.N27_3_SlitTransfer

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 27.5. The common field is tested after choosing actual argument
sheets. Positive parameters specify visits. The signed rule includes
one-sided limits with arbitrarily close earlier contacts. -/
theorem n27_5 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ)
    (O : Window) (b c : Background) (p q : Seed) (l j : Sheet)
    (θ φ : ℝ) (h : Ω → Fld b.U) (g : Ω → Fld c.U) (γ δ : Ω → Ray)
    (hk : flowing k) (hp : IsProbabilityMeasure P)
    (ha : OnSheet P k b p θ h γ O l) (hb : OnSheet P k c q φ g δ O j)
    (T : GatePair → Set HField) (ht : Typical k T) :
    ∀ᵐ x ∂P, l.field O p (h x) = j.field O q (g x) →
      ∀ (m n : ℤ) (s t : ℝ),
        let A := Passage.fromRay b.U l.z (γ x) p θ m
        let B := Passage.fromRay c.U j.z (δ x) q φ n
        A.freshAt B s t → A.pos s ∈ points O →
        l.marked b.U (γ x) s m → j.marked c.U (δ x) t n →
          LocalRule k T (l.field O p (h x)) A B s t := by
  exact Lib.N27_5.n27_5_of_transfer P k O b c p q l j θ φ h g γ δ hk hp ha hb T ht
    (Lib.N27_3.slitTransfer k hk)

end IGBlueprint
