import IGBlueprint.Lib.N28_2CouplingAC
import IGBlueprint.Lib.N28_2SamplePullback

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The fresh-contact theorem 27.5 applies to the coupled localized
helper laws after any absolutely continuous changes in their two
marginal experiments. Equality of the actual sheet fields is still
required at the sampled point. -/
theorem contact_rule_of_ac_samples {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (P : Measure (X × Y)) [IsFiniteMeasure P]
    (hμ : P.map Prod.fst ≪ μ) (hν : P.map Prod.snd ≪ ν)
    (k : ℝ) (O : Window) (b c : Background) (p q : Seed) (l j : Sheet)
    (θ φ : ℝ) (h : X → Fld b.U) (g : Y → Fld c.U) (γ : X → Ray) (δ : Y → Ray)
    (hk : flowing k) (ha : OnSheet μ k b p θ h γ O l)
    (hb : OnSheet ν k c q φ g δ O j)
    (T : GatePair → Set HField) (ht : Typical k T) :
    ∀ᵐ x ∂P, l.field O p (h x.1) = j.field O q (g x.2) →
      ∀ (m n : ℤ) (s t : ℝ),
        let A := Passage.fromRay b.U l.z (γ x.1) p θ m
        let B := Passage.fromRay c.U j.z (δ x.2) q φ n
        A.freshAt B s t → A.pos s ∈ points O →
        l.marked b.U (γ x.1) s m → j.marked c.U (δ x.2) t n →
          LocalRule k T (l.field O p (h x.1)) A B s t := by
  apply ae_of_all_couplings hμ hν
  intro Q hQ hQμ hQν
  have hf : HasLawOn Q Prod.fst μ := ⟨measurable_fst.aemeasurable,hQμ⟩
  have hg : HasLawOn Q Prod.snd ν := ⟨measurable_snd.aemeasurable,hQν⟩
  exact n27_5 Q k O b c p q l j θ φ (h ∘ Prod.fst) (g ∘ Prod.snd)
    (γ ∘ Prod.fst) (δ ∘ Prod.snd) hk hQ (onSheet_pullback hf ha) (onSheet_pullback hg hb) T ht

end IGBlueprint.Lib.N28_2
