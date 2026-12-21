import IGBlueprint.Lib.N28_2ContactAC

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A pair of reference experiments recruited on a larger space
can use the fresh-contact theorem on that very space. The joint
law can depend on all of the original observations. -/
theorem ae_contact_of_ac_observations {Ω X Y : Type*}
    [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    (P : Measure Ω) [IsFiniteMeasure P]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {F : Ω → X} {G : Ω → Y} (hF : Measurable F) (hG : Measurable G)
    (hμ : P.map F ≪ μ) (hν : P.map G ≪ ν)
    (k : ℝ) (O : Window) (b c : Background) (p q : Seed) (l j : Sheet)
    (θ φ : ℝ) (h : X → Fld b.U) (g : Y → Fld c.U) (γ : X → Ray) (δ : Y → Ray)
    (hk : flowing k) (ha : OnSheet μ k b p θ h γ O l)
    (hb : OnSheet ν k c q φ g δ O j)
    (T : GatePair → Set HField) (ht : Typical k T) :
    ∀ᵐ x ∂P, l.field O p (h (F x)) = j.field O q (g (G x)) →
      ∀ (m n : ℤ) (s t : ℝ),
        let A := Passage.fromRay b.U l.z (γ (F x)) p θ m
        let B := Passage.fromRay c.U j.z (δ (G x)) q φ n
        A.freshAt B s t → A.pos s ∈ points O →
        l.marked b.U (γ (F x)) s m → j.marked c.U (δ (G x)) t n →
          LocalRule k T (l.field O p (h (F x))) A B s t := by
  let J := fun x => (F x,G x)
  have hJ : Measurable J := hF.prodMk hG
  let Q := P.map J
  have hQμ : Q.map Prod.fst ≪ μ := by
    rw [show Q = P.map J from rfl,Measure.map_map measurable_fst hJ]
    exact hμ
  have hQν : Q.map Prod.snd ≪ ν := by
    rw [show Q = P.map J from rfl,Measure.map_map measurable_snd hJ]
    exact hν
  exact ae_of_ae_map hJ.aemeasurable
    (contact_rule_of_ac_samples μ ν Q hQμ hQν k O b c p q l j θ φ h g γ δ hk ha hb T ht)

end IGBlueprint.Lib.N28_2
