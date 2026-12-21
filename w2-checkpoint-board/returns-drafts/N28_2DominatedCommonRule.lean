import IGBlueprint.Lib.N28_2DominatedPairCompletion
import IGBlueprint.S27Common

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Exact conic or ordinary observations retain their full frozen
OnSheet statement under pullback by an observation with the
reference law, including the whole-plane absolute lift clause. -/
theorem onSheet_of_map {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {μ : Measure X} {g : Ω→X} (hg : Measurable g) (hLaw : P.map g=μ)
    {k : ℝ} {b : Background} {p : Seed} {θ : ℝ} {h : X→Fld b.U} {γ : X→Ray}
    {O : Window} {l : Sheet} (hS : OnSheet μ k b p θ h γ O l) :
    OnSheet P k b p θ (h∘g) (γ∘g) O l := by
  have hPull {Y : Type*} [MeasurableSpace Y] {f : X→Y} {ν : Measure Y} (hf : HasLawOn μ f ν) :
      HasLawOn P (f∘g) ν := by
    have hfm : AEMeasurable f (P.map g) := hLaw.symm ▸ hf.1
    exact ⟨hfm.comp_measurable hg,by rw [←hfm.map_map_of_aemeasurable hg.aemeasurable,hLaw,hf.2]⟩
  obtain ⟨hp,hk,hFit,hH,hRay,hO,hl⟩ := hS
  refine ⟨hp,hk,hFit,hPull hH,?_,hO,hl⟩
  obtain ⟨hz,hγ,hR⟩ := hRay
  refine ⟨hz,(show AEMeasurable γ (P.map g) from hLaw.symm ▸ hγ).comp_measurable hg,?_⟩
  by_cases htop : b.U=⊤
  · simp only [htop,if_pos rfl] at hR ⊢
    obtain ⟨e,hE,hAlign⟩ := hR
    refine ⟨e∘g,hPull hE,?_⟩
    exact ae_of_ae_map hg.aemeasurable (hLaw.symm ▸ hAlign)
  · simp only [if_neg htop] at hR ⊢
    exact hPull hR

/-- LocalRule holds for a joint experiment of actual conic or
ordinary samples whose individual laws are dominated by their
original exact reference experiments. This directly uses n27_5
after completing the pair's marginals, and descends the resulting
full real mark assertion by absolute continuity. -/
theorem ae_dominated_common_rule {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {P : Measure (X×Y)} [IsProbabilityMeasure P]
    (hμ : P.map Prod.fst≪μ) (hν : P.map Prod.snd≪ν)
    {k : ℝ} {O : Window} {b c : Background} {p q : Seed} {l j : Sheet}
    {θ φ : ℝ} {h : X→Fld b.U} {g : Y→Fld c.U} {γ : X→Ray} {δ : Y→Ray}
    (hk : flowing k) (ha : OnSheet μ k b p θ h γ O l) (hb : OnSheet ν k c q φ g δ O j)
    (T : GatePair→Set HField) (ht : Typical k T) :
    ∀ᵐ x∂P,l.field O p (h x.1)=j.field O q (g x.2)→
      ∀ (m n : ℤ) (s t : ℝ),let A := Passage.fromRay b.U l.z (γ x.1) p θ m
        let B := Passage.fromRay c.U j.z (δ x.2) q φ n
        A.freshAt B s t→A.pos s∈points O→l.marked b.U (γ x.1) s m→j.marked c.U (δ x.2) t n→
          LocalRule k T (l.field O p (h x.1)) A B s t := by
  obtain ⟨Q,hQ,hQ₁,hQ₂,hPQ⟩ := dominated_pair_completion hμ hν
  have hA := onSheet_of_map measurable_fst hQ₁ ha
  have hB := onSheet_of_map measurable_snd hQ₂ hb
  exact hPQ.ae_le (n27_5 Q k O b c p q l j θ φ (h∘Prod.fst) (g∘Prod.snd)
    (γ∘Prod.fst) (δ∘Prod.snd) hk hQ hA hB T ht)

end IGBlueprint.Lib.N28_2
