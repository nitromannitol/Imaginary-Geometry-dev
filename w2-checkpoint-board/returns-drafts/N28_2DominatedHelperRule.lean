import IGBlueprint.Lib.N28_2DominatedPairCompletion
import IGBlueprint.Lib.N28_2HelperSample
import IGBlueprint.S27Common

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Transport an exact proper RaySample through an observation
having its reference law. No independent coin assumption is
needed for a pair of sampled ordinary helper rays. -/
theorem proper_onSheet_of_sample_read {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {μ : Measure X} {g : Ω→X} (hg : Measurable g) (hLaw : P.map g=μ)
    {V O : Window} (hV : V≠⊤) {p : Seed} {k θ : ℝ} {l : Sheet}
    (hp : p.good) (hk : p.q=k) (hFit : (Background.proper V (fun _=>0)).fits p)
    {H : X→Fld V} {γ : X→Ray}
    (hH : HasLawOn μ H (Background.proper V (fun _=>0)).law)
    (hRay : RaySample (Background.proper V (fun _=>0)) p μ l.z θ H γ)
    (hO : O≤V) (hl : l.«over» O) :
    OnSheet P k (.proper V (fun _=>0)) p θ (H∘g) (γ∘g) O l := by
  have hPull {Y : Type*} [MeasurableSpace Y] {f : X→Y} {ν : Measure Y} (hf : HasLawOn μ f ν) :
      HasLawOn P (f∘g) ν := by
    have hfm : AEMeasurable f (P.map g) := hLaw.symm ▸ hf.1
    exact ⟨hfm.comp_measurable hg,by rw [←hfm.map_map_of_aemeasurable hg.aemeasurable,hLaw,hf.2]⟩
  refine ⟨hp,hk,hFit,hPull hH,?_,hO,hl⟩
  obtain ⟨hz,hγ,hS⟩ := hRay
  refine ⟨hz,(show AEMeasurable γ (P.map g) from hLaw.symm ▸ hγ).comp_measurable hg,?_⟩
  simp only [Background.proper,if_neg hV] at hS ⊢
  exact hPull hS

/-- The original common-field rule applies to two actual ordinary
helper samples with individually dominated reference laws. An
exact coupling of their full reference laws dominates their
joint law, allowing the unchanged n27_5 to be used directly. -/
theorem ae_dominated_helper_pair_rule {V₁ V₂ O : Window}
    (hV₁ : Greenian V₁) (hV₂ : Greenian V₂) (hTop₁ : V₁≠⊤) (hTop₂ : V₂≠⊤)
    (hConn₁ : IsConnected (points V₁)) (hConn₂ : IsConnected (points V₂))
    {z₁ z₂ : ℂ} (hz₁ : z₁∈points V₁) (hz₂ : z₂∈points V₂)
    (hW₁ : Greenian (around V₁ z₁)) (hW₂ : Greenian (around V₂ z₂))
    (hWT₁ : around V₁ z₁≠⊤) (hWT₂ : around V₂ z₂≠⊤)
    (hWC₁ : IsConnected (points (around V₁ z₁))) (hWC₂ : IsConnected (points (around V₂ z₂)))
    {k θ₁ θ₂ : ℝ} (hk : flowing k)
    {l₁ l₂ : Sheet} (hlz₁ : l₁.z=z₁) (hlz₂ : l₂.z=z₂)
    (hO₁ : O≤V₁) (hO₂ : O≤V₂) (hl₁ : l₁.«over» O) (hl₂ : l₂.«over» O)
    {P : Measure (MaxPair (around V₁ z₁)×MaxPair (around V₂ z₂))} [IsProbabilityMeasure P]
    (hAC₁ : P.map Prod.fst≪maximal (.flow k 0 0) (around V₁ z₁) (fun _=>θ₁*chi k))
    (hAC₂ : P.map Prod.snd≪maximal (.flow k 0 0) (around V₂ z₂) (fun _=>θ₂*chi k))
    (T : GatePair→Set HField) (ht : Typical k T) :
    ∀ᵐ q∂P,
      let h₁ := moveField V₁ (-z₁) (-θ₁*chi k) q.1.2
      let h₂ := moveField V₂ (-z₂) (-θ₂*chi k) q.2.2
      l₁.field O (.flow k 0 0) h₁=l₂.field O (.flow k 0 0) h₂ →
      ∀ s t,let a := Passage.ray V₁ z₁ q.1.1 k θ₁
        let b := Passage.ray V₂ z₂ q.2.1 k θ₂
        a.freshAt b s t → a.pos s∈points O →
        l₁.marked V₁ q.1.1 s 0 → l₂.marked V₂ q.2.1 t 0 →
          LocalRule k T (l₁.field O (.flow k 0 0) h₁) a b s t := by
  let p := Seed.flow k 0 0
  obtain ⟨hμ₁,hFit₁,hH₁,hRay₁⟩ := reference_helper_sample hV₁ hTop₁ hConn₁ hz₁ hW₁ hWT₁ hWC₁ (β:=θ₁) hk
  obtain ⟨hμ₂,hFit₂,hH₂,hRay₂⟩ := reference_helper_sample hV₂ hTop₂ hConn₂ hz₂ hW₂ hWT₂ hWC₂ (β:=θ₂) hk
  letI := hμ₁
  letI := hμ₂
  obtain ⟨Q,hQ,hQ₁,hQ₂,hPQ⟩ := dominated_pair_completion hAC₁ hAC₂
  let H₁ := fun q : MaxPair (around V₁ z₁)=>moveField V₁ (-z₁) (-θ₁*chi k) q.2
  let H₂ := fun q : MaxPair (around V₂ z₂)=>moveField V₂ (-z₂) (-θ₂*chi k) q.2
  have hp := (ordinary_seed_calibration hk).1
  have hOn₁ := proper_onSheet_of_sample_read measurable_fst hQ₁ hTop₁ hp rfl hFit₁
    hH₁ (by simpa only [hlz₁] using hRay₁) hO₁ hl₁
  have hOn₂ := proper_onSheet_of_sample_read measurable_snd hQ₂ hTop₂ hp rfl hFit₂
    hH₂ (by simpa only [hlz₂] using hRay₂) hO₂ hl₂
  have hRule := n27_5 Q k O (.proper V₁ (fun _=>0)) (.proper V₂ (fun _=>0)) p p l₁ l₂ θ₁ θ₂
    (H₁∘Prod.fst) (H₂∘Prod.snd) (Prod.fst∘Prod.fst) (Prod.fst∘Prod.snd) hk hQ hOn₁ hOn₂ T ht
  filter_upwards [hPQ.ae_le hRule] with q hq hField s t hPair hPos hMark₁ hMark₂
  exact hq hField 0 0 s t (by simpa [Passage.ray,hlz₁,hlz₂] using hPair)
    (by simpa [Passage.ray,hlz₁] using hPos) hMark₁ hMark₂

end IGBlueprint.Lib.N28_2
