import IGBlueprint.Lib.N30_2HistoryMean
import IGBlueprint.Lib.N30_2PairLaw
import IGBlueprint.Lib.N30_2ConditionalUniqueness
import InteractingSLE.WangWu.ReverseContactMartFilt2Markov

/-! The proper-domain marked-mean recovery argument on the actual
conditionally independent paired histories. All covariance,
conditional-expectation, and original-boundary estimates are applied
to that probability law. The remaining hypotheses explicitly concern
near-bank geometry and the labelled containment events. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
open IGBlueprint LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm QuantumZipper QuantumZipper.K3 InteractingSLE.Sobolev

namespace IGBlueprint.Lib.N30_2PairRecovery

open N30_2PairLaw N30_2HistoryMean N30_2CountableCutoffs N30_2ConditionalUniqueness

variable {Ω X : Type} {mΩ : MeasurableSpace Ω} [MeasurableSpace X]
  {P : Measure Ω} [IsProbabilityMeasure P] {U : Window}

/-- The paired history law is a probability measure for the original
measurable record of a probability space. -/
theorem pairedLaw_probability {R : Ω → X} {h M : Ω → Fld U} (hR : Measurable[mΩ] R) :
    IsProbabilityMeasure (pairedLaw P R (fun ω => (h ω,M ω))) := by
  letI := mΩ
  have her : IsProbabilityMeasure (P.map R) := inferInstance
  unfold pairedLaw
  infer_instance

/-- Recovery of the full proper centered harmonic mean from the
marked record, given the simultaneous near-bank and containment
inputs of the original argument. -/
theorem recovers_mean_of_component_pair_inputs (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U)
    {R : Ω → X} {h M : Ω → Fld U} (hh : IsZeroBoundaryGFF U h P)
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) (hR : Measurable[G] R) (hMm : Measurable[G] M)
    (hmean : ∀ φ : Test U, (fun ω => M ω φ) =ᵐ[P] condExp G P (fun ω => h ω φ))
    {K : X → Set ℂ} {q : X × ((Fld U × Fld U) × (Fld U × Fld U)) → ℂ → ℝ}
    (hK : letI := mΩ; ∀ᵐ p ∂pairedLaw P R (fun ω => (h ω,M ω)), IsCompact (K p.1))
    (hrep : letI := mΩ; ∀ᵐ p ∂pairedLaw P R (fun ω => (h ω,M ω)),
        Harmonic ((U : Set ℂ) \ K p.1) (q p) ∧ Represents (p.2.1.2-p.2.2.2) ((U : Set ℂ) \ K p.1) (q p))
    (hnear : letI := mΩ; ∀ᵐ p ∂pairedLaw P R (fun ω => (h ω,M ω)), ∀ x ∈ (U : Set ℂ) \ K p.1, ∀ a > 0,
        ∃ O : Set ℂ, IsOpen O ∧ K p.1 ⊆ O ∧ O ⊆ U ∧ ∀ z ∈ connectedComponentIn ((U : Set ℂ) \ K p.1) x ∩ O, |q p z| ≤ a)
    (hdim : letI := mΩ; ∀ᵐ p ∂pairedLaw P R (fun ω => (h ω,M ω)), ∀ C, IsCompact C → C ⊆ U →
        dimH (K p.1 ∩ C) < ENNReal.ofReal (7/4 : ℝ))
    (hE : ∀ i : CutoffIdx, MeasurableSet {r : X | K r ⊆ interior (fixedCutoff i).F})
    (hz : ∀ (i : CutoffIdx) (f : zsSub U), (ratUnion i.1.2 : Set ℂ) ⊆ U → tsupport f.1 ⊆ (fixedCutoff i).Fᶜ →
      condExp G P (fun ω => h ω (cmTestOn f)) =ᵐ[P.restrict {ω | K (R ω) ⊆ interior (fixedCutoff i).F}] 0) :
    letI := mΩ; Recovers P R M := by
  letI := mΩ
  let H (ω : Ω) := (h ω,M ω)
  let π := pairedLaw P R H
  let p₁ (p : X × ((Fld U × Fld U) × (Fld U × Fld U))) := (p.1,p.2.1)
  let p₂ (p : X × ((Fld U × Fld U) × (Fld U × Fld U))) := (p.1,p.2.2)
  have hRm : Measurable[mΩ] R := hR.mono hG le_rfl
  have hHm : Measurable[mΩ] H := hh.measurable.prodMk (hMm.mono hG le_rfl)
  letI : IsProbabilityMeasure π := pairedLaw_probability (P := P) (h := h) (M := M) hRm
  have hp₁ : Measurable p₁ := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hp₂ : Measurable p₂ := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hl₁ : π.map p₁ = P.map (fun ω => (R ω,H ω)) := pairedLaw_fst hRm.aemeasurable hHm.aemeasurable
  have hl₂ : π.map p₂ = P.map (fun ω => (R ω,H ω)) := pairedLaw_snd hRm.aemeasurable hHm.aemeasurable
  let readH (p : X × (Fld U × Fld U)) := p.2.1
  have hrH : Measurable readH := measurable_fst.comp measurable_snd
  have hmap₁ : π.map (readH ∘ p₁) = P.map h := by
    rw [← Measure.map_map hrH hp₁,hl₁,Measure.map_map hrH (hRm.prodMk hHm)]
    rfl
  have hmap₂ : π.map (readH ∘ p₂) = P.map h := by
    rw [← Measure.map_map hrH hp₂,hl₂,Measure.map_map hrH (hRm.prodMk hHm)]
    rfl
  have hh₁ := InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq hh (hrH.comp hp₁) hmap₁
  have hh₂ := InteractingSLE.WangWu.isZeroBoundaryGFF_of_map_eq hh (hrH.comp hp₂) hmap₂
  have hi (φ : Test U) := (N30_2ZeroBoundaryIso.memLp_eval hh φ).integrable one_le_two
  have hM₁ (φ : Test U) := history_condExp hG hR hh.measurable hMm hp₁ hl₁ φ (hi φ) (hmean φ)
  have hM₂ (φ : Test U) := history_condExp hG hR hh.measurable hMm hp₂ hl₂ φ (hi φ) (hmean φ)
  have hE' (i : CutoffIdx) : MeasurableSet {p : X × ((Fld U × Fld U) × (Fld U × Fld U)) |
      K p.1 ⊆ interior (fixedCutoff i).F} := measurable_fst (hE i)
  have hnoise (p' : X × ((Fld U × Fld U) × (Fld U × Fld U)) → X × (Fld U × Fld U))
      (hp' : Measurable p') (hl' : π.map p' = P.map (fun ω => (R ω,H ω)))
      (hfp : ∀ p, (p' p).1 = p.1) (i : CutoffIdx) (f : zsSub U) (hiU : (ratUnion i.1.2 : Set ℂ) ⊆ U)
      (hf : tsupport f.1 ⊆ (fixedCutoff i).Fᶜ) :
      condExp ((historySigma X U).comap p') π (fun p => (p' p).2.1 (cmTestOn f)) =ᵐ[π.restrict {p | K p.1 ⊆ interior (fixedCutoff i).F}] 0 := by
    have hn := history_condExp_zero_on hG hR hh.measurable hMm hp' hl' (cmTestOn f) (hi _) (hE i) (hz i f hiU hf)
    change _ =ᵐ[π.restrict {p | K (p' p).1 ⊆ interior (fixedCutoff i).F}] _ at hn
    simpa only [hfp] using hn
  have he := ae_eq_of_component_germ_inputs hUne hU hh₁ hh₂
    ((MeasurableSpace.comap_mono (historySigma_le X U)).trans hp₁.comap_le)
    ((MeasurableSpace.comap_mono (historySigma_le X U)).trans hp₂.comap_le)
    hM₁ hM₂ hK hrep hnear hdim hE'
    (hnoise p₁ hp₁ hl₁ (fun _ => rfl)) (hnoise p₂ hp₂ hl₂ (fun _ => rfl))
  exact recovers_field_of_pairedLaw_eq hRm.aemeasurable hHm.aemeasurable measurable_snd he

/-- The original global-neighborhood form is retained as a special
case of the component-wise read-off theorem. -/
theorem recovers_mean_of_pair_inputs (hUne : (U : Set ℂ).Nonempty) (hU : ZBAdmissible U)
    {R : Ω → X} {h M : Ω → Fld U} (hh : IsZeroBoundaryGFF U h P)
    {G : MeasurableSpace Ω} (hG : G ≤ mΩ) (hR : Measurable[G] R) (hMm : Measurable[G] M)
    (hmean : ∀ φ : Test U, (fun ω => M ω φ) =ᵐ[P] condExp G P (fun ω => h ω φ))
    {K : X → Set ℂ} {q : X × ((Fld U × Fld U) × (Fld U × Fld U)) → ℂ → ℝ}
    (hK : letI := mΩ; ∀ᵐ p ∂pairedLaw P R (fun ω => (h ω,M ω)), IsCompact (K p.1))
    (hrep : letI := mΩ; ∀ᵐ p ∂pairedLaw P R (fun ω => (h ω,M ω)),
        Harmonic ((U : Set ℂ) \ K p.1) (q p) ∧ Represents (p.2.1.2-p.2.2.2) ((U : Set ℂ) \ K p.1) (q p))
    (hnear : letI := mΩ; ∀ᵐ p ∂pairedLaw P R (fun ω => (h ω,M ω)), ∀ a > 0, ∃ O : Set ℂ, IsOpen O ∧ K p.1 ⊆ O ∧
        O ⊆ U ∧ ∀ z ∈ ((U : Set ℂ) \ K p.1) ∩ O, |q p z| ≤ a)
    (hdim : letI := mΩ; ∀ᵐ p ∂pairedLaw P R (fun ω => (h ω,M ω)), ∀ C, IsCompact C → C ⊆ U →
        dimH (K p.1 ∩ C) < ENNReal.ofReal (7/4 : ℝ))
    (hE : ∀ i : CutoffIdx, MeasurableSet {r : X | K r ⊆ interior (fixedCutoff i).F})
    (hz : ∀ (i : CutoffIdx) (f : zsSub U), (ratUnion i.1.2 : Set ℂ) ⊆ U → tsupport f.1 ⊆ (fixedCutoff i).Fᶜ →
      condExp G P (fun ω => h ω (cmTestOn f)) =ᵐ[P.restrict {ω | K (R ω) ⊆ interior (fixedCutoff i).F}] 0) :
    letI := mΩ; Recovers P R M := by
  letI := mΩ
  have hn : ∀ᵐ p ∂pairedLaw P R (fun ω => (h ω,M ω)), ∀ x ∈ (U : Set ℂ) \ K p.1, ∀ a > 0,
        ∃ O : Set ℂ, IsOpen O ∧ K p.1 ⊆ O ∧ O ⊆ U ∧ ∀ z ∈ connectedComponentIn ((U : Set ℂ) \ K p.1) x ∩ O, |q p z| ≤ a := hnear.mono fun p hw x _ a ha => by
    obtain ⟨O,hO,hKO,hOU,hb⟩ := hw a ha
    exact ⟨O,hO,hKO,hOU,fun z hz => hb z ⟨connectedComponentIn_subset _ _ hz.1,hz.2⟩⟩
  exact recovers_mean_of_component_pair_inputs hUne hU hh hG hR hMm hmean hK hrep hn hdim hE hz

end IGBlueprint.Lib.N30_2PairRecovery
