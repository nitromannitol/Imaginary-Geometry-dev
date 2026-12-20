import IGBlueprint.Lib.N21_3Chart
import IGBlueprint.Lib.N21_3Stop

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
namespace IGBlueprint.Lib.N21_2
open IGBlueprint
variable {Ω : Type} {m n : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P Q : Measure Ω} {T S : Ω → Ω}

/-- Record transport along a measure-preserving map when the image
record is a measurable function of the original record. -/
theorem readSigma_transport {H K : Type} [MeasurableSpace H] [MeasurableSpace K]
    (hT : MeasurePreserving T P Q) (F : Ω→H) (G : Ω→K) (c : H→K)
    (hc : Measurable c) (he : ∀ᵐ x∂P,G (T x)=c (F x)) :
    Measurable[readSigma P F,readSigma Q G] T := by
  refine @measurable_generateFrom _ _ (readSigma P F) _ _ fun A hA=>MeasurableSpace.measurableSet_generateFrom ⟨hT.measurable hA.1,?_⟩
  obtain ⟨B,⟨D,hD,rfl⟩,hB⟩ := hA.2
  rw [← hT.map_eq] at hB
  refine ⟨F ⁻¹' (c ⁻¹' D),⟨_,hc hD,rfl⟩,?_⟩
  filter_upwards [he,ae_of_ae_map hT.measurable.aemeasurable hB] with x hx ha
  change T x∈A↔c (F x)∈D
  rw [← hx]
  exact ha

theorem known_transport (hT : MeasurePreserving T P Q)
    (hm : Measurable[m,n] T) {A : Set Ω} (hA : Known Q n A) :
    Known P m (T ⁻¹' A) := by
  obtain ⟨B,hB,hAB⟩ := hA
  rw [← hT.map_eq] at hAB
  exact ⟨T ⁻¹' B,hm hB,ae_of_ae_map hT.measurable.aemeasurable hAB⟩

/-- Inverse measure-preserving maps transport conditional expectation
when both directions preserve the completed record sigma fields. -/
theorem condExp_transport [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hm : m ≤ mΩ) (hn : n ≤ mΩ)
    (hT : MeasurePreserving T P Q) (hS : MeasurePreserving S Q P)
    (hTm : Measurable[m,n] T) (hSn : Measurable[n,m] S) (he : ∀ᵐ x∂P,S (T x)=x)
    {f : Ω→ℂ} (hf : Integrable f P) :
    condExp n Q (f ∘ S)=ᵐ[Q](condExp m P f) ∘ S := by
  have hg : Integrable (condExp m P f) P := integrable_condExp
  have hg' := hS.integrable_comp_of_integrable hg
  have hf' := hS.integrable_comp_of_integrable hf
  have hInt {g : Ω→ℂ} (hg : Integrable g Q) {A : Set Ω} (hA : MeasurableSet A) :
      ∫ y in A,g y ∂Q=∫ x in T ⁻¹' A,g (T x) ∂P := by
    rw [← hT.map_eq] at hg ⊢
    exact setIntegral_map hA hg.aestronglyMeasurable hT.measurable.aemeasurable
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hn hf'
    (fun _ _ _=>hg'.integrableOn) (fun A hA _=>?_)
    (stronglyMeasurable_condExp.comp_measurable hSn).aestronglyMeasurable
  rw [hInt hg' (hn _ hA),hInt hf' (hn _ hA)]
  refine Eq.trans ?_ ((setIntegral_condExp hm hf (hTm hA)).trans ?_)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with x hx
    simp only [Function.comp_apply,hx]
  · apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with x hx
    simp only [Function.comp_apply,hx]

end IGBlueprint.Lib.N21_2
