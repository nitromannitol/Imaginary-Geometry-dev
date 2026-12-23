import IGBlueprint.Lib.N77_2FinScl
import IGBlueprint.Lib.N77_2FinUnq
import IGBlueprint.Lib.N77_2FinMea

/-!
# Node 77.2: the second clause for the pair itself

`given_restrict`: a disintegration stays one after restriction to a null-measurable event of the observation.
`second`: the second clause of the statement for a law with the resampling property.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Real NNReal ENNReal

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib

/-- Restriction of a disintegration to an event of the observation. -/
theorem given_restrict {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω} {F : Ω → X}
    {G : Ω → Y} {K : X → Measure Y} (hF : Measurable F) (h : Given P F G K) {S : Set X} (hS : NullMeasurableSet S (P.map F)) :
    Given (P.restrict (F ⁻¹' S)) F G K ∧ ∀ᵐ x ∂(P.restrict (F ⁻¹' S)).map F, x ∈ S := by
  obtain ⟨T,hTS,hT,hTe⟩ := hS.exists_measurable_subset_ae_eq
  have hTe' : (F ⁻¹' T : Set Ω) =ᵐ[P] F ⁻¹' S := by
    have := ae_of_ae_map hF.aemeasurable (hTe : ∀ᵐ x ∂P.map F, T x = S x)
    exact this
  rw [←Measure.restrict_congr_set hTe']
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  have hle : (P.restrict (F ⁻¹' T)).map F ≤ P.map F := Measure.map_mono Measure.restrict_le_self hF
  refine ⟨⟨h1.mono_measure Measure.restrict_le_self,h2.mono_measure Measure.restrict_le_self,h3.mono_measure hle,
    ae_mono hle h4,fun A B hA hB => ?_⟩,?_⟩
  · have hT' := hF hT
    have e : {ω | F ω ∈ A ∧ G ω ∈ B} ∩ F ⁻¹' T = {ω | F ω ∈ A ∩ T ∧ G ω ∈ B} := by
      ext ω; constructor
      · rintro ⟨⟨a,b⟩,c⟩; exact ⟨⟨a,c⟩,b⟩
      · rintro ⟨⟨a,c⟩,b⟩; exact ⟨⟨a,b⟩,c⟩
    rw [Measure.restrict_apply' hT',e,h5 (A ∩ T) B (hA.inter hT) hB,Measure.restrict_restrict (hF hA)]
    rfl
  · refine (ae_map_iff hF.aemeasurable (p := fun x => x ∈ T) hT).2 ?_ |>.mono fun x hx => hTS hx
    exact ae_restrict_mem (hF hT)

/-- **The second clause for the pair.** -/
theorem second {p : PairParameters} {P : Measure DirectedPair} (hp : p.good) (h : OrderedResampling' p P) {τ : Curve → ℝ}
    (hτ : Measurable τ) :
    Conditional (P.restrict {x | singleTip' x.1 (τ x.1)}) Prod.fst Prod.snd (fun A M => prefixProduct' p A (τ A) M) := by
  have := h.1
  obtain ⟨K,hK,hR⟩ := h.2.2.1
  have hL : ∀ᵐ A ∂P.map Prod.fst, Lined A := by
    filter_upwards [hR,hK.2.2.2.1] with A hA hM
    obtain ⟨B,hB⟩ := partner hA
    exact ⟨_,(cuts_of_ordered hB).1,hB.1⟩
  have : IsFiniteMeasure (P.map Prod.fst) := inferInstance
  obtain ⟨h1,h2⟩ := given_restrict measurable_fst hK (null_single hL hτ)
  have hle : (P.restrict (Prod.fst ⁻¹' {A | singleTip' A (τ A)})).map Prod.fst ≤ P.map Prod.fst :=
    Measure.map_mono Measure.restrict_le_self measurable_fst
  refine ⟨K,h1,?_⟩
  filter_upwards [h2,h1.2.2.2.1,ae_mono hle hR] with A hA hM hC
  obtain ⟨h3,h4⟩ := laws_all hp.1.1 hC
  refine ⟨fun l hl => h3 l hl.1,fun n l hl hi => h4 n l (fun i => (hl i).1) hi,?_⟩
  filter_upwards [hC.2.2.2] with B hB
  exact third hB.1 hA

end IGBlueprint.Lib.N77_2Fin
