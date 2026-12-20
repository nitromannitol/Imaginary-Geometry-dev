import IGBlueprint.DiskMean
import Mathlib.Probability.ConditionalExpectation

/-! Completion of observation by `readSigma` preserves every event
modulo the original measure. Hence Gaussian independence from the
observed restricted field implies zero conditional noise given this
actual completed observation. -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open IGBlueprint

namespace IGBlueprint.Lib.N30_2ReadIndependence

variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {P : Measure Ω}

/-- The generated read sigma algebra lies inside the original sigma
algebra. -/
theorem readSigma_le_ambient (L : Ω → X) : readSigma P L ≤ mΩ :=
  MeasurableSpace.generateFrom_le fun _ h => h.1

/-- An observation that is measurable in the original sample space is
measurable in its completed read sigma algebra. -/
theorem measurable_readSigma {L : Ω → X} (hL : Measurable L) : Measurable[readSigma P L] L := by
  intro t ht
  apply MeasurableSpace.measurableSet_generateFrom
  exact ⟨hL ht,⟨L ⁻¹' t,⟨t,ht,rfl⟩,ae_of_all _ fun _ => Iff.rfl⟩⟩

/-- Every event in the read sigma algebra has a version in the raw
observation sigma algebra. -/
theorem known_of_readSigma (L : Ω → X) {s : Set Ω} (hs : MeasurableSet[readSigma P L] s) :
    Known P (observed L) s := by
  refine MeasurableSpace.generateFrom_induction {A | MeasurableSet A ∧ Known P (observed L) A}
    (fun t _ => Known P (observed L) t) (fun _ h _ => h.2) ?_ ?_ ?_ s hs
  · have hEmpty : MeasurableSet[observed L] (∅ : Set Ω) := @MeasurableSet.empty Ω (observed L)
    exact ⟨∅,hEmpty,ae_of_all _ fun _ => Iff.rfl⟩
  · intro t ht hk
    obtain ⟨u,hu,h⟩ := hk
    exact ⟨uᶜ,hu.compl,h.mono fun _ hh => not_congr hh⟩
  · intro t ht hk
    choose u hu h using hk
    have he : ∀ᵐ ω ∂P, ∀ n, ω ∈ t n ↔ ω ∈ u n := ae_all_iff.2 h
    refine ⟨⋃ n, u n,MeasurableSet.iUnion hu,he.mono fun ω hω => ?_⟩
    simp only [mem_iUnion,hω]

/-- Scalar noise independent of the observed field is still independent
of the completed read sigma algebra. -/
theorem indep_readSigma {Y : Ω → ℝ} {L : Ω → X} (hi : IndepFun Y L P) :
    Indep (observed Y) (readSigma P L) P := by
  rw [Indep_iff]
  intro s t hs ht
  obtain ⟨t',ht',he⟩ := known_of_readSigma L ht
  have heq : t =ᵐ[P] t' := he.mono fun _ h => propext h
  have hInt : s ∩ t =ᵐ[P] s ∩ t' := he.mono fun ω hw => propext (and_congr_right' hw)
  have hInd : Indep (observed Y) (observed L) P := hi
  have hj := (Indep_iff _ _ _).1 hInd s t' hs ht'
  rw [measure_congr hInt,measure_congr heq]
  exact hj

/-- The actual scalar conditional noise vanishes given the completed
localized field, when the original scalar is centered and independent. -/
theorem condExp_readSigma_zero [IsFiniteMeasure P] {Y : Ω → ℝ} {L : Ω → X}
    (hY : Measurable Y) (hc : ∫ ω, Y ω ∂P = 0) (hi : IndepFun Y L P) :
    condExp (readSigma P L) P Y =ᵐ[P] 0 := by
  have hYm : Measurable[observed Y] Y := Measurable.of_comap_le le_rfl
  have h := condExp_indep_eq hY.comap_le (readSigma_le_ambient L) hYm.stronglyMeasurable (indep_readSigma hi)
  rw [hc] at h
  exact h

end IGBlueprint.Lib.N30_2ReadIndependence
