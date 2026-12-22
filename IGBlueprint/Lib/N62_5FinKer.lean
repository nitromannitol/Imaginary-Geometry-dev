import IGBlueprint.Lib.N62_5FinTop
import IGBlueprint.Lib.N32_3FinBase

/-!
# Node 62.5: a kernel which is read from a record

`ker_meas`: if the measure `L (Y ω)` is almost surely a measurable function of `ω`, then `L` is measurable for the law of `Y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N62_5Fin

open IGBlueprint IGBlueprint.Lib

/-- **A kernel which is read from a record**: there is a measurable version, with probability measures as values. -/
theorem ker_meas {X : Type} [MeasurableSpace X] [StandardBorelSpace X] {P : Measure HField} [IsFiniteMeasure P] {Y : HField → X}
    (hY : AEMeasurable Y P) {L : X → Measure HField} {κ : HField → Measure HField} (hκ : Measurable κ)
    (h : ∀ᵐ ω ∂P, IsProbabilityMeasure (κ ω) ∧ κ ω = L (Y ω)) :
    ∃ L' : X → Measure HField, Measurable L' ∧ (∀ x, IsProbabilityMeasure (L' x)) ∧ ∀ᵐ x ∂P.map Y, L x = L' x := by
  classical
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨e, he⟩ := exists_measurableEmbedding_real HField
  let B : ℚ → Set HField := fun q => e ⁻¹' Iic (q : ℝ)
  have hB : ∀ q, MeasurableSet (B q) := fun q => he.measurable measurableSet_Iic
  -- the values on the countable family
  have h1 : ∀ q : ℚ, ∃ f : X → ℝ≥0∞, Measurable f ∧ ∀ᵐ ω ∂P, f (Y ω) = κ ω (B q) := fun q => by
    have h2 : AEMeasurable (fun ω => κ ω (B q)) P := (Measure.measurable_coe (hB q)).comp_aemeasurable hκ.aemeasurable
    obtain ⟨-, f, hf, h3⟩ := N32_3Fin.recovers_std (N26_1Fin.stdAe_std P) hY h2 h fun x hx y hy hxy => by
      show κ x (B q) = κ y (B q)
      rw [hx.2, hy.2, hxy]
    exact ⟨f, hf, h3⟩
  choose f hf hfe using h1
  have h2 : ∀ᵐ x ∂P.map Y, IsProbabilityMeasure (L x) ∧ ∀ q, f q x = L x (B q) := by
    refine pull_ae hY ?_
    filter_upwards [h, ae_all_iff.2 hfe] with ω h3 h4
    refine ⟨h3.2 ▸ h3.1, fun q => by rw [h4 q, h3.2]⟩
  obtain ⟨T, h3, h4, h5⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  have h6 : ∀ x ∈ Tᶜ, IsProbabilityMeasure (L x) ∧ ∀ q, f q x = L x (B q) := fun x hx => not_not.1 fun hn => hx (h3 hn)
  have hne : Nonempty HField := ⟨0⟩
  let L' : X → Measure HField := fun x => if x ∈ Tᶜ then L x else Measure.dirac 0
  have hp : ∀ x, IsProbabilityMeasure (L' x) := fun x => by
    by_cases hx : x ∈ Tᶜ
    · rw [show L' x = L x from ite_eq_left hx]; exact (h6 x hx).1
    · rw [show L' x = Measure.dirac 0 from ite_eq_right hx]; infer_instance
  refine ⟨L', ?_, hp, ?_⟩
  · refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure (S := range B) ?_ ?_ ?_
    · have h0 : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom (⋃ q : ℚ, {Iic (q : ℝ)}) :=
        (BorelSpace.measurable_eq (α := ℝ)).trans Real.borel_eq_generateFrom_Iic_rat
      rw [← he.comap_eq, show Real.measurableSpace = _ from h0, MeasurableSpace.comap_generateFrom]
      congr 1
      ext S
      simp only [mem_image, mem_iUnion, mem_singleton_iff, mem_range, B]
      constructor
      · rintro ⟨_, ⟨q, rfl⟩, rfl⟩; exact ⟨q, rfl⟩
      · rintro ⟨q, rfl⟩; exact ⟨_, ⟨q, rfl⟩, rfl⟩
    · rintro _ ⟨q, rfl⟩ _ ⟨q', rfl⟩ -
      refine ⟨min q q', ?_⟩
      show e ⁻¹' _ = e ⁻¹' _ ∩ e ⁻¹' _
      rw [← preimage_inter, Iic_inter_Iic, Rat.cast_min]
    · rintro _ ⟨q, rfl⟩
      have h7 : (fun x => L' x (B q)) = fun x => if x ∈ Tᶜ then f q x else (Measure.dirac (0 : HField)) (B q) := funext fun x => by
        by_cases hx : x ∈ Tᶜ
        · rw [show L' x = L x from ite_eq_left hx, ite_eq_left hx, (h6 x hx).2 q]
        · rw [show L' x = Measure.dirac 0 from ite_eq_right hx, ite_eq_right hx]
      rw [h7]
      exact Measurable.ite h4.compl (hf q) measurable_const
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 h5] with x hx
    exact (ite_eq_left (show x ∈ Tᶜ from hx)).symm

end IGBlueprint.Lib.N62_5Fin
