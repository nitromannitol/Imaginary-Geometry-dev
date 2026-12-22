import IGBlueprint.Arrivals

/-! 27.3/24: an almost sure property of the conditional law of a coordinate holds at the
coordinate. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_3

theorem full_section {Ω X Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Z] [StandardBorelSpace Z] [Nonempty Z]
    {P : Measure Ω} [IsProbabilityMeasure P] {R : Ω → X} {D : Ω → Z}
    (hR : AEMeasurable R P) (hD : AEMeasurable D P)
    {A : Set (X × Z)} (ha : MeasurableSet A) :
    ∀ᵐ ω ∂P, (∀ᵐ d ∂condDistrib D R P (R ω), (R ω,d) ∈ A) →
      (R ω,D ω) ∈ A := by
  set K := condDistrib D R P with hK
  set m : X → ℝ≥0∞ := fun x => K x (Prod.mk x ⁻¹' Aᶜ) with hm
  have hmm : Measurable m := Kernel.measurable_kernel_prodMk_left ha.compl
  set B : Set (X × Z) := Aᶜ ∩ Prod.fst ⁻¹' (m ⁻¹' {0}) with hB
  have hBm : MeasurableSet B :=
    ha.compl.inter (measurable_fst (hmm (measurableSet_singleton 0)))
  have h0 : (P.map R ⊗ₘ K) B = 0 := by
    rw [Measure.compProd_apply hBm]
    have h1 : ∀ x, K x (Prod.mk x ⁻¹' B) = 0 := by
      intro x
      by_cases hx : m x = 0
      · exact measure_mono_null (fun d hd => hd.1) hx
      · have : Prod.mk x ⁻¹' B = ∅ := by
          ext d
          exact ⟨fun hd => absurd hd.2 hx, fun hd => hd.elim⟩
        rw [this, measure_empty]
    simp [h1]
  rw [hK, compProd_map_condDistrib hR hD,
    Measure.map_apply_of_aemeasurable (hR.prodMk hD) hBm] at h0
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω hpre
  by_contra h
  exact hω ⟨h, ae_iff.1 hpre⟩

end IGBlueprint.Lib.N27_3
