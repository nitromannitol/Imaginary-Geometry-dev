import IGBlueprint.Lib.ExtMillerWuHits

/-!
# Miller–Wu, intersection dimension: random parameters independent of the path
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

variable {Ω X Θ : Type*} {mT : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] [Countable Θ]
  [MeasurableSpace Θ] [MeasurableSingletonClass Θ] {Q : Measure Ω} {β : Ω → X}
  {code : Ω → Θ} {A₁ : Set Ω}

/-- **An event with parameter read in the past has probability bounded below.** -/
theorem indep_lower (hmT : mT ≤ mΩ) (hβ : Measurable β)
    (hind : ∀ (E : Set Ω) (D : Set X), MeasurableSet[mT] E → MeasurableSet D →
      Q (E ∩ β ⁻¹' D) = Q E * Q (β ⁻¹' D))
    (hcode : Measurable[mT] code) (hA : MeasurableSet[mT] A₁) {F : Θ → Set X}
    (hF : ∀ θ, NullMeasurableSet (F θ) (Q.map β) ∨ Q (A₁ ∩ code ⁻¹' {θ}) = 0) {p : ℝ≥0∞}
    (hp : ∀ᵐ ω ∂Q, ω ∈ A₁ → p ≤ Q.map β (F (code ω))) :
    ∃ G : Set Ω, MeasurableSet G ∧ G ⊆ A₁ ∩ {ω | β ω ∈ F (code ω)} ∧ p * Q A₁ ≤ Q G := by
  classical
  have hEm : ∀ θ, MeasurableSet[mT] (A₁ ∩ code ⁻¹' {θ}) := fun θ =>
    hA.inter (hcode (measurableSet_singleton θ))
  have key : ∀ θ, ∃ D : Set X, MeasurableSet D ∧ D ⊆ F θ ∧
      p * Q (A₁ ∩ code ⁻¹' {θ}) ≤ Q ((A₁ ∩ code ⁻¹' {θ}) ∩ β ⁻¹' D) := by
    intro θ
    by_cases h0 : Q (A₁ ∩ code ⁻¹' {θ}) = 0
    · exact ⟨∅, MeasurableSet.empty, empty_subset _, by rw [h0, mul_zero]; exact zero_le⟩
    · obtain ⟨D, hDF, hD, hDe⟩ := ((hF θ).resolve_right h0).exists_measurable_subset_ae_eq
      refine ⟨D, hD, hDF, ?_⟩
      obtain ⟨ω, hω, hωp⟩ : ∃ ω ∈ A₁ ∩ code ⁻¹' {θ}, ω ∈ A₁ → p ≤ Q.map β (F (code ω)) := by
        by_contra hcon
        push Not at hcon
        refine h0 (measure_mono_null (fun ω hω => ?_) (ae_iff.1 hp))
        have := hcon ω hω
        exact fun h => absurd (h this.1) (not_le.2 this.2)
      have h1 := hωp hω.1
      have h2 : code ω = θ := hω.2
      rw [h2, ← measure_congr hDe, Measure.map_apply hβ hD] at h1
      rw [hind _ _ (hEm θ) hD, mul_comm]
      gcongr
  choose D hD hDF hDp using key
  refine ⟨⋃ θ, (A₁ ∩ code ⁻¹' {θ}) ∩ β ⁻¹' D θ, MeasurableSet.iUnion fun θ =>
    (hmT _ (hEm θ)).inter (hβ (hD θ)), ?_, ?_⟩
  · refine iUnion_subset fun θ => ?_
    rintro ω ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_⟩
    have h4 : code ω = θ := h2
    show β ω ∈ F (code ω)
    rw [h4]; exact hDF θ h3
  · have hU : A₁ = ⋃ θ, A₁ ∩ code ⁻¹' {θ} := by
      ext ω; simp
    have hdis : Pairwise (Function.onFun Disjoint fun θ => A₁ ∩ code ⁻¹' {θ}) := fun θ θ' h =>
      Set.disjoint_left.2 fun ω h1 h2 => h ((show code ω = θ from h1.2).symm.trans h2.2)
    rw [measure_iUnion (fun θ θ' h => (hdis h).mono inter_subset_left inter_subset_left)
      (fun θ => (hmT _ (hEm θ)).inter (hβ (hD θ)))]
    conv_lhs => rw [hU, measure_iUnion hdis (fun θ => hmT _ (hEm θ)), ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum hDp

/-- **An event with parameter read in the past has probability bounded above.** -/
theorem indep_upper (hmT : mT ≤ mΩ) (hβ : Measurable β)
    (hind : ∀ (E : Set Ω) (D : Set X), MeasurableSet[mT] E → MeasurableSet D →
      Q (E ∩ β ⁻¹' D) = Q E * Q (β ⁻¹' D))
    (hcode : Measurable[mT] code) (hA : MeasurableSet[mT] A₁) {F : Θ → Set X} {p : ℝ≥0∞}
    (hp : ∀ᵐ ω ∂Q, ω ∈ A₁ → Q.map β (F (code ω)) ≤ p) :
    Q (A₁ ∩ {ω | β ω ∈ F (code ω)}) ≤ p * Q A₁ := by
  classical
  have hEm : ∀ θ, MeasurableSet[mT] (A₁ ∩ code ⁻¹' {θ}) := fun θ =>
    hA.inter (hcode (measurableSet_singleton θ))
  have key : ∀ θ, Q ((A₁ ∩ code ⁻¹' {θ}) ∩ β ⁻¹' F θ) ≤ p * Q (A₁ ∩ code ⁻¹' {θ}) := by
    intro θ
    by_cases h0 : Q (A₁ ∩ code ⁻¹' {θ}) = 0
    · rw [measure_mono_null inter_subset_left h0]; exact zero_le
    obtain ⟨ω, hω, hωp⟩ : ∃ ω ∈ A₁ ∩ code ⁻¹' {θ}, ω ∈ A₁ → Q.map β (F (code ω)) ≤ p := by
      by_contra hcon
      push Not at hcon
      refine h0 (measure_mono_null (fun ω hω => ?_) (ae_iff.1 hp))
      have := hcon ω hω
      exact fun h => absurd (h this.1) (not_le.2 this.2)
    have h1 := hωp hω.1
    have h2 : code ω = θ := hω.2
    rw [h2] at h1
    set D := toMeasurable (Q.map β) (F θ)
    have hD : MeasurableSet D := measurableSet_toMeasurable _ _
    calc _ ≤ Q ((A₁ ∩ code ⁻¹' {θ}) ∩ β ⁻¹' D) :=
          measure_mono (inter_subset_inter_right _ (preimage_mono (subset_toMeasurable _ _)))
      _ = Q (A₁ ∩ code ⁻¹' {θ}) * Q (β ⁻¹' D) := hind _ _ (hEm θ) hD
      _ = Q (A₁ ∩ code ⁻¹' {θ}) * Q.map β (F θ) := by
          rw [← Measure.map_apply hβ hD, measure_toMeasurable]
      _ ≤ _ := by rw [mul_comm]; gcongr
  have hU : A₁ = ⋃ θ, A₁ ∩ code ⁻¹' {θ} := by
    ext ω; simp
  have hdis : Pairwise (Function.onFun Disjoint fun θ => A₁ ∩ code ⁻¹' {θ}) := fun θ θ' h =>
    Set.disjoint_left.2 fun ω h1 h2 => h ((show code ω = θ from h1.2).symm.trans h2.2)
  calc _ ≤ Q (⋃ θ, (A₁ ∩ code ⁻¹' {θ}) ∩ β ⁻¹' F θ) := measure_mono (by
        rintro ω ⟨h1, h2⟩
        exact mem_iUnion.2 ⟨code ω, ⟨h1, rfl⟩, h2⟩)
    _ ≤ ∑' θ, Q ((A₁ ∩ code ⁻¹' {θ}) ∩ β ⁻¹' F θ) := measure_iUnion_le _
    _ ≤ ∑' θ, p * Q (A₁ ∩ code ⁻¹' {θ}) := ENNReal.tsum_le_tsum key
    _ = _ := by
        rw [ENNReal.tsum_mul_left, ← measure_iUnion hdis (fun θ => hmT _ (hEm θ)), ← hU]

end IGBlueprint.Lib.ExtMillerWu
