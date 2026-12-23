import IGBlueprint.Lib.N14_1PocketAssemble

/-!
# Node 14.1, existence at four: the fiber of a conditional law

Under the conditional law of a field given a line read from it, the field returns that line.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

/-- Under the conditional law of `G` given `F`, a measurable reading of `G` that returns `F`
returns the conditioning value. -/
theorem ae_kernel_fiber {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace.CountablySeparated X] {P : Measure Ω}
    {F : Ω → X} {G : Ω → Y} {K : X → Measure Y} (hK : Given P F G K) {U : Y → X}
    (hU : Measurable U) (hFG : ∀ᵐ ω ∂P, U (G ω) = F ω) :
    ∀ᵐ c ∂P.map F, ∀ᵐ y ∂K c, U y = c := by
  have h0 : ∀ A : Set X, MeasurableSet A → ∀ᵐ c ∂P.map F, c ∈ A → ∀ᵐ y ∂K c, U y ∈ A := by
    intro A hA
    have hB : MeasurableSet (U ⁻¹' Aᶜ) := hU hA.compl
    have he := hK.2.2.2.2 A (U ⁻¹' Aᶜ) hA hB
    have hz : P {ω | F ω ∈ A ∧ G ω ∈ U ⁻¹' Aᶜ} = 0 := by
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hFG)
      intro h
      exact hω.2 (h.symm ▸ hω.1)
    rw [hz] at he
    have hm : AEMeasurable (fun c => K c (U ⁻¹' Aᶜ)) (P.map F) :=
      (Measure.measurable_coe hB).comp_aemeasurable hK.2.2.1
    have hN : NullMeasurableSet (F ⁻¹' A) P := hK.1.nullMeasurableSet_preimage hA
    have hi : ∫⁻ c, A.indicator (fun c => K c (U ⁻¹' Aᶜ)) c ∂P.map F = 0 := by
      rw [lintegral_map' (hm.indicator hA) hK.1, he, ← lintegral_indicator₀ hN]
      exact lintegral_congr fun ω => rfl
    filter_upwards [(lintegral_eq_zero_iff' (hm.indicator hA)).1 hi] with c hc hcA
    rw [Pi.zero_apply, indicator_of_mem hcA] at hc
    rw [ae_iff]
    exact hc
  obtain ⟨A, hA, hsep⟩ := exists_seq_separating X MeasurableSet.empty (univ : Set X)
  have h1 : ∀ᵐ c ∂P.map F, ∀ n, (c ∈ A n → ∀ᵐ y ∂K c, U y ∈ A n) ∧
      (c ∈ (A n)ᶜ → ∀ᵐ y ∂K c, U y ∈ (A n)ᶜ) :=
    ae_all_iff.2 fun n => (h0 _ (hA n)).and (h0 _ (hA n).compl)
  filter_upwards [h1] with c hc
  have h2 : ∀ᵐ y ∂K c, ∀ n, (U y ∈ A n ↔ c ∈ A n) := by
    refine ae_all_iff.2 fun n => ?_
    by_cases h : c ∈ A n
    · filter_upwards [(hc n).1 h] with y hy
      exact iff_of_true hy h
    · filter_upwards [(hc n).2 h] with y hy
      exact iff_of_false hy h
  filter_upwards [h2] with y hy
  exact hsep _ (mem_univ _) _ (mem_univ _) hy

end IGBlueprint.Lib.N14_1
