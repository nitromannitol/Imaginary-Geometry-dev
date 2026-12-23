import IGBlueprint.Lib.N42_4FinBox
import IGBlueprint.Lib.N27_1FinUni

/-!
# Node 42.4: two observations which agree on an event

`fib_eq`: if two observations agree on an event which both see, then the conditional laws agree there. `given_stay`: a conditional
law is carried by the observed event.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N42_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N22_1Fin (StdAe)

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {J : Measure Y} {F F' : Y → X} {κ κ' : X → Measure Y} {S : Set X}

theorem given_restrict (h : Given J F id κ) (hS : MeasurableSet S) : Given (J.restrict (F ⁻¹' S)) F id κ := by
  have hE : NullMeasurableSet (F ⁻¹' S) J := h.1.nullMeasurable hS
  have hac : J.restrict (F ⁻¹' S) ≪ J := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hmap : (J.restrict (F ⁻¹' S)).map F ≪ J.map F := by
    rw [← Measure.restrict_map_of_aemeasurable h.1 hS]
    exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  refine ⟨h.1.mono_ac hac, aemeasurable_id, h.2.2.1.mono_ac hmap, hmap.ae_le h.2.2.2.1, fun A B hA hB => ?_⟩
  rw [Measure.restrict_apply₀' hE, Measure.restrict_restrict₀' hE, ← preimage_inter]
  have := h.2.2.2.2 (A ∩ S) B (hA.inter hS) hB
  rw [← this]
  congr 1
  ext y
  exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h3⟩, h2⟩, fun ⟨⟨h1, h3⟩, h2⟩ => ⟨⟨h1, h2⟩, h3⟩⟩

theorem given_congr (h : Given J F id κ) (he : F =ᵐ[J] F') : Given J F' id κ := by
  refine ⟨h.1.congr he, h.2.1, ?_, ?_, fun A B hA hB => ?_⟩
  · rw [← Measure.map_congr he]; exact h.2.2.1
  · rw [← Measure.map_congr he]; exact h.2.2.2.1
  · have h1 : F ⁻¹' A =ᵐ[J] F' ⁻¹' A := by
      filter_upwards [he] with y hy
      exact propext (by show F y ∈ A ↔ F' y ∈ A; rw [hy])
    have h2 := h.2.2.2.2 A B hA hB
    have h3 : J {y | F' y ∈ A ∧ id y ∈ B} = J {y | F y ∈ A ∧ id y ∈ B} := measure_congr (by
      filter_upwards [he] with y hy
      exact propext (by show (F' y ∈ A ∧ _) ↔ (F y ∈ A ∧ _); rw [hy]))
    rw [h3, h2, Measure.restrict_congr_set h1]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [he] with y hy
    rw [hy]

/-- **Two observations which agree on an event which both see have there the same conditional laws.** -/
theorem fib_eq [IsFiniteMeasure J] (hs : ∀ μ : Measure Y, StdAe μ) (h : Given J F id κ) (h' : Given J F' id κ')
    (hS : MeasurableSet S) (h1 : ∀ᵐ y ∂J, F y ∈ S ∨ F' y ∈ S → F y = F' y) : ∀ᵐ y ∂J, F y ∈ S → κ (F y) = κ' (F y) := by
  have hE : F ⁻¹' S =ᵐ[J] F' ⁻¹' S := by
    filter_upwards [h1] with y hy
    refine propext ⟨fun h2 => ?_, fun h2 => ?_⟩
    · show F' y ∈ S; rw [← hy (Or.inl h2)]; exact h2
    · show F y ∈ S; rw [hy (Or.inr h2)]; exact h2
  have hn : NullMeasurableSet (F ⁻¹' S) J := h.1.nullMeasurable hS
  have g1 := given_restrict h hS
  have g2 := given_restrict h' hS
  rw [← Measure.restrict_congr_set hE] at g2
  have he : F' =ᵐ[J.restrict (F ⁻¹' S)] F := by
    rw [EventuallyEq, ae_restrict_iff'₀ hn]
    filter_upwards [h1] with y hy h2 using (hy (Or.inl h2)).symm
  have h3 := N27_1Fin.given_unique g1 (given_congr g2 he) (hs _)
  exact (ae_restrict_iff'₀ hn).1 h3

/-- **A conditional law is carried by the observed event.** -/
theorem given_stay (h : Given J F id κ) (hS : MeasurableSet S) : ∀ᵐ y ∂J, F y ∈ S → ∀ᵐ z ∂κ (F y), F z ∈ S := by
  have h1 := given_fib (given_restrict h hS) (q := fun y => F y ∈ S) (by
    rw [ae_restrict_iff'₀ (h.1.nullMeasurable hS)]
    exact ae_of_all _ fun _ h => h)
  exact (ae_restrict_iff'₀ (h.1.nullMeasurable hS)).1 h1

end IGBlueprint.Lib.N42_4Fin
