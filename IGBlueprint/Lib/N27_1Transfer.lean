import IGBlueprint.Lib.N27_1Hyp

/-! Node 27.1 (board draft, igc-c2), step A4 measure theory: `Positive` is transported through
mutual absolute continuity (`Equivalent`), through a law (`HasLawOn`), and out of a disintegration
(`Given`) by a positive-mass slice on which the kernel is positive. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

variable {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]

theorem positive_of_nullMeasurable {P : Measure Ω} {S A : Set Ω} (hS : NullMeasurableSet S P)
    (hSA : S ⊆ A) (hpos : 0 < P S) : Positive P A := by
  obtain ⟨C, hCS, hC, hCe⟩ := hS.exists_measurable_subset_ae_eq
  exact ⟨C, hC, hCS.trans hSA, by rw [measure_congr hCe]; exact hpos⟩

theorem positive_of_equivalent {μ ν : Measure X} {A : Set X} (h : Equivalent μ ν)
    (hA : Positive ν A) : Positive μ A := by
  obtain ⟨B, hB, hBA, hpos⟩ := hA
  refine ⟨B, hB, hBA, pos_iff_ne_zero.2 fun h0 => hpos.ne' (h.2 h0)⟩

theorem positive_preimage {P : Measure Ω} {F : Ω → X} {A : Set X} (hF : AEMeasurable F P)
    (hA : Positive (P.map F) A) : Positive P (F ⁻¹' A) := by
  obtain ⟨B, hB, hBA, hpos⟩ := hA
  rw [Measure.map_apply_of_aemeasurable hF hB] at hpos
  exact positive_of_nullMeasurable (hF.nullMeasurable hB) (preimage_mono hBA) hpos

theorem positive_of_hasLawOn {P : Measure Ω} {F : Ω → X} {μ : Measure X} {A : Set X}
    (hF : HasLawOn P F μ) (hA : Positive μ A) : Positive P (F ⁻¹' A) := by
  rw [← hF.2] at hA
  exact positive_preimage hF.1 hA

/-- A positive-mass slice `F ∈ A` on which the conditional law charges `B` gives a positive event. -/
theorem positive_of_given {P : Measure Ω} {F : Ω → X} {G : Ω → Y} {K : X → Measure Y}
    (hG : Given P F G K) {A : Set X} {B : Set Y} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hFA : 0 < P (F ⁻¹' A)) (hK : ∀ᵐ x ∂P.map F, x ∈ A → 0 < K x B) :
    Positive P {ω | F ω ∈ A ∧ G ω ∈ B} := by
  obtain ⟨hF, hGm, hKm, -, hform⟩ := hG
  have hS : NullMeasurableSet {ω | F ω ∈ A ∧ G ω ∈ B} P :=
    (hF.nullMeasurable hA).inter (hGm.nullMeasurable hB)
  refine positive_of_nullMeasurable hS subset_rfl ?_
  rw [hform A B hA hB]
  have hmeasK : AEMeasurable (fun ω => K (F ω) B) P :=
    ((Measure.measurable_coe hB).comp_aemeasurable hKm).comp_aemeasurable hF
  have hK' : ∀ᵐ ω ∂P, F ω ∈ A → 0 < K (F ω) B := ae_of_ae_map hF hK
  rw [pos_iff_ne_zero]
  intro h0
  rw [lintegral_eq_zero_iff' hmeasK.restrict] at h0
  have hfalse : ∀ᵐ ω ∂P.restrict (F ⁻¹' A), False := by
    have h1 : ∀ᵐ ω ∂P.restrict (F ⁻¹' A), F ω ∈ A := ae_restrict_mem₀ (hF.nullMeasurable hA)
    filter_upwards [h0, h1, ae_restrict_of_ae hK'] with ω h0ω h1ω hKω
    have h2 := hKω h1ω
    simp only [Pi.zero_apply] at h0ω
    rw [h0ω] at h2
    exact lt_irrefl _ h2
  rw [ae_iff] at hfalse
  simp only [not_false_eq_true, setOf_true, Measure.restrict_apply_univ] at hfalse
  exact hFA.ne' hfalse

end IGBlueprint.Lib.N27_1
