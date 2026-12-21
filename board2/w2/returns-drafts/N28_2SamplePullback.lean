import IGBlueprint.S27Common

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

variable {Ω Ξ X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace X]

/-- Observed laws pull back through an exact measurable law map. -/
theorem hasLaw_pullback {P : Measure Ω} {Q : Measure Ξ} {F : Ω → Ξ}
    (hF : HasLawOn P F Q) {G : Ξ → X} {L : Measure X}
    (hG : HasLawOn Q G L) : HasLawOn P (G ∘ F) L := by
  have hg : AEMeasurable G (P.map F) := hF.2.symm ▸ hG.1
  refine ⟨hg.comp_aemeasurable hF.1,?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable hg hF.1,hF.2,hG.2]

/-- An actual ray sample pulls back as a sample, including the random
aligned lift used by the plane definition. -/
theorem sample_pullback {P : Measure Ω} {Q : Measure Ξ} {F : Ω → Ξ}
    (hF : HasLawOn P F Q) {b : Background} {p : Seed} {z : ℂ} {θ : ℝ}
    {h : Ξ → Fld b.U} {γ : Ξ → Ray} (hs : RaySample b p Q z θ h γ) :
    RaySample b p P z θ (h ∘ F) (γ ∘ F) := by
  obtain ⟨hz,hγ,hrest⟩ := hs
  refine ⟨hz,(show AEMeasurable γ (P.map F) from hF.2.symm ▸ hγ).comp_aemeasurable hF.1,?_⟩
  by_cases hU : b.U = ⊤
  · simp only [if_pos hU] at hrest ⊢
    obtain ⟨e,he,hA⟩ := hrest
    refine ⟨e ∘ F,hasLaw_pullback hF he,?_⟩
    have hh : ∀ᵐ x ∂P.map F, ∃ i : ℤ,
        ((e x).addIndex i).aligned p (moveField ⊤ z (θ*p.σ) (h x)) ∧
        γ x = ((e x).addIndex i).sequence := hF.2.symm ▸ hA
    exact ae_of_ae_map hF.1 hh
  · simp only [if_neg hU] at hrest ⊢
    exact hasLaw_pullback hF hrest

/-- The actual marked sheet sample is preserved by an exact law map. -/
theorem onSheet_pullback {P : Measure Ω} {Q : Measure Ξ} {F : Ω → Ξ}
    (hF : HasLawOn P F Q) {k θ : ℝ} {b : Background} {p : Seed}
    {h : Ξ → Fld b.U} {γ : Ξ → Ray} {O : Window} {l : Sheet}
    (hs : OnSheet Q k b p θ h γ O l) : OnSheet P k b p θ (h ∘ F) (γ ∘ F) O l :=
  ⟨hs.1,hs.2.1,hs.2.2.1,hasLaw_pullback hF hs.2.2.2.1,
    sample_pullback hF hs.2.2.2.2.1,hs.2.2.2.2.2.1,hs.2.2.2.2.2.2⟩

end IGBlueprint.Lib.N28_2
