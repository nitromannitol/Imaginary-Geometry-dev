import IGBlueprint.Lib.N49_1FinDefs
import IGBlueprint.Lib.N15_8Fin

/-!
# Node 49.1: events which are determined by a path

`known_of`: an event which is measurable up to null sets and which, off a null set, is the same for two fields with the same continuous
observation, is known from this observation (separation of analytic sets).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N49_1Fin

theorem known_of {P : Measure HField} {f : HField → ℝ≥0 → ℝ × ℝ} (hf : Measurable f) {A : Set HField} (hA : NullMeasurableSet A P)
    {G : HField → Prop} (hG : ∀ᵐ g ∂P, G g) (hc : ∀ g, G g → Continuous (f g)) (hd : ∀ g g', G g → G g' → f g = f g' → g ∈ A → g' ∈ A) :
    Known P (observed f) A := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn _
  obtain ⟨A₀, hA₀, hAe⟩ := hA
  let R : (ℝ≥0 → ℝ × ℝ) → ℕ → ℝ × ℝ := fun x n => x (TopologicalSpace.denseSeq ℝ≥0 n)
  have hR : Measurable R := Measurable.of_eval fun n => measurable_pi_apply _
  have h1 : ∀ᵐ g ∂P, G g ∧ (g ∈ A ↔ g ∈ A₀) := hG.and (hAe.mono fun g hg => iff_of_eq hg)
  obtain ⟨M, hM, hMm, hMp⟩ := h1.exists_measurable_mem
  have hF : Measurable (R ∘ f) := hR.comp hf
  have key : ∀ g g', g ∈ M → g' ∈ M → R (f g) = R (f g') → g ∈ A₀ → g' ∈ A₀ := by
    intro g g' hg hg' e h2
    have h3 : f g = f g' := Continuous.ext_on (TopologicalSpace.denseRange_denseSeq ℝ≥0) (hc g (hMp g hg).1) (hc g' (hMp g' hg').1) (by
      rintro _ ⟨n, rfl⟩; exact congrFun e n)
    exact (hMp g' hg').2.1 (hd g g' (hMp g hg).1 (hMp g' hg').1 h3 ((hMp g hg).2.2 h2))
  have a1 : AnalyticSet ((R ∘ f) '' (M ∩ A₀)) := (hMm.inter hA₀).analyticSet_image hF
  have a2 : AnalyticSet ((R ∘ f) '' (M \ A₀)) := (hMm.diff hA₀).analyticSet_image hF
  obtain ⟨C, c1, c2, c3⟩ := a1.measurablySeparable a2 (by
    rw [Set.disjoint_left]
    rintro _ ⟨g, hg, rfl⟩ ⟨g', hg', e⟩
    exact hg'.2 (key g g' hg.1 hg'.1 e.symm hg.2))
  refine ⟨f ⁻¹' (R ⁻¹' C), ⟨R ⁻¹' C, hR c3, rfl⟩, ?_⟩
  filter_upwards [hM] with g hg
  rw [(hMp g hg).2]
  constructor
  · exact fun h2 => c1 ⟨g, ⟨hg, h2⟩, rfl⟩
  · intro h2
    by_contra h3
    exact Set.disjoint_left.1 c2 ⟨g, ⟨hg, h3⟩, rfl⟩ h2

end IGBlueprint.Lib.N49_1Fin
