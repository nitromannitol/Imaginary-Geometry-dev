import IGBlueprint.Laws

/-! 26.3: a recovery on a restricted law transfers to samples lying in the set. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem read_restricted {Ω X Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω} {J : Measure X}
    {F : Ω → X} {A : X → Y} {B : X → Z} {D : Set X}
    (hl : HasLawOn P F J) (hd : ∀ᵐ x ∂P, F x ∈ D)
    (hr : Recovers (J.restrict D) A B) : Recovers P (A ∘ F) (B ∘ F) := by
  obtain ⟨ha, g, hg, he⟩ := hr
  have hae := ha.ae_eq_mk
  have ham := ha.measurable_mk
  generalize ha.mk A = a at hae ham
  have h1 : ∀ᵐ y ∂J, y ∈ D → A y = a y := ae_imp_of_ae_restrict hae
  have h2 : ∀ᵐ y ∂J, y ∈ D → g (A y) = B y := ae_imp_of_ae_restrict he
  rw [← hl.2] at h1 h2
  have h1' := ae_of_ae_map hl.1 h1
  have h2' := ae_of_ae_map hl.1 h2
  have hcomp : AEMeasurable (a ∘ F) P := ham.comp_aemeasurable hl.1
  refine ⟨hcomp.congr ?_, g, hg, ?_⟩
  · filter_upwards [h1', hd] with x hx hxd
    exact (hx hxd).symm
  · filter_upwards [h2', hd] with x hx hxd
    exact hx hxd

end IGBlueprint.Lib.N26_3
