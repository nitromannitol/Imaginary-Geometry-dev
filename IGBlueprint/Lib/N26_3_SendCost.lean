import IGBlueprint.Lib.N26_3_MeanCost

/-! 26.3: a reading cost transfers along a law and a unit factor. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

theorem send_cost {Ω X Y R : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace R] {P : Measure Ω} {J : Measure X}
    {F : Ω → X} {Z : Ω → Y} {A : X → R} {B : X → ℂ} {V : Ω → ℂ} {d : ℝ}
    (hl : HasLawOn P F J) (hr : Recovers P Z (A ∘ F)) (ha : AEMeasurable A J)
    (hb : AEMeasurable B J) (hc : Cost J A B d)
    {c : ℂ} (hu : ‖c‖ = 1) (he : ∀ᵐ x ∂P, V x = c * B (F x)) :
    Cost P Z V d := by
  obtain ⟨g, hg, hgb, hcost⟩ := hc
  obtain ⟨-, r, hrm, hre⟩ := hr
  refine ⟨fun y => c * g (r y), measurable_const.mul (hg.comp hrm), fun y => ?_, ?_⟩
  · rw [norm_mul, hu, one_mul]
    exact hgb _
  have hm : AEStronglyMeasurable (fun y => ‖B y - g (A y)‖) J :=
    (hb.sub (hg.comp_aemeasurable ha)).norm.aestronglyMeasurable
  have h1 : (∫ x, ‖V x - c * g (r (Z x))‖ ∂P) = ∫ x, ‖B (F x) - g (A (F x))‖ ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [he, hre] with x h1 h2
    rw [h1, h2, ← mul_sub, norm_mul, hu, one_mul]
    rfl
  rw [h1]
  rw [← hl.2] at hm hcost
  rw [integral_map hl.1 hm] at hcost
  exact hcost

end IGBlueprint.Lib.N26_3
