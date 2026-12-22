import IGBlueprint.Lib.N27_4_CoupledPath
import IGBlueprint.Lib.N27_4_CutFiber
import IGBlueprint.Lib.N27_4_SlotDefs

/-! Paths of the held stage on almost every label (Node 27.4, card 181). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint IGBlueprint.Lib InteractingSLE

theorem label_path {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered)
    {P : Measure HField} [IsProbabilityMeasure P] {D : HField → Stage × HField}
    (hD : HasLawOn P D (coupled k w)) {Z : Type} [MeasurableSpace Z]
    {R : HField → Z} (hr : Measurable R) :
    ∀ᵐ x ∂P, SlitPath k w (D x).1 ∧
      ∀ᵐ y ∂condDistrib id R P (R x), SlitPath k w (D y).1 := by
  haveI : Nonempty HField := ⟨0⟩
  have h1 : ∀ᵐ p ∂P.map D, SlitPath k w p.1 := by
    rw [hD.2]
    exact ae_isIntegratedSLEPath_coupled hk hw
  have h2 : ∀ᵐ x ∂P, SlitPath k w (D x).1 := ae_of_ae_map hD.1 h1
  exact h2.and (ae_of_ae_map hr.aemeasurable (ae_ae_condDistrib_id hr.aemeasurable h2))

end IGBlueprint.Lib.N27_4
