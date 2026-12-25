import MoT.S15A21B
import MoT.S15A21C

/-!
# 15.A21, the path to a given contact

`Q_x` is the image under `z ↦ x z` of `Q_1` (scaling), and `Q_1` is the image under `z ↦ z/(1+z)` of
the complete chord of `armWord` (`chordal_point_one`). So the statement holds for every `x > 0`.
`image_law`: the image of `Q_x` under `toContact x` is the chord of `armWord`, for every `x > 0` (first clause of 15.A3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A21

open MoT.Sk15 MoT.Anc

attribute [-instance] IGBlueprint.curveTopology

/-- **15.A21, the path to a given contact** (`20-incoming` 26-131). `Q_x` is the law of `SLE_k` with the forces
`w-2` at `0+` and `-4` at `x`. For almost every (in fact for every) `x > 0` it is almost surely a simple path in the closed half-plane from `0`
to `x`. -/
theorem n15_A21 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    AEMeasurable (fun x => chordal (γ ^ 2) (pointWord w x)) (volume.restrict (Ioi 0)) ∧
    ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), IsProbabilityMeasure (chordal (γ ^ 2) (pointWord w x)) ∧
      ∀ᵐ c ∂chordal (γ ^ 2) (pointWord w x), c.Simple ∧ c.start = pt 0 ∧ c.finish = realPt x ∧ c.trace ⊆ closure half :=
  ⟨aemeasurable_point hγ, by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using point_facts hγ hw hw' hx⟩

end MoT.S15A21
