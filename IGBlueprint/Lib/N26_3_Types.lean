import IGBlueprint.Capacity
import IGBlueprint.S22Data
import IGBlueprint.S24Data
import IGBlueprint.Lib.N26_1Root
import IGBlueprint.Lib.N30_2PairLaw
import IGBlueprint.Lib.N30_2AmbientMean
import IGBlueprint.Lib.N25_2Pin
import IGBlueprint.Lib.N21_1

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real NNReal ENNReal Classical
namespace IGBlueprint.Lib.N26_3
open IGBlueprint IGBlueprint.Lib

def Predict {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (Z : Ω → X) (Y : Ω → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ g : X → ℂ, Measurable g ∧ (∀ x, ‖g x‖ ≤ 1) ∧
    (∫ ω, ‖Y ω - g (Z ω)‖ ∂P) < ε

def sectionOK (b : Background) (r : ℝ) (h : Fld b.U) : Prop :=
  b.U = ⊤ → h (unitTest b.U) ∈ Ico 0 r
end IGBlueprint.Lib.N26_3
