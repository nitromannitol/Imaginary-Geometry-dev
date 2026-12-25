import IGBlueprintAudit.IV1_2.Defs.IGBlueprint.Geometry

/-! Copies from `IGBlueprint/Chordal.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

abbrev lam := InteractingSLE.sleLambda
abbrev chi := QuantumZipper.chiC

def period (k : ℝ) := 2 * π * chi k

def crit (q : ℝ) := q/2 - 4

def flowing (k : ℝ) : Prop := 0 < k ∧ k < 4

instance optionSigma {α : Type} [MeasurableSpace α] : MeasurableSpace (Option α) :=
  MeasurableSpace.generateFrom (insert {none} {B | ∃ A : Set α, MeasurableSet A ∧ B = some '' A})

instance listSigma {α : Type} [MeasurableSpace α] : MeasurableSpace (List α) :=
  MeasurableSpace.comap (fun l : List α => fun i : ℕ => l[i]?) inferInstance

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

end IGBlueprint

end

end
