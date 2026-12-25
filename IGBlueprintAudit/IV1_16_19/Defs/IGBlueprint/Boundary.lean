import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Pockets

/-! Copies from `IGBlueprint/Boundary.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

structure Steps where
  value : ℝ → ℝ
  changes : Finset ℝ

namespace Steps

def valid (b : Steps) := InteractingSLE.IsPiecewiseConstantBoundaryData b.value b.changes

def withHeight (b : Steps) (u : ℝ) : Steps := ⟨fun x => b.value x + u, b.changes⟩

def mean (b : Steps) :=
  Classical.epsilon (InteractingSLE.IsBoundedHarmonicExtension b.value (b.changes : Set ℝ))

def law (b : Steps) := gffLaw hWin b.mean

/-- The positions in the word are translated back to start at 0.
Pass θ = 0 after adding a height at variance four. -/
def word (b : Steps) (k x θ : ℝ) : Word :=
  ⟨List.ofFn fun i => (InteractingSLE.flowLineXL b.value b.changes x i,
    InteractingSLE.flowLineRhoL k b.value b.changes x θ i),
   List.ofFn fun i => (InteractingSLE.flowLineXR b.value b.changes x i,
    InteractingSLE.flowLineRhoR k b.value b.changes x θ i)⟩

end Steps

variable {Ω : Type} [MeasurableSpace Ω]

end IGBlueprint

end

end
