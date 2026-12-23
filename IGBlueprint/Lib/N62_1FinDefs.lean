import IGBlueprint.S62JumpsData
import IGBlueprint.Lib.N33_1RepDefs

/-!
# Node 62.1: the statement and the two steps
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace IGBlueprint.Lib.N62_1Fin
open IGBlueprint IGBlueprint.Lib
export IGBlueprint (radialTarget radialPath)

/-- **Step 1**: a path to an interior target meets the circle in a set of length zero, if every sided sum of its weights is in the return
range. -/
def CircleStep : Prop := ∀ K : ℝ, narrow K → ∀ w : Word, w.returnRange K → ∀ u ∈ H, ∀ᵐ g ∂w.field K,
  circleNull ((radialPath K w u g).trace ∩ unitCircle)

/-- **Step 2**: the jump law of a flank at its arrival at a point of the line. -/
def JumpStep : Prop := ∀ K : ℝ, narrow K → ∀ b : Steps, b.valid → ∀ z ∈ H, ∀ θ : ℝ, ∀ᵐ h ∂b.law,
  let a : Arrival := ⟨dual K,θ,b,z,h⟩
  a.regularHit → a.jumpLaw

/-- **Node 62.1.** -/
def Statement : Prop := ∀ (K : ℝ) (_ : narrow K),
    let k := dual K
    (∀ w : Word, w.returnRange K → ∀ u ∈ H, ∀ᵐ g ∂w.field K,
      circleNull ((radialPath K w u g).trace ∩ unitCircle)) ∧
    ∀ b : Steps, b.valid → ∀ z ∈ H, ∀ θ : ℝ, ∀ᵐ h ∂b.law,
      let a : Arrival := ⟨k,θ,b,z,h⟩
      a.regularHit → a.jumpLaw

/-- The assembly. -/
theorem statement_of (h1 : CircleStep) (h2 : JumpStep) : Statement := fun K hK => ⟨h1 K hK, h2 K hK⟩

end IGBlueprint.Lib.N62_1Fin
