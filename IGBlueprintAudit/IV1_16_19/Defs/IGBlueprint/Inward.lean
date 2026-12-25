import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S34Arc
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S04Path

/-! Copies from `IGBlueprint/Inward.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def inwardSeed (K r b : ℝ) : Seed := ⟨K,r/lam K-2,b⟩

def deletedPlane := win (({0} : Set ℂ)ᶜ)

def inversionPair (p : Seed) (h k : PlaneField) :=
  NegSobolev (1/8) k ∧
  restrictField deletedPlane k =
    pullAdd deletedPlane (fun z => z⁻¹) (fun _ => p.σ*π) (-h)

/-- At zero use the unique extension with mild negative Sobolev
regularity. Off zero the two signed arguments cancel exactly. -/
def invertedField (p : Seed) (h : WPField p.r) :=
  reduceField p.r (Classical.epsilon (inversionPair p h.rep))

def normalizedDisk (A : Window) (s : ℝ) (F : SphereMap) :=
  IsUniformization F disc (onSphere A) ∧ F (pt 0) = pt 0 ∧
    deriv (localCoord F) 0 = (Real.exp (-s) : ℂ)

end IGBlueprint

end

end
