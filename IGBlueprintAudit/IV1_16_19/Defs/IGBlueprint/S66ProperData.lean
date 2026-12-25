import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S65OriginalData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.JoiningData

/-! Copies from `IGBlueprint/S66ProperData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- Original interior-source rays. The continued lifts are built by
joining the rooted and old banks, independently of the geometric selector. -/
def profileBanks (K : ℝ) (w : Word) (u : ℂ) (g : HField) : BankPair :=
  (fusedAt K w g u).parentArm

def originalBankMatch (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  let d := fusedAt K w g u
  d.actualParentBanks ∧
  ∀ s, (geometricBanks K w u g s).map (coverOut u) = profileBanks K w u g s

def lowerProper (K : ℝ) (w : Word) (u : ℂ) :=
  liftedGeometry K w u ∧ properProduct K w u ∧
  ∀ᵐ g ∂w.field K, originalBankMatch K w u g ∧
    let Z := geometricBanks K w u g
    let X := fullLift K w u g
    Z.ordered X ∧ ∀ C ∈ Z.disks, ∀ s, BackwardsOn X (Z.across C s)

end IGBlueprint

end

end
