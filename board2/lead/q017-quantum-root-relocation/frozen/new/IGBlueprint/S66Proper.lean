import IGBlueprint.S65Original
import IGBlueprint.S66Carried

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def profileBanks (K : ℝ) (w : Word) (g : HField) : BankPair :=
  fun s => (Outward.result (dual K) (w.outerSteps K) [foreverTurn s.θ s]
    (centeredOut (dual K) g)).state.past

def originalBankMatch (K : ℝ) (w : Word) (u : ℂ) (g : HField) :=
  ∀ s, (geometricBanks K w u g s).map (coverOut u) = profileBanks K w g s

def lowerProper (K : ℝ) (w : Word) (u : ℂ) :=
  liftedGeometry K w u ∧ properProduct K w u ∧
  ∀ᵐ g ∂w.field K, originalBankMatch K w u g ∧
    let Z := geometricBanks K w u g
    let X := fullLift K w u g
    Z.ordered X ∧ ∀ C ∈ Z.disks, ∀ s, BackwardsOn X (Z.across C s)

/-- 66.3. Use the marked cover from the original opening.
The conditional product includes the actual component fields. -/
theorem n66_3 (K : ℝ) (w : Word) (u : ℂ)
    (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    lowerProper K w u := by
  sorry

end IGBlueprint
