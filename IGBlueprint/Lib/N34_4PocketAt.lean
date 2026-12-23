import IGBlueprint.Pockets
import IGBlueprint.Fields

/-! # Nodes 34.3 and 34.4: the normalised pocket of a chord on a side -/

set_option autoImplicit false
noncomputable section

open Set
open scoped Classical Real

namespace IGBlueprint.Lib.N34_4

open IGBlueprint

/-- `p` is a pocket of `c` on the side `s`. It contains `y 0` if some pocket on that side does, and
its chart has norm one at the preimage of the first later point of the sequence in the pocket. -/
def PocketAt (s : Side) (p : Pocket) (y : ℕ → ℂ) (c : Curve) : Prop :=
  p.ofChord c ∧ p.side = s ∧
    ((∃ p' : Pocket, p'.ofChord c ∧ p'.side = s ∧ y 0 ∈ points p'.dom) → y 0 ∈ points p.dom) ∧
    ∀ n, y (n+1) ∈ points p.dom → (∀ i < n, y (i+1) ∉ points p.dom) →
      ∃ u ∈ QuantumZipper.H, ‖u‖ = 1 ∧ localCoord p.chart u = y (n+1)

end IGBlueprint.Lib.N34_4
