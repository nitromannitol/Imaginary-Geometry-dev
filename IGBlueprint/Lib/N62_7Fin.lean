import IGBlueprint.Lib.N62_7FinAsm
import IGBlueprint.Lib.N62_7FinStm
import IGBlueprint.Lib.N62_7FinBnk
import IGBlueprint.Lib.N62_7FinWrdA
import IGBlueprint.Lib.N62_7FinChd
import IGBlueprint.Lib.N62_7FinGod
import IGBlueprint.Lib.N62_7FinMeaA
import IGBlueprint.Lib.N62_7FinFac

/-!
# Node 62.7: injective old banks and forward order

`n62_7_of`: the statement of 62.7, from the statement of 62.5. In both statements the
mirrored field is the repaired `flip`, and the chord of a layer is `jointGraph` at the word and the layer; `returnLaw` and
`oldFacing` of `N62_7FinDefs` are the definitions of `S62Chords` and `S62Old` with these two parameters. The input 62.5 is used
for all three clauses: the first two need its jump law and its seam, the last one also the conditional law of the chords given the
landing record.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter
open scoped Real

namespace IGBlueprint.Lib.N62_7Fin

open IGBlueprint IGBlueprint.Lib

/-- **62.7 from 62.5.** -/
theorem n62_7_of
    (n62_5 : ∀ (K : ℝ) (w : Word) (u : ℂ) (θ : ℝ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H)
      (_ht : θ ∈ Icc (π/2) (3*π/2)), returnLaw N43_3Fin.flip N47_2Fin.jointGraph K w u θ) :
    ∀ (K : ℝ) (w : Word) (u : ℂ) (θ : ℝ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H)
      (_ht : θ ∈ Icc (π/2) (3*π/2)),
      ∀ᵐ g ∂w.field K,
        let a := outwardArrival K w u θ g
        a.regularHit → oldCollars a ∧ oldLifts a ∧
          (w.returnRange K → ∀ j ≤ a.turns, oldFacing N43_3Fin.flip N47_2Fin.jointGraph a j) :=
  goal_of liftStep slitStep geomStep bankStep wordStep chordStep meaStep goodStep facingStep n62_5

/-- The same with the names of the statements. -/
theorem goal_of_open : Open62_5 → Goal62_7 := n62_7_of

end IGBlueprint.Lib.N62_7Fin
