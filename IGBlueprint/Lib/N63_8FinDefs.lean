import IGBlueprint.Lib.N62_3FinDefs
import IGBlueprint.Lib.N63_7FinDefs

/-!
# Node 63.8: the statement, and the steps

`Goal` is the text of `n63_8` in `S62Corner.lean`: `succeeds` is `N62_3Fin.succeeds` (their graph and mirrored field in the
attempt, their banks), `completed` is `N63_7Fin.completed`. The jumps, the index, the turns and the weights read none of the repaired definitions.

The steps; each stands alone:
* `LandedStep` of 62.3: the ray lands. Here it comes from the first clause of 63.7, so 25.6 is not an input;
* `HalfStep`: 62.3 without its hypothesis;
* `LowStep`: the native arrival is a `Twin` of the corner test, one period lower;
* `RightStep`: the attempt at the chosen corner of the native arrival is its completed curve;
* `WrongStep`: the attempt at a corner with jump `0` is not the bank, for both corners (62.3 states it for the eastern one).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N63_8Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (rootPhysical)
export IGBlueprint (succeeds)
export IGBlueprint.Lib.N63_7Fin (completed)
open IGBlueprint.Lib.N62_7Fin (Slit)
open IGBlueprint.Lib.N63_7Fin (Twin)

/-- **63.8**. -/
def Goal : Prop :=
    bothHalves ∧ cornerLaw {h | ¬ succeeds h .right} = 1/2 ∧
    (∀ᵐ h ∂cornerLaw,
      let a := cornerTest h
      let b := rootNative (16/3) .right Complex.I .right h
      b.jumpLaw ∧ b.c = 0 ∧ b.index = a.index-1 ∧ b.jumps = a.jumps ∧
      (succeeds h .right ↔ a.jumps = (0,lam 3)) ∧
      (succeeds h .left ↔ a.jumps = (lam 3,0)) ∧
      (∀ e, succeeds h e ↔ a.jump e = lam 3) ∧
      b.turns = 0 ∧ b.forwardWeight b.chosen = -1 ∧
      completed b = rootPhysical (16/3) .right Complex.I h .right)

/-! ### The steps -/

/-- The native arrival of the corner test. -/
abbrev nat (h : HField) : Arrival := rootNative (16/3) .right Complex.I .right h

/-- The part of 63.7 which is used. -/
def Used63_7 : Prop := ∀ᵐ h ∂cornerLaw, N63_7Fin.rootReturns (16/3) .right Complex.I h

/-- **62.3** as soon as the ray lands. -/
def HalfStep : Prop := N62_3Fin.LandedStep → N62_3Fin.Statement

/-- **The native arrival** has the same ray, one period lower. -/
def LowStep : Prop := ∀ᵐ h ∂cornerLaw, (cornerTest h).regularHit → Twin 1 (cornerTest h) (nat h)

/-- **The attempt at the chosen corner** is the completed curve of the native arrival (deterministic). -/
def RightStep : Prop := ∀ (h : HField) (e : Side), Twin 1 (cornerTest h) (nat h) → (cornerTest h).index = (nat h).index + 1 →
  (nat h).index = e.select 1 0 → Slit (cornerTest h).stem Complex.I (cornerTest h).x (cornerTest h).port (cornerTest h).seam →
  Slit (nat h).stem Complex.I (nat h).x (nat h).port (nat h).seam →
    N62_3Fin.singleCompletion (cornerTest h) e = completed (nat h)

/-- **The attempt at a corner with jump `0`** is not the bank. -/
def WrongStep : Prop := N62_3Fin.LandedStep → ∀ᵐ h ∂cornerLaw, ∀ e, (cornerTest h).jump e = 0 → ¬ succeeds h e

end IGBlueprint.Lib.N63_8Fin
