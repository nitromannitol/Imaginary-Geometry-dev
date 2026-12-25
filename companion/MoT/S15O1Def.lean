import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData
import Mathlib

/-! # The word of piece 15.O1: thin sets -/

set_option autoImplicit false
noncomputable section

open Set IGBlueprint

namespace MoT.S15O1

/-- **Thin set.** `S` is relatively closed in the window `U`, and its part in `U` has dimension below `2 - 2/8`. This is the condition under
which `H^{-1/8}_loc` has no distribution supported on `S` (text 21-thin, lines 392 to 401: "of dimension at most `1+k/8 < 2-2/8`"). Points
of `S` outside `U` do not count. -/
def IsThin (U : Window) (S : Set ℂ) : Prop :=
  IsOpen (points U \ S) ∧ dimH (points U ∩ S) < ENNReal.ofReal (2 - 2 * (1 / 8))

end MoT.S15O1
