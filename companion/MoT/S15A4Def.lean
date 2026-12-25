import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S76WeldingData
import Mathlib
import MoT.SrfCut

/-!
# 15.A4, word: the banks of the pieces near the root can be read
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S15A4

/-- **The banks near the root can be read.** For each piece of the sector to the left of the chord `c` which lies in the half-disk of radius `r`,
in each of its charts, the approximants of the length of the field converge on both banks together. (`bankTotal` is read from the limit on both
rays, so without this the length of the left bank alone would have the default value `0`.) The condition sees the field on radius `r` only. -/
def BanksRead (γ r : ℝ) (h : HField) (c : Curve) : Prop :=
  ∀ p : Piece, IsPiece half (walls 0 fun _ : Fin 1 => c) p → p.U ⊆ pt '' Metric.ball 0 r →
    ∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (chg γ hWin (localCoord p.F) h)) ν

end MoT.S15A4
