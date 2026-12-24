import IGBlueprint.Lib.N11_4TrimGateStmt

/-!
# Node 11.4: what the near stretch of the alternative chord needs of the gates
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N11_4

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N11_4Rdm2 IGBlueprint.Lib.N11_4Tfg

/-- The gates stay within the levels `14L` of the first end, and they meet each flank only before its first visit of the level `20L`.  A hypothesis
beside `TrimGateAt`, on the same gates: the near stretch of the alternative chord needs it. -/
structure GateNear (J₀ J₁ : Junction) (κ : Shape) (phys : (ℝ × ℝ) × Key × Key → Fin 2 → ℂ → Sph) (x : MidChord) : Prop where
  low : ∀ i, phys (x.key J₀ J₁ κ) i '' withRails ⊆ J₀.e.near (x.D₀ - 14 * J₀.L)
  early : ∀ i t, phys (x.key J₀ J₁ κ) i '' withRails ∩ (x.c t).trace ⊆
    dilation (Real.exp (J₀.e.sign * J₀.deep x.D₀)) '' (J₀.nearArc (J₀.deep x.D₀) (x.c t)).trace

end IGBlueprint.Lib.N11_4
