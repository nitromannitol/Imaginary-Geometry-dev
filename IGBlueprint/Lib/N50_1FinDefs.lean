import IGBlueprint.S66ProperData
import IGBlueprint.S50ProperData
import IGBlueprint.S42OccupiedData
import IGBlueprint.Lib.N57_2FinDefs
import IGBlueprint.Lib.N65_4FinDefs

/-!
# Node 50.1: the statement, and the steps

In the text (`S66ProperData`, `S50ProperData`) the banks are compared with the glued banks `Fusion.parentArm`. What reads the radial path or
the graph is taken from 56.9, 57.2 and 65.4 (Lib) by `export`.

The first half of 50.1 is 66.3 for the word `(d;d)`, nothing less. The second half follows from it without further input:
* `OuterStep`: the outward data of `(d;d)` are `-λ` on the right and `λ` on the left, off `0`.
* `WallStep` (deterministic): data inherited from `(d;d)` have these heights at every unmarked point, also on an interval of the original line.
* `CritStep` (deterministic): such data give the word `(d;d)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N50_1Fin

open IGBlueprint IGBlueprint.Lib
export IGBlueprint (profileBanks originalBankMatch lowerProper criticalProduct)
export IGBlueprint.Lib.N56_9Fin (radialPath fullLift properShape geometricBanks liftedGeometry)
export IGBlueprint.RoundCell (tracesGap)
export IGBlueprint (coverGraphs properProduct)
export IGBlueprint.Fusion (parentArm actualParentBanks)

section Rep

/-- **50.1**. -/
def Statement : Prop := ∀ (K : ℝ) (u : ℂ) (_hK : narrow K) (_hu : u ∈ H),
    lowerProper K (criticalPair K) u ∧ criticalProduct K (criticalPair K) u

/-- **66.3**. -/
def Open66_3 : Prop := ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H), lowerProper K w u

end Rep

/-- The part of 66.3 which is used: the word `(d;d)`. -/
def Used66_3 : Prop := ∀ (K : ℝ) (u : ℂ), narrow K → u ∈ H → lowerProper K (criticalPair K) u

/-! ### The steps -/

/-- **The outward data of the word `(d;d)`.** -/
def OuterStep : Prop := ∀ K : ℝ, 4 < K → ∀ (s : Side) (y : ℝ), y ∈ s.ray → y ∉ ((criticalPair K).outerSteps K).changes →
  ((criticalPair K).outerSteps K).value y = -s.sign * lam K

/-- **Data inherited from `(d;d)` have the heights of a wall everywhere.** -/
def WallStep : Prop := ∀ (K : ℝ) (u : ℂ) (d : RoundCell), 4 < K → {x : ℝ | d.chart u (realPt x) = pole}.Countable →
  d.inherits K (criticalPair K) u → ∀ (s : Side) (x : ℝ), x ∈ s.ray → x ∉ d.b.changes → d.b.value x = -s.sign * lam K

/-- **Data with the heights of a wall give the word `(d;d)`.** -/
def CritStep : Prop := ∀ (K : ℝ) (d : RoundCell), 4 < K → d.b.valid →
  (∀ (s : Side) (x : ℝ), x ∈ s.ray → x ∉ d.b.changes → d.b.value x = -s.sign * lam K) → criticalDisk K d

end IGBlueprint.Lib.N50_1Fin
