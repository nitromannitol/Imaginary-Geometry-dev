import IGBlueprint.Lib.N7_4FinBH
import IGBlueprint.Lib.N7_4FinBG
import IGBlueprint.Lib.N7_4FinBI
import IGBlueprint.Lib.N7_4FinBD

/-!
# Node 7.4: the two cuts, the first line first

`wA`, `eA`: the state after the first line has run to its exit from the ball of radius `R`. `fA`: the exit set of
the ball, read by the second line. `TA`: the exit time of the second line. `sgA`, `alA`: the two pieces.
`Ok₁`, `Ok₂`: the facts at the two cuts. `GA`: the mean of a function of the two lines after both cuts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_4Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N17_2Chart (aff)
open IGBlueprint.Lib.N8_3Fin (farSet)

/-- The word of the first line after its exit. -/
def wA (k : ℝ) (w : Word) (R : ℝ) (a : Stage) : Word := mW k w a (cT (farSet R) a)

/-- The launch point of the second line after the exit of the first one. -/
def eA (s : Side) (R : ℝ) (a : Stage) : ℝ := mE s 0 a (cT (farSet R) a)

/-- The chart after the exit of the first line, read from the launch point of the second one. -/
def cA (s : Side) (R : ℝ) (a : Stage) : SphereMap := a.zipChart (cT (farSet R) a) ∘ aff 1 (eA s R a)

/-- The outside of the ball, as the second line sees it. -/
def fA (s : Side) (R : ℝ) (a : Stage) : Set Sph := closure half ∩ cA s R a ⁻¹' farSet R

/-- The exit time of the second line. -/
def TA (s : Side) (R : ℝ) (a b : Stage) : ℝ≥0 := cT (fA s R a) b

/-- The piece of the first line. -/
def sgA (R : ℝ) (a : Stage) : Curve := a.segment (cT (farSet R) a)

/-- The piece of the second line. -/
def alA (s : Side) (R : ℝ) (a b : Stage) : Curve := (b.segment (TA s R a b)).map (cA s R a)

/-- The chart after both cuts. -/
def chA (s : Side) (R : ℝ) (a b : Stage) : SphereMap :=
  a.zipChart (cT (farSet R) a) ∘ yC s (eA s R a) b (TA s R a b)

/-- The law of the two rests. -/
def JA (k : ℝ) (s : Side) (w : Word) (R : ℝ) (a b : Stage) : Measure (Curve × Curve) :=
  Jw k s (yW k s (wA k w R a) (eA s R a) b (TA s R a b)) (yE s (eA s R a) b (TA s R a b))

/-- The mean after both cuts. -/
def GA (k : ℝ) (s : Side) (w : Word) (R : ℝ) (Ψ : Curve × Curve → ℝ≥0∞) (a b : Stage) : ℝ≥0∞ :=
  ∫⁻ z, Ψ ((sgA R a).join (z.1.map (chA s R a b)), (alA s R a b).join (z.2.map (chA s R a b))) ∂JA k s w R a b

/-- The facts at the exit of the first line. -/
def Ok₁ (s : Side) (w : Word) (R : ℝ) (a : Stage) : Prop :=
  Slt s w a (cT (farSet R) a) ∧ (sgA R a).finish ∈ half

/-- The facts at the exit of the second line. -/
def Ok₂ (k : ℝ) (s : Side) (w : Word) (R : ℝ) (a b : Stage) : Prop :=
  Slt s.opp (oword k s (wA k w R a) (eA s R a)) b (TA s R a b) ∧ (b.segment (TA s R a b)).finish ∈ half

end IGBlueprint.Lib.N7_4Fin
