import IGBlueprint.Lib.Stm56_10
import IGBlueprint.S56OrdinaryData

/-!
# Node 56.10: two random circle maxima: the statement and its steps

`Shared56_10` is the text of the node; it is the same on the shared main. The steps; each of them stands alone:
* `NumStep`: the four numbers and the window of 56.4 at `K = 5`, `ρ = -4/3`.
* `LowStep`: the maximum one has positive probability in both examples.
* `OrdStep`: the essential maximum two at variance three.
* `CtrStep`: the essential maximum three at variance five, from the text of 56.4 (the only step with an input).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N56_10Fin

open IGBlueprint IGBlueprint.Lib

/-- The text of the node. -/
def Shared56_10 : Prop := ∀ w v : ℝ, sidedStart v →
  sourceMax 3 (lam 3/2) = 3 ∧ twoPeaks 3 (-3/2) w v 2 ∧
  bankJ 5 (-4/3) = 4 ∧ intrinsicMax 5 = 2 ∧ twoPeaks 5 (-4/3) w v 3

/-- The text of the frozen node. -/
theorem frozen (H : Shared56_10) : IGBlueprint.Lib.Stm.n56_10 := H

/-- The numbers, and the window of 56.4. -/
def NumStep : Prop := sourceMax 3 (lam 3/2) = 3 ∧ bankJ 5 (-4/3) = 4 ∧ intrinsicMax 5 = 2 ∧
  (2/3)*lam 5 ∈ Ioo (period (dual 5)/2) (2*lam 5) ∧ (2/3)*lam 5/lam 5-2 = -4/3

/-- With positive probability the maximum is one. -/
def LowStep : Prop := ∀ w v : ℝ, sidedStart v →
  0 < OneRadial 3 (-3/2) 0 w v {a | a.circlePeak 1} ∧ 0 < OneRadial 5 (-4/3) 0 w v {a | a.circlePeak 1}

/-- The essential maximum at variance three. -/
def OrdStep : Prop := ∀ w v : ℝ, sidedStart v → Radial.essentialPeak (OneRadial 3 (-3/2) 0 w v) 2

/-- The essential maximum at variance five, from 56.4 there. -/
def CtrStep : Prop := lowCircle 5 (-4/3) 0 → ∀ w v : ℝ, sidedStart v → Radial.essentialPeak (OneRadial 5 (-4/3) 0 w v) 3

/-- **The assembly.** -/
theorem n56_10_of_steps (s1 : NumStep) (s2 : LowStep) (s3 : OrdStep) (s4 : CtrStep) (h : lowCircle 5 (-4/3) 0) : Shared56_10 :=
  fun w v hv => ⟨s1.1, ⟨s3 w v hv, (s2 w v hv).1⟩, s1.2.1, s1.2.2.1, ⟨s4 h w v hv, (s2 w v hv).2⟩⟩

end IGBlueprint.Lib.N56_10Fin
