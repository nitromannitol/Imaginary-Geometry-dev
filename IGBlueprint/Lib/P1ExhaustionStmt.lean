import IGBlueprint.Lib.PrintedP16ExhaustDefs

/-!
# The whole path up to the boundary does not depend on the exhaustion: statements

`printed_maximal` and `counter_whole` give one law for each exhaustion `W`, and the paths of the
coupling are coded by the windows of `W`.  The statements here read the code of a coupling for a
second exhaustion `W'` along the windows of `W`, and say that the law with the field is then the
law of a coupling for `W`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.PrintedIV

/-- The code `e`, made for the exhaustion `W'`, read up to the exit of the window `V`: the path of
the first window of `W'` which contains the closure of `V`, stopped at the exit of `V`. -/
def readAlong (W' : ℕ → Window) (V : Window) (e : Ray) : PlaneRay :=
  (e (sInf {j | insideCompactly V (W' j)})).exitRay V

/-- Theorem 1.1: every window of one exhaustion is compactly inside a window of the other, and two
couplings, one for each exhaustion, give one law to the paths up to the exits of the windows of `W`
together with the field. -/
def PrintedExhaustionStmt : Prop :=
  ∀ (p : Seed), p.good → ∀ (U : Window) (m : ℂ → ℝ), properData U m →
    ∀ W W' : ℕ → Window, Exhausts U W → Exhausts U W' →
    (∀ i, ∃ j, insideCompactly (W i) (W' j)) ∧
    ∀ J J' : Measure (MaxPair U), PrintedMaximal p m W J → PrintedMaximal p m W' J' →
      let q := fun x : MaxPair U => ((fun i => (x.1 i).noLift ((x.1 i).exitTime (W i))), x.2)
      let q' := fun x : MaxPair U =>
        ((fun i => (readAlong W' (W i) x.1).noLift ((readAlong W' (W i) x.1).exitTime (W i))), x.2)
      AEMeasurable q J ∧ AEMeasurable q' J' ∧ J.map q = J'.map q'

/-- Theorem 1.6: the same for the counterflow line from `z`, with exhaustions of the domain seen
from `z`. -/
def CounterExhaustionStmt : Prop :=
  ∀ K α β : ℝ, 4 < K → α < chi K →
  ∀ (U : Window) (m : ℂ → ℝ) (z : ℂ), Greenian U → U ≠ ⊤ → IsConnected (points U) →
    Harmonic (points U) m → z ∈ points U →
  ∀ W W' : ℕ → Window, Exhausts (around U z) W → Exhausts (around U z) W' →
    (∀ i, ∃ j, insideCompactly (W i) (W' j)) ∧
    ∀ J J' : Measure (Ray × Fld U),
      PrintedCounter K α β U m z W J → PrintedCounter K α β U m z W' J' →
      let q := fun x : Ray × Fld U => ((fun i => (x.1 i).noLift ((x.1 i).exitTime (W i))), x.2)
      let q' := fun x : Ray × Fld U =>
        ((fun i => (readAlong W' (W i) x.1).noLift ((readAlong W' (W i) x.1).exitTime (W i))), x.2)
      AEMeasurable q J ∧ AEMeasurable q' J' ∧ J.map q = J'.map q'

end IGBlueprint.PrintedIV
