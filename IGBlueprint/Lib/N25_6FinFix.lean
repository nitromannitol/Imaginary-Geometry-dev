import IGBlueprint.Lib.N25_6FinRay
import IGBlueprint.S04Local

/-!
# Node 25.6: the corridor clause

The second clause of node 25.6 is node 4.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N25_6Fin

open IGBlueprint

/-- The second clause of 25.6. -/
theorem corridors (k : ℝ) (hk : flowing k) :
    ∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched k w m → C.comparison V k w m :=
  (IGBlueprint.n4_1 k hk.1).2

end IGBlueprint.Lib.N25_6Fin
