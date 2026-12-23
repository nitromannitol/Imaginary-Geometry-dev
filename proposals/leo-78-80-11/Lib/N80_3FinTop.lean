import IGBlueprint.Lib.N80_3FinGap
import IGBlueprint.Lib.N80_3FinRgp

/-!
# Node 80.3 from the open parts

`n80_3_of_parts`: the exact text of 80.3 from the nodes 79.1, 80.1, 80.2 and the four open parts `EdgeStep`, `RibbonStep1`, `CollarStep`, `ClockStep`
(`RadialGapStep` is proved in `N80_3FinRgp`).
-/

set_option autoImplicit false
noncomputable section

open Set
open scoped ENNReal Classical

namespace IGBlueprint.Lib.N80_3Fin

open IGBlueprint

theorem n80_3_of_parts (h79 : Open79_1) (h801 : Open80_1) (h802 : Open80_2) (hE : EdgeStep) (hR : RibbonStep1) (hC : CollarStep) (hK : ClockStep)
    (p : PairParameters) (hp : p.good) (M : OuterObservation) (hM : M.good) (hm : M.matched p) :
    ∃ s₀, ∀ a b C : ℝ, s₀ ≤ a → a ≤ b → 0 ≤ C →
      ∃ ε > (0 : ℝ≥0∞), ∀ I : AnnularCut,
        I.marked → I.separated → I.outer = M → I.modulus ∈ Icc a b →
        |I.slope p| ≤ C → ε ≤ I.successProbability p :=
  n80_3_of h79 h801 h802 hE hR hC radialGap hK p hp M hM hm

example (h79 : Open79_1) (h801 : Open80_1) (h802 : Open80_2) (hE : EdgeStep) (hR : RibbonStep1) (hC : CollarStep) (hK : ClockStep) : Target :=
  n80_3_of_parts h79 h801 h802 hE hR hC hK

end IGBlueprint.Lib.N80_3Fin
