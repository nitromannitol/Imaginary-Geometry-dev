import IGBlueprint.Lib.N6_3Open
import IGBlueprint.S03

/-!
# Node 6.3: the terminal identification of every adjacent word, from the statement of 3.2
-/

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N6_3

open IGBlueprint IGBlueprint.Lib.StageMarkov

/-- **The terminal identification of every adjacent word**, from the frozen 3.2. -/
theorem termIdent_adjacent {k a b : ℝ} (hk : flowing k) (ha : -2 < a) (hb : -2 < b) :
    TermIdent k (Word.adjacent a b) :=
  termIdent_adj (n3_2 k a b hk ha hb)

end IGBlueprint.Lib.N6_3
