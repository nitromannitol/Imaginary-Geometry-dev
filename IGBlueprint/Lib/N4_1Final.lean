import IGBlueprint.Lib.N4_1Parts
import IGBlueprint.Lib.N4_1Chain
import IGBlueprint.Lib.N4_1Adapt
import IGBlueprint.Lib.N4_1Image
import IGBlueprint.Lib.N4_1Kernel
import IGBlueprint.Lib.N4_1Diff
import IGBlueprint.Lib.N4_1Gap
import IGBlueprint.Lib.N4_1Field

/-! # Node 4.1: local comparison of coupled paths, assembled from its seven facts -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N4_1Final

open IGBlueprint IGBlueprint.Lib

/-- Node 4.1. -/
theorem n4_1 (q : ℝ) (hq : 0 < q) :
    (∀ (N : Nest) (A B : Launch), N.valid → A.valid N → B.valid N → A.matchesOn N q B →
      Equivalent (A.experiment N q) (B.experiment N q) ∧
      ∃ G, Measurable G ∧ A.agreement N q G ∧ B.agreement N q G) ∧
    (∀ (C : Corridor) (V : Window) (w : Word) (m : ℂ → ℝ), C.fits V →
      w.ordered → Harmonic (points V) m → C.matched q w m → C.comparison V q w m) :=
  N4_1Parts.n4_1_of_parts N4_1Chain.main N4_1Adapt.main N4_1Image.main N4_1Kernel.main
    N4_1Diff.main N4_1Gap.main N4_1Field.main q hq

end IGBlueprint.Lib.N4_1Final
