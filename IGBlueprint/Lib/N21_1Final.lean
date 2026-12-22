import IGBlueprint.Lib.N21_1Parts
import IGBlueprint.Lib.N21_1KernelBorel
import IGBlueprint.Lib.N21_1MeanPath
import IGBlueprint.Lib.N21_1Survivor
import IGBlueprint.Lib.N21_1Sealed
import IGBlueprint.Lib.N21_1Shift
import IGBlueprint.Lib.N21_1RestartMean
import IGBlueprint.Lib.N21_1RestartCore

/-! # Node 21.1: the absolute radial field coupling, assembled from its seven facts -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Final

open IGBlueprint IGBlueprint.Lib

/-- Node 21.1, with the clauses for the kernels written out in `N21_1Parts.DiskKernelsBody`. -/
theorem n21_1 (q b C : ℝ) (hq : 0 < q) :
    (∀ a : CircleWord, a.ordered →
      let μ := b/Real.sqrt q
      a.boundary q C ∧ (∃! ν, RadialLaw q μ a ν) ∧
      RadialStrong q μ a ∧ RadialMarkov q μ a ∧
      ∀ᵐ r ∂radial q μ a, r.valid ∧ (r.life = 0 ↔ a.killed)) ∧
    ∃ L, N21_1Parts.DiskKernelsBody q b C L :=
  N21_1Parts.n21_1_of_parts q b C hq (N21_1KernelBorel.main q _ hq) (N21_1MeanPath.main q b C hq)
    (N21_1Survivor.main q b C hq) (N21_1Sealed.main q b C hq) N21_1Shift.main
    (N21_1RestartMean.main q b C hq) (N21_1RestartCore.main q b C hq)

end IGBlueprint.Lib.N21_1Final
