import IGBlueprint.Lib.PrintedP4Shared
import IGBlueprint.RegularStarts

/-!
Theorem 1.9 of Imaginary Geometry IV: the line started off the singularity retraces no stretch of its
own past. Statement.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.PrintedIV

/-- The line of the singular field started at `exp u`, a point off the singularity, retraces no
stretch of its past. -/
def OffGraphNoRetraceStmt : Prop :=
  ∀ (b : Background) (p : Seed) (u : ℂ) (v : ℝ), p.good → p.q < 4 → b.fits p → (0 : ℂ) ∈ points b.U →
    Complex.exp u ∈ points b.U → ∀ᵐ h ∂b.law, NoRetrace (offGraph b p u v h).passage

end IGBlueprint.PrintedIV
