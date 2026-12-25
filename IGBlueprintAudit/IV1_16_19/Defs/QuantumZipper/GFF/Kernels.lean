import IGBlueprintAudit.IV1_16_19.Defs.QuantumZipper.Common.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.MetricSpace.Bounded

/-! Copies from `ig/quantum_zipper/QuantumZipper/GFF/Kernels.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QuantumZipper

/-- The zero-boundary Green's function on `ℍ`, `G^{ℍ_0}(x,y) = log|x-ȳ| - log|x-y|`
(Sheffield (3.5)). -/
def greenH (x y : ℂ) : ℝ := Real.log ‖x - conj y‖ - Real.log ‖x - y‖

end QuantumZipper

end

end
