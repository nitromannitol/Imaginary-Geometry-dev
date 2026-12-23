import IGBlueprint.Lib.N37_3Given
import IGBlueprint.Lib.N15_3G1Cut

/-!
# The words of `KernelMean.lean` (node 78.1, sub-part E0)

`nearTrace`, `ThinTrace` and `OffMean`, with the names, the name space and the words of the file
`78.1/KernelMean.lean` of the open pieces, unchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- The points of `K` within distance `ε` of the trace. -/
def nearTrace (K : Set ℂ) (c : Curve) (ε : ℝ) : Set ℂ :=
  {z ∈ K | ∃ y : ℂ, pt y ∈ c.trace ∧ dist z y ≤ ε}

/-- Almost surely the neighbourhoods of the trace have area at most a power of their width, on compact sets. -/
def ThinTrace (ν : Measure Curve) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ points hWin → ∀ᵐ c ∂ν, ∃ α C : ℝ, 0 < α ∧
    ∀ ε ∈ Ioc (0 : ℝ) 1, volume (nearTrace K c ε) ≤ ENNReal.ofReal (C * ε ^ α)

/-- `M c` is harmonic off the trace of `c` and represents the conditional mean of the field on the tests
which do not meet the trace. -/
def OffMean (μ : Measure (Curve × HField)) [IsFiniteMeasure μ] (M : Curve → ℂ → ℝ) : Prop :=
  Measurable (fun p : Curve × ℂ => M p.1 p.2) ∧
  (∀ᵐ c ∂μ.map Prod.fst, Harmonic (points hWin \ pt ⁻¹' c.trace) (M c)) ∧
  ∀ φ : Test hWin, ∀ᵐ c ∂μ.map Prod.fst, tsupport φ ⊆ points hWin \ pt ⁻¹' c.trace →
    ∫ u, u φ ∂μ.condKernel c = ∫ z, M c z * φ z

end IGBlueprint.E3
