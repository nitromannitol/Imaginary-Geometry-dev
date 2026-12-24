import IGBlueprint.S29Off
import IGBlueprint.S29PhaseData
import IGBlueprint.CompactExits

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- Values on the path, for the field with the singularity removed: the ordinary
flow line values of the centred ray `e`, minus the insertion on the sheet, minus
the angle height `v`, plus the unknown constant `c`. -/
def offValues (e : PlaneRay) (k t : ℝ) (w : ℂ) (ins : ℂ → ℝ) (v c : ℝ) : ℂ → ℝ :=
  fun z => e.mean (Seed.flow k 0 0) t (z - w) - ins z - v + c

/-- `M` has data `m` at the outer boundary and `g` on the compact set `K`;
`g` is only used in `W`. Same formula as `PlaneRay.grounded`. -/
def offGrounded {U : Window} (m g : ℂ → ℝ) (K W : Set ℂ) (M : Fld U) : Prop :=
  let A := points U \ K
  ∀ ψ, plateau K U ψ 1 → tsupport ψ ⊆ W →
    ∀ φ : Test U, tsupport φ ⊆ A →
      M φ = against (fun z => m z + ψ z * (g z - m z)) φ +
        greenCov A (Kᶜ.indicator (fun z => -negLap (fun y => ψ y * (g y - m y)) z)) φ

end IGBlueprint
