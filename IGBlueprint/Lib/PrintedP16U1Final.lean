import IGBlueprint.Lib.PrintedP16U1Reduce
import IGBlueprint.Lib.PrintedP16U1MarkOf

set_option autoImplicit false
noncomputable section

open MeasureTheory

/-! # Uniqueness from the curve alone, up to the mark leaving the tip -/

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib

/-- Before each time the mark has been off the tip. -/
def OffTip : Prop :=
  ∀ p : Seed, p.good → p.ρ ≠ 0 → ∀ J : Measure (PlanePair p), CurvePrescription p J →
    ∀ t : ℝ, ∀ᵐ x ∂J, ∃ v ≤ t, cis (x.1.X v) ≠ 1

theorem markRead_of_offTip (h : OffTip) : MarkRead := fun p hp hρ J hJ t => by
  have := hJ.1
  exact mark_of_cis (N21_2.seed_r_pos hp) hJ.2.2.1 (fun s => cisX_read hp hρ hJ s)
    (h p hp hρ J hJ) t

theorem curveUnique_of_offTip (h : OffTip) : CurveUnique :=
  curveUnique_of_mark (markRead_of_offTip h)

end IGBlueprint.PrintedIV
