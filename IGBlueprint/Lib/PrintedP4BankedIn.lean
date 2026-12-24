import IGBlueprint.Lib.PrintedP4UnionLaw
import IGBlueprint.S43Landing
import IGBlueprint.S27Arrival
import IGBlueprint.GateLines
import IGBlueprint.Arrivals
import IGBlueprint.Lib.N62_8FinDefs

/-!
# Flow line heights on the side charts inside an open set
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical NNReal ENNReal
open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N27_3Fin IGBlueprint.Lib.N62_8Fin

namespace IGBlueprint.PrintedIV

/-- `Banked`, asked only of the side charts whose half disk lies in `V`. -/
def BankedIn (k : ℝ) {U : Window} (h : Fld U) (c : Passage) (V : Set ℂ) (τ : ℝ) : Prop :=
  ∀ σ r Φ L α ρ, SideChart c σ τ r Φ L α ρ → MapsTo Φ (halfDisk r) V →
    ∃ r' ∈ Ioc 0 r, ∀ x ∈ Ioo (-r') r', ∀ y ∈ Ioo (-r') r', x < y →
      boundaryValue (coordField (hCap r') Φ α (chi k) h) (Ioo (-r') r') (bankHeight k c σ L ρ x y)

end IGBlueprint.PrintedIV
