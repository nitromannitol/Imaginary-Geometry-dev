import IGBlueprint.CommonGate

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- A prescribed marked ordinary traversal, possibly at a conic
source. For a regular seed use Seed.flow k 0 0. -/
def OnSheet {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (k : ℝ)
    (b : Background) (p : Seed) (θ : ℝ) (h : Ω → Fld b.U) (γ : Ω → Ray)
    (O : Window) (l : Sheet) :=
  p.good ∧ p.q = k ∧ b.fits p ∧ HasLawOn P h b.law ∧ RaySample b p P l.z θ h γ ∧
    O ≤ b.U ∧ l.«over» O

end IGBlueprint
