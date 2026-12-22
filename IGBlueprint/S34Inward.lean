import IGBlueprint.S34InwardData
import IGBlueprint.Inward
import IGBlueprint.S33Visits
import IGBlueprint.Lib.N34_2_Restart
import IGBlueprint.Lib.N34_2_Fibers
import IGBlueprint.Lib.N34_2_Ray
import IGBlueprint.Lib.N34_2_Joint
import IGBlueprint.Lib.N34_2_Inverse

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
variable {p : Seed} {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]

namespace InwardSurvey
variable (d : InwardSurvey p Ω Y)

end InwardSurvey

/-- 34.2. Here K = p.q, A = p.a, r = (ρ+2)λ' = p.r. The
extra P in the disk constant is lost in the exterior pullback. -/
theorem n34_2 (P : Measure Ω) (hp : p.good) (hK : 4 < p.q) (hr : p.P/2 ≤ p.r)
    (d : InwardSurvey p Ω Y) (hd : d.valid P) (ht : d.tests P) :
    d.restarts P ∧ ∃ X : Ω → PlaneRay,
      HasLawOn P (fun x => (X x, invertedField p (d.h x))) (entrance p) ∧
      ∀ᵐ x ∂P, (d.e x).inverts (X x) := by
  have hR : d.restarts P := by
    refine Lib.N34_2.restart_of_fibers hp hK hr P d hd ht fun j L => ?_
    intro _ hL
    exact Lib.N34_2.Fibers hp hK hr P d hd ht j L hL
  obtain ⟨X, hX, ha⟩ := Lib.N34_2.Ray hp hK hr P d hd hR
  refine ⟨hR, X, Lib.N34_2.Joint hp hK hr P d hd hR X hX ha, ?_⟩
  filter_upwards [hd.2.1, ha] with x he h
  exact Lib.N34_2.Inverse (d.e x) he.1 (X x) h.1 h.2

end IGBlueprint
