import IGBlueprint.Lib.N9_4FinBij
import IGBlueprint.Lib.N9_4FinCrit
import IGBlueprint.Lib.N6_5Closed

/-!
# Node 9.4: reversal and the limiting conditioning for finite profiles

`n9_4_of`: the statement of node 9.4 from the frozen statement of node 7.4, its only hypothesis. All other
inputs (3.2, 6.5, 7.1, 7.2, 7.3, 8.1, 8.2, 8.4, 9.3) are used as proved theorems.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N9_4Fin

open IGBlueprint

/-- **Node 9.4**, from the statement of node 7.4. -/
theorem n9_4_of
    (h7_4 : ∀ (k : ℝ) (p : Profile), ordinary k → p.valid → p.endsOK →
      0 < p.mass k ∧ p.balanced k (p.ordinaryLaw k) ∧ p.stationary k (p.ordinaryLaw k))
    (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) (hb : p.one = none) :
    p.finiteTilt k ∧ p.stationary k (p.Q k) ∧
    p.ordinaryCriterion k ∧ p.transports k ∧
    BijOn reverseLaw {μ | p.stationary k μ} {ν | p.turned.stationary k ν} ∧
    p.limitOrdinary k := by
  have h65 : H65 := N6_5Fin.Closed.n6_5
  have O := ok h7_4 hk (hTop hk) hp hb
  exact ⟨tilt hk hp O.fin, O.stat, crit h7_4 hk hp hb, transports_of h65 hk hp (Q_mid hk hp hb O.fin),
    bij_rev h7_4 h65 hk hp hb, limit_of h7_4 hk hp hb⟩

end IGBlueprint.Lib.N9_4Fin
