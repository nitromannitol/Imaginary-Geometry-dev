import IGBlueprint.HighCodes

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def ArmInput.exchangesCode (a : ArmInput) (s : Side) :=
  let b := a.reversed
  let r := b.arm s.opp
  let c := a.arm s
  (a.initial s).map exchange = b.initial s.opp ∧
    c.path.map exchange = r.path ∧ c.restart.isSome = r.restart.isSome ∧
    c.gap+r.gap = -crit a.K*lam a.K ∧ c.finalGap+r.finalGap = -crit a.K*lam a.K

def Curve.meetsLikeTree (a b : Curve) (s : Side) :=
  ∀ t ∈ unitInterval, ∀ u ∈ unitInterval, a.run t = b.run u →
    (a.run t ∈ half → a.part t 1 = b.part u 1) ∧
    (a.run t ∈ s.opp.physicalRay →
      ∃ r ∈ Ico 0 t, ∃ v ∈ Ico 0 u, a.run r ∈ half ∧ a.part r 1 = b.part v 1)

end IGBlueprint
