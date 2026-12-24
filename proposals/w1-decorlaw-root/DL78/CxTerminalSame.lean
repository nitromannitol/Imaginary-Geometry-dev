import IGBlueprint.S78AnnulusData

/-! Node 78.1: one terminal chamber. Words of `main` only. By w1.

Used with `TargetChange` in the terminal step of `flowPart_unique`. For a cut which is also `separated` and a held path
with a crossing, this is proved (`last_chamber` of node 78.2, `pocket_last`); here the cut is only marked and the held
path only ordered with some curve. -/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.E3
open IGBlueprint IGBlueprint.AnnularCut
attribute [-instance] IGBlueprint.curveTopology

/-- Two chambers at the outer edge of a marked cut, for one held path, have the same domain and the same entry. -/
theorem terminal_same (I : AnnularCut) (hI : I.marked) (A : Curve) (second : Bool)
    (hA : ∃ A' : Curve, I.ordered (if second then (A, A') else (A', A)))
    (D D' : Chamber) (hD : D ∈ I.disks A second) (hD' : D' ∈ I.disks A second)
    (e : (closure D.U ∩ I.oneEdge).Nonempty) (e' : (closure D'.U ∩ I.oneEdge).Nonempty) :
    D.U = D'.U ∧ D.enter = D'.enter := by
  sorry

end IGBlueprint.E3
