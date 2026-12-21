import IGBlueprint.S03
import IGBlueprint.Lib.N7_1
import IGBlueprint.Lib.N7_1Core
import IGBlueprint.Lib.N7_4Assembly

/-!
# Node 7.4, Root Interface (board draft): `n7_4_root`

Connects `IGBlueprint.Lib.N7_4.n7_4_of_exchange` directly to the published declared ancestors
`IGBlueprint.n3_2` (for `k < 4`) and `IGBlueprint.Lib.N7_1.n7_1_of` (for `k = 4`), taking the
exact universal frozen `n7_2` proposition (`N7_2At k`) and the single-pass exchange package
`UpPassExchange k` as explicit hypotheses (zero stronger open premises).

When `UpPassExchange k` is discharged from `n4_1`, `n4_5`, `n4_6`, `n4_7`, `n5_3`, `n7_2`, `n7_3`,
the exact `IGBlueprint.n7_4` body in `IGBlueprint/S07.lean` reduces to a one-line call to
`IGBlueprint.Lib.N7_4.n7_4_root`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint

/-- Exact root assembly for `IGBlueprint.n7_4` using published `IGBlueprint.n3_2` and `N7_1`,
exact frozen `n7_2` (`N7_2At k`), and `UpPassExchange k`. -/
theorem n7_4_root (k : ℝ) (p : Profile) (remWall : Side → Wall → Curve → Wall) (hk : ordinary k) (hp : p.valid) (he : p.endsOK)
    (h72 : N7_2At k) (hEx : UpPassExchange k remWall) :
    0 < p.mass k ∧ p.balanced k (p.ordinaryLaw k) ∧ p.stationary k (p.ordinaryLaw k) := by
  have h32 : ∀ (q l r : ℝ), flowing q → -2 < l → -2 < r → AdjacentReversal q l r :=
    fun q l r hq hl hr => (IGBlueprint.n3_2 q l r hq hl hr).1
  have h71 : ∀ l r : ℝ, -2 < l → -2 < r → AdjacentReversal 4 l r :=
    (IGBlueprint.Lib.N7_1.n7_1_of IGBlueprint.Lib.N7_1R.core_reversal_four).1
  exact n7_4_of_exchange hk hp he h72 hEx h32 h71

end IGBlueprint.Lib.N7_4
