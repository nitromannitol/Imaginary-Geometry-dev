import IGBlueprint.S03
import IGBlueprint.Lib.N7_1
import IGBlueprint.Lib.N7_1Core
import IGBlueprint.Lib.N7_4AmbientCoupling

/-!
# Node 7.4, Root Interface (board draft): `n7_4_root`

Connects `IGBlueprint.Lib.N7_4.n7_4_of_exchange` and `IGBlueprint.Lib.N7_4.upPassExchange_of_n7_2_n7_3`
directly to the published declared ancestors `IGBlueprint.n3_2` (for `k < 4`) and
`IGBlueprint.Lib.N7_1.n7_1_of` (for `k = 4`), taking ONLY the exact universal frozen statements of
`n7_2` (`N7_2At k`) and `n7_3` (`N7_3At k`) as explicit premises (ZERO extra assumptions, ZERO `sorry`).

The exact `IGBlueprint.n7_4` body in `IGBlueprint/S07.lean` reduces to a one-line call:
```lean
exact IGBlueprint.Lib.N7_4.n7_4_root k p hk hp he
  (fun q hq => n7_2 k q hk hq) (fun s u hu => n7_3 k s u hk hu)
```
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N7_4

open IGBlueprint

/-- Exact root assembly for `IGBlueprint.n7_4` using published `IGBlueprint.n3_2` and `N7_1`
plus ONLY exact frozen `n7_2` (`N7_2At k`) and `n7_3` (`N7_3At k`). -/
theorem n7_4_root (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) (he : p.endsOK)
    (h72 : N7_2At k) (h73 : N7_3At k) :
    0 < p.mass k ∧ p.balanced k (p.ordinaryLaw k) ∧ p.stationary k (p.ordinaryLaw k) := by
  have h32 : ∀ (q l r : ℝ), flowing q → -2 < l → -2 < r → AdjacentReversal q l r :=
    fun q l r hq hl hr => (IGBlueprint.n3_2 q l r hq hl hr).1
  have h71 : ∀ l r : ℝ, -2 < l → -2 < r → AdjacentReversal 4 l r :=
    (IGBlueprint.Lib.N7_1.n7_1_of IGBlueprint.Lib.N7_1R.core_reversal_four).1
  exact n7_4_of_exchange hk hp he h72 (upPassExchange_of_n7_2_n7_3 hk h72 h73) h32 h71

end IGBlueprint.Lib.N7_4
