import IGBlueprint.Lib.N9_1Fin
import IGBlueprint.Lib.N6_3Closed

/-! # Node 9.1, with node 6.3 proved -/

set_option autoImplicit false
noncomputable section
namespace IGBlueprint.Lib.N9_1Fin
open IGBlueprint

theorem n9_1 (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) : EndTrivial (p.reference k) :=
  n9_1_of N6_3Fin.Closed.n6_3 k p hk hp

end IGBlueprint.Lib.N9_1Fin
