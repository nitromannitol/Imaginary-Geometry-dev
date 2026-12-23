import IGBlueprint.Lib.N7_4FinZSD

/-!
# Node 7.4: the assembly

`n7_4_of`: the frozen statement of node 7.4 from the pair laws (`HasPair`): two lines of one word have a joint law.
Walls without zero steps are treated by `core_nz`, all walls by `core_of_nz`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N7_4Final

open IGBlueprint

/-- **Node 7.4** from the pair laws. -/
theorem n7_4_of (hPL : ∀ k, ordinary k → ∀ s, N7_4Fin.HasPair k s) : type_of% @IGBlueprint.n7_4 :=
  fun k _ hk hp he => N7_4Fin.fin_of hk hp he
    (N7_4Fin.core_of_nz hk (fun _ h1 h2 h3 => N7_4Fin.core_nz hk (hPL k hk) h1 h2 h3) hp he)

end IGBlueprint.Lib.N7_4Final
