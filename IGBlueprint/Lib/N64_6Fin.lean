import IGBlueprint.Lib.N64_6FinIng
import IGBlueprint.Lib.N64_6FinCel
import IGBlueprint.Lib.N64_6FinKnd
import IGBlueprint.Lib.N64_6FinBir
import IGBlueprint.Lib.N64_4Fin
import IGBlueprint.Lib.N64_5Fin

/-!
# Node 64.6: the unique joining disk

`n64_6_of`: the statement (`N64_6Fin.Statement`), from 35.3, 47.2, 57.2 and 63.7, each.
64.4 and 64.5 are used through their proofs from these inputs (`N64_4Fin.n64_4_of`, `N64_5Fin.n64_5_of`), 60.4 and 61.2 through `n60_4_of`, `n61_2_of`.
63.7 enters only because the foot of the matching bank avoids null sets (`N64_4Fin.nullStep`) and through 64.4.
`n64_6_of_64_5`: the same with 64.5 as a hypothesis of its own.
-/

set_option autoImplicit false

open MeasureTheory

namespace IGBlueprint.Lib.N64_6Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 64.6** with 64.5 as a hypothesis. -/
theorem n64_6_of_64_5 (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h57 : N57_2Fin.Statement) (h63 : N63_7Fin.Goal) (h645 : Open64_5) : Statement :=
  statement_of_steps gapStep kindStep offStep oldGraphStep (fun h57 K w u hK hw hu => innerGraphStep h35 h57 K w u hK hw hu)
    (fun h35 h47 _ _ _ _ _ hK hw hu => birth_ae h35 h47 h645 hK hw hu) footStep h35 h47 h57 (N60_4Fin.n60_4_of h35 h47 N59_1Fin.n59_1)
    (N61_2Fin.n61_2_of h35) h645 (N64_4Fin.nullStep h35 (N64_4Fin.rootLift_of h57) h63)

/-- **Node 64.6, the unique joining disk**,, from 35.3, 47.2, 57.2 and 63.7. -/
theorem n64_6_of (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h57 : N57_2Fin.Statement) (h63 : N63_7Fin.Goal) :
    ∀ (K : ℝ) (w : Word) (u : ℂ) (_hK : narrow K) (_hw : w.branching K) (_hu : u ∈ H), ∀ᵐ g ∂w.field K, oneJoin (fusedAt K w g u) :=
  n64_6_of_64_5 h35 h47 h57 h63 (N64_5Fin.n64_5_of h35 h47 h57 (N64_4Fin.n64_4_of h35 h57 h63))

example (h35 : Open35_3) (h47 : N47_2Fin.Statement) (h57 : N57_2Fin.Statement) (h63 : N63_7Fin.Goal) : Statement := n64_6_of h35 h47 h57 h63

end IGBlueprint.Lib.N64_6Fin
