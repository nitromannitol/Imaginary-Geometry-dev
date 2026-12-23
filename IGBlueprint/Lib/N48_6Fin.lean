import IGBlueprint.Lib.N48_6FinWrd
import IGBlueprint.Lib.N48_6FinMsr
import IGBlueprint.Lib.N42_4Fin

/-!
# Node 48.6: inward concatenation over conical cells

`n48_6_low`: the clause `occupiedLow`, without open inputs. `n48_6_of_word`: the shared statement of node 48.6 from the shared statement of
node 42.4. `n48_6_of`: the shared statement from the shared statements of nodes 40.4 and 42.2. Node 46.1 is not used.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N48_6Fin

/-- **48.6, first clause.** Given the walls, the chords of the occupied cells are independent critical chords with one concatenation. -/
theorem n48_6_low {K : ℝ} {p : Seed} (hK : narrow K) (hp : p.sector K) : occupiedLow K p :=
  kerStep K p hK hp ((realStep K p hK hp).mono fun x hx => secStep K p x.rep hK hp hx) (measStep K p hK hp)

/-- **48.6 from 42.4.** -/
theorem n48_6_of_word (h42 : N42_4Fin.Stm42_4) : Stm48_6 :=
  n48_6_of_steps realStep secStep measStep kerStep wordStep h42

/-- **48.6. Inward concatenation over conical cells.** -/
theorem n48_6_of (h404 : N40_4Fin.Stm40_4) (h42 : N47_2Fin.Open42_2) : Stm48_6 :=
  n48_6_of_word (N42_4Fin.n42_4_of h404 h42)

end IGBlueprint.Lib.N48_6Fin
