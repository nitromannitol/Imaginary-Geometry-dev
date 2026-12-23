import IGBlueprint.Lib.N56_5FinAsm
import IGBlueprint.Lib.N56_5FinFst
import IGBlueprint.Lib.N46_3FinDefs
import IGBlueprint.Lib.N53_4FinDefs

/-!
# Node 56.5: signed determination and counterflow spectra

`n56_5_of`: the frozen statement from two clauses, the first of 46.3 (`8 ≤ K`) and the second of 53.4 (`4 < K < 8`): the strip path is the inward graph.
`n56_5_of_nodes`: the same from the texts of 46.3 and 53.4 on the shared main.
-/

set_option autoImplicit false

namespace IGBlueprint.Lib.N56_5Fin

open IGBlueprint IGBlueprint.Lib

/-- **Node 56.5**, from the first clause of 46.3 and the second clause of 53.4. -/
theorem n56_5_of (h46 : ∀ (K : ℝ) (p : Seed), 8 ≤ K → p.sector K → inwardGraph K p (highStrip K p))
    (h53 : ∀ (K : ℝ) (p : Seed), narrow K → p.sector K → inwardGraph K p (lowStrip K p)) : Shared56_5 :=
  n56_5_of_steps sourceStep graphStep spectrumStep firstStep singleStep h46 h53

/-- **Node 56.5**, from the texts of 46.3 and 53.4. -/
theorem n56_5_of_nodes (h46 : N46_3Fin.Stm46_3) (h53 : N53_4Fin.Shared53_4) : Shared56_5 :=
  n56_5_of (fun K p hK hp => (h46 K p hK hp).1) fun K p hK hp => (h53 K p hK hp).2.1

end IGBlueprint.Lib.N56_5Fin
