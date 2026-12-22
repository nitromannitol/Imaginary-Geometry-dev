import IGBlueprint.S26CounterexampleData
import IGBlueprint.Capacity
import IGBlueprint.S25Germ

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- 26.4. The seed germ is trivial, hence adjoining it to the
geometric observation leaves the same mixture. -/
theorem n26_4 (k : ℝ) (hk : flowing k) :
    let p := Seed.flow k 0 0
    HiddenIndex p false ∧ selectZero p ∧
    TrivialAt (halfExit p) (germ (.proper dWin 0) (halfExit p) Prod.snd
      (fun _ => ()) (fun _ => punctured)) := by
  sorry

/-- 26.5. The signed zero force at six. No thin-set hypothesis. -/
theorem n26_5 :
    let p := Seed.counter 6 (-2*chi (dual 6)) 0
    p.ρ = 0 ∧ p.r = 2*lam 6 ∧ HiddenIndex p true := by
  sorry

end IGBlueprint
