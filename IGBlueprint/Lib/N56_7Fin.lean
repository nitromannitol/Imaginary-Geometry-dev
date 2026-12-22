import IGBlueprint.Lib.N56_7FinDefs

set_option autoImplicit false
noncomputable section

/-! # Node 56.7: positive probability of no original double -/

namespace IGBlueprint.Lib.N56_7Fin

open IGBlueprint IGBlueprint.Lib

theorem stepPair : StepPair := fun _ _ h => pair_none h

theorem stepOnce : StepOnce := fun _ _ μ w _ hv hq hρ hp => once_sided hv hq hρ hp μ w

theorem stepEarly : StepEarly := fun _ _ _ _ _ hv hq hρ hr => pos_earlyOnly hq hρ hr hv

/-- **Node 56.7.** With positive probability the path visits no boundary point of the disk twice, apart from
its start. -/
theorem n56_7 (q ρ μ w v : ℝ) (hv : sidedStart v)
    (hq : (flowing q ∧ -2 < ρ) ∨ (narrow q ∧ crit q < ρ)) :
    0 < OneRadial q ρ μ w v {a | a.circleBound 1} :=
  assembly stepPair stepOnce stepEarly q ρ μ w v hv hq

end IGBlueprint.Lib.N56_7Fin
