import IGBlueprint.Lib.N62_8FinDetCut
import IGBlueprint.Lib.N62_8FinDetMid

/-!
# Node 62.8: `MergeStepE`

The boundary graph at the contact is the restarted stage: `cutStep`, `germStep` and `followStep` in the assembly of
`N62_8FinDetSplit`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N62_8Fin

/-- **Step 6: the boundary graph at the contact is the restarted stage.** -/
theorem mergeStepE {k : ℝ} (hk : flowing k) : MergeStepE k :=
  mergeStepE_of_pieces cutStep (germStep hk) followStep

end IGBlueprint.Lib.N62_8Fin
