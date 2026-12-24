import IGBlueprint.Lib.N72_3FinBan
import IGBlueprint.Lib.N72_3FinMet
import IGBlueprint.Lib.N72_3FinRec

/-!
# Node 72.3: current disk at the first increasing collision

`n72_3_of_steps`: the statement of the shared main from the first four clauses of 72.2 (`Used72_2`) and the open steps `OldStep` and `RootStep`.
`n72_3_of_72_2`: the same from the corrected 72.2, with `OldStep` in its parts (`DenseStep` is proved, `BandStep` is reduced to
the deterministic `LapStep`).
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N72_3Fin

/-- **72.3 from 72.2 (first four clauses), the past at the collision, and the band from the root.** -/
theorem n72_3_of_steps (h72 : Used72_2) (h1 : OldStep) (h2 : RootStep) : Statement :=
  statement_of_steps pairStep (soundStep_of h72) h1 h2 meetStep glueStep uniqStep (resumeStep_of h72) reflectStep

theorem used_of (h : N72_2Fin.Stm72_2) : Used72_2 := fun p hp hc => by
  obtain ⟨n, hn, -⟩ := N65_3Fin.exists_list
  exact (h p hp hc (fun _ => Set.univ) (fun _ _ => Filter.Eventually.of_forall fun _ => Set.mem_univ _) _ hn).mono
    fun x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1⟩

/-- **72.3 from the corrected 72.2 and three open steps.** -/
theorem n72_3_of_72_2 (h72 : N72_2Fin.Stm72_2) (h2 : LapStep) (h3 : NullStep) (h4 : RootStep) : Statement :=
  n72_3_of_steps (used_of h72) (oldStep_of (soundStep_of (used_of h72)) (denseStep_of h72 (used_of h72)) (bandStep_of (used_of h72) h2) h3) h4

end IGBlueprint.Lib.N72_3Fin
