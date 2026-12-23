import IGBlueprint.Lib.N30_4FinDefs
import IGBlueprint.Lib.N30_3FinCoStep
import IGBlueprint.Lib.N30_3FinKAll
import IGBlueprint.Lib.N30_3FinGeo
import IGBlueprint.Lib.N30_3FinRi
import IGBlueprint.S30Marked

/-!
# Node 30.4: the posterior for rays from one seed

`compactStep`: the law at a compact record, without hypotheses. It does not use that the rays are
ordinary, so with the marked mean of node 30.2 it gives `ConicalLaw`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory

namespace IGBlueprint.Lib.N30_4Fin
open IGBlueprint

/-- **The law at a compact record.** -/
theorem compactStep : N30_3Fin.CompactStep :=
  N30_3FinCo.compact_step_of N30_3Fin.kernAll N30_3Fin.stage_geo N30_3Fin.plateRich N30_3Fin.plateTopo

variable {n m : ℕ}

/-- **The posterior of a geometric run of rays from one seed.** -/
theorem conicalLaw {d : Survey n} : ConicalLaw d m := by
  intro _ Ω _ P r hg hpos hrel
  obtain ⟨⟨M, hM⟩, -⟩ := IGBlueprint.n30_2 P r ⟨hg.1, Or.inl hg.2.1⟩ hg.2.2
  exact ⟨M, hM, compactStep P r hg.1 hg.2.1 hg.2.2 hpos hrel M hM⟩

end IGBlueprint.Lib.N30_4Fin
