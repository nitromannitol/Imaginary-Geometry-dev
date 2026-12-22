import IGBlueprint.Lib.Stm27_5
import IGBlueprint.Lib.N27_1StrictTop
import IGBlueprint.Lib.N27_5StrictTop
import IGBlueprint.Lib.N27_5Cnl
import IGBlueprint.Lib.N27_5Cpg
import IGBlueprint.Lib.N27_5Cht
import IGBlueprint.Lib.N27_5FinConI

/-!
# Node 27.5, without hypotheses

`shrinkingTrials`: the second clause of node 27.1.
`shortHelpers`: the first clause of node 27.3.
`conicPathG`: helpers of a conical arc, from the exits of a stopped ray (`exitHits`),
their transfer to every background (`conicHitsQ_of`) and the helpers of a family (`conicPathG_of`).
`n27_5`: the frozen statement.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N27_5Closed

open IGBlueprint IGBlueprint.Lib.N27_3Fin

theorem shrinkingTrials {k : ℝ} (hk : flowing k) : ShrinkingTrials k := (N27_1Final.n27_1 k hk).2

theorem shortHelpers {k : ℝ} (hk : flowing k) : ShortHelpers k :=
  (N27_3Final.n27_3_of (fun _ h => shrinkingTrials h) k hk).1

theorem conicPathG {k : ℝ} (hk : flowing k) : N27_5Fin.ConicPathG k :=
  N27_5Fin.conicPathG_of hk (shortHelpers hk)
    (N27_5Fin.conicHitsQ_of hk (N27_5Fin.exitHits hk (shortHelpers hk)))

/-- **Node 27.5.** -/
theorem n27_5 : IGBlueprint.Lib.Stm.n27_5 :=
  N27_5Final.n27_5_of (fun _ hk => shrinkingTrials hk) fun _ hk => N27_5Fin.conicPath_of (conicPathG hk)

end IGBlueprint.Lib.N27_5Closed
