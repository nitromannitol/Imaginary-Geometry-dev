import IGBlueprint.Lib.Stm27_1
import IGBlueprint.Lib.N27_1FinDsG
import IGBlueprint.Lib.N27_1FinRdF
import IGBlueprint.Lib.N27_1Q10

/-!
# Node 27.1: the assembly

`n27_1_of`: the frozen statement of node 27.1 from the trials at a constant time for the zero boundary field of a disc
(`FixedDisc`). The first clause is `N27_1Fin.wallTrial`; for the second one the trials pass from discs to all
backgrounds (`N27_1Q10.fixed_of_disc`) and from constant times to all recovered times (`N27_1Q1.of_fixed`).
`n27_1`: the same without hypotheses, by `N27_1Fin.fixedDisc`.
-/

set_option autoImplicit false
noncomputable section

namespace IGBlueprint.Lib.N27_1Final

open IGBlueprint

/-- The second clause of node 27.1 from the trials in a disc. -/
theorem shrinking_of {k : ℝ} (hk : flowing k) (h : N27_1Fin.FixedDisc k) : ShrinkingTrials k :=
  N27_1Q1.of_fixed hk (N27_1Q10.fixed_of_disc hk h)

/-- **Node 27.1** from the trials in a disc. -/
theorem n27_1_of (h : ∀ k, flowing k → N27_1Fin.FixedDisc k) : IGBlueprint.Lib.Stm.n27_1 :=
  fun k hk => ⟨fun e _ hJ h0 => N27_1Fin.wallTrial hk e hJ h0, shrinking_of hk (h k hk)⟩

/-- **Node 27.1**, without hypotheses. -/
theorem n27_1 : IGBlueprint.Lib.Stm.n27_1 := n27_1_of fun _ hk => N27_1Fin.fixedDisc hk

end IGBlueprint.Lib.N27_1Final
