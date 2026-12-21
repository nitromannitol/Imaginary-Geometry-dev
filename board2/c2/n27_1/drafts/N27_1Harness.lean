import IGBlueprint.Lib.N27_1Hyp

/-! Node 27.1, statement-match harness for ROOT-PATCH.md (board probe; not for installation).
The premise lambdas of the root patch have exactly the types `H22`…`H26` built from the frozen
originals, and `Goal k` is the verbatim text of the frozen `n27_1` conclusion. The standalone
probe `probes/H_N27_1.lean` checks that verbatim text against `IGBlueprint.S27Arrival.n27_1`. -/

set_option autoImplicit false

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib

example : H22 := fun p U m hp hU => IGBlueprint.n22_1 p U m hp hU
example : H23 := fun p hp hq => IGBlueprint.n23_1 p hp hq
example : H24 := fun c k m hk hc hm => IGBlueprint.n24_3 c k m hk hc hm
example : H25 := fun k hk => IGBlueprint.n25_6 k hk
example : H26 := fun k hk U m hu => IGBlueprint.n26_1 k hk U m hu
example (k : ℝ) : Goal k =
    ((∀ (e : Side) (J : Set ℝ), IsOpen J → 0 ∈ J → WallTrial k e J) ∧ ShrinkingTrials k) := rfl

end IGBlueprint.Lib.N27_1
