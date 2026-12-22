import IGBlueprint.Lib.N7_3FinBuf

/-!
# Node 7.3

IG II, the two passes of the update. `n7_3_of` has the exact frozen statement of node 7.3 and no
open input.

* `N7_3FinRuns`, `N7_3FinArc`, `N7_3FinArcW`: the deterministic analysis of a pass whose stages fit;
* `N7_3FinLaws`, `N7_3FinInd`, `N7_3FinFibL`, `N7_3FinOut`: the pass with random data is regular and
  fresh;
* `N7_3FinTurn`, `N7_3FinTurnB`, `N7_3FinTwo`: the turned field and the second pass;
* `N7_3FinBuf`: the walks beside a middle chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped Classical

namespace IGBlueprint.Lib.N7_3Fin

open IGBlueprint

/-- **Node 7.3.** -/
theorem n7_3_of (k : ℝ) (s : Side) (u : Wall) (hk : ordinary k) (hu : u.valid) :
    let P := (passWord k s u).field k
    let A := upPass k s u
    Sampler sampleStage ∧ IsProbabilityMeasure P ∧
    (∀ᵐ h ∂P, (A h).good ∧ (A h).down.good ∧
      (∀ x : ℝ, 0 ≤ x → (A h).down.remaining.val x = 0)) ∧
    Pass.fresh P k (fun _ => ()) A ∧
    Pass.fresh P k (fun h => (A h).endHistory) (fun h => (A h).down) ∧
    ∀ M, Middle M →
      IsProbabilityMeasure (bufferedWalks k s u M) ∧
      (∀ᵐ W ∂bufferedWalks k s u M, SafeWalks s M W) :=
  ⟨N42_1Fin.sampler, N7_1F.isProb_word k _, two_good hk hu, fresh_up hk hu, fresh_down hk hu,
    fun _ hM => buffered hk hu hM⟩

end IGBlueprint.Lib.N7_3Fin
