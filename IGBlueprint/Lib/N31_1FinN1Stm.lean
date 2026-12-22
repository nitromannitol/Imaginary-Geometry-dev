import IGBlueprint.Arrivals
import IGBlueprint.Lib.N27_1FinLan
import IGBlueprint.Lib.N28_2FinFine
import IGBlueprint.Lib.N28_2FinFam

/-!
# Node 31.1, piece N1: the statement

`WallTrialOff`: the trial of node 27.1 (`WallTrial`) with a landing point outside a given Lebesgue null set `N`. The
chance `p` depends on `k`, on the side and on the window `J`, but not on `N`.

`WallTrialSet`: the same event as a set `S` of fine rays with an analytic set of codes. This is the form which
`N27_1Q11.exists_reader` reads in a chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace IGBlueprint.Lib.N31_1FinN1

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N27_1Fin (Lands)
open IGBlueprint.Lib.N28_2Fin (encR Fine)

/-- **The wall trial off a null set.** -/
def WallTrialOff (k : ℝ) (e : Side) (J : Set ℝ) : Prop :=
  let z := Complex.I
  let V := around hWin z
  let m := e.sign * lam k
  ∃ p : ℝ≥0∞, 0 < p ∧ ∀ N : Set ℝ, volume N = 0 →
    ∃ B : Set (MaxPair V), MeasurableSet B ∧ p ≤ maximal (.flow k 0 0) V (fun _ => m) B ∧
      B ⊆ {y |
        let b := Passage.ray hWin z y.1 k 0
        (Ray.rangeAt hWin z y.1 ⊆ Metric.ball 0 2) ∧
        (∃ s, Ray.fresh hWin z y.1 s) ∧
        ∃ x ∈ J \ N, |x| < 2 ∧ Ray.lands hWin z y.1 (realPt x) ∧ b.wallGap k x m e 0}

/-- **The same as a set of rays**, ready for `N27_1Q11.exists_reader`. -/
def WallTrialSet (k : ℝ) (e : Side) (J : Set ℝ) : Prop :=
  ∃ p : ℝ≥0∞, 0 < p ∧ ∀ N : Set ℝ, volume N = 0 →
    ∃ S : Set Ray, AnalyticSet (encR '' S) ∧
      (∀ g ∈ S, Fine (around hWin Complex.I) g ∧ Lands k e (J \ N) g) ∧
      p ≤ maximal (.flow k 0 0) (around hWin Complex.I) (fun _ => e.sign * lam k) {x | x.1 ∈ S}

end IGBlueprint.Lib.N31_1FinN1
