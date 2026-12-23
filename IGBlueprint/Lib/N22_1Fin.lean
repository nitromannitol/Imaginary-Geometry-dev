import IGBlueprint.Lib.N22_1FinTop
import IGBlueprint.Lib.N22_1Chg
import IGBlueprint.Lib.N22_1Lev
import IGBlueprint.Lib.N22_1Uni
import IGBlueprint.Lib.N22_1Zer

/-!
# Node 22.1

`uniqueExit`: the exit law is unique. `n22_1_of`: node 22.1, without hypotheses on other nodes.
`exit_transfer`, `exit_tilt`: comparison of the proper exit pair with the plane pair.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint

/-- The four facts about couplings of a stopped ray with the flat field. -/
theorem coupled {p : Seed} {U V : Window} (hp : p.good) (hV : exitWindow V U) : Coupled p V :=
  ⟨fun hρ _ _ h => N22_1Chg.passive_of_char hp hρ hV.1 hV.2.2.1 h,
    N22_1Lev.noise_of_char hp hV.1 hV.2.2.1,
    fun _ _ _ _ h h' _ _ hN e => N22_1Uni.lift_unique hp hV.1 hV.2.2.1 h h' hN e,
    fun hρ _ _ _ h1 h2 h3 h4 => N22_1Zer.passive_zero hp hρ hV.1 hV.2.2.1 h1 h2 h3 h4⟩

/-- **Uniqueness of the exit law.** -/
theorem uniqueExit (p : Seed) (hp : p.good) (U : Window) (m : ℂ → ℝ) (hU : properData U m)
    (V : Window) (hV : exitWindow V U) : UniqueExit p U m V :=
  uniqueExit_of_coupled hp hU hV (coupled hp hV)

/-- **Node 22.1.** -/
theorem n22_1_of : type_of% @IGBlueprint.n22_1 :=
  n22_1_of_coupled fun _ _ _ hp hV => coupled hp hV

/-- The pair of local field and stopped path is absolutely continuous with respect to the plane. -/
theorem exit_transfer : ∀ (p : Seed) (U : Window) (m : ℂ → ℝ), p.good → p.q < 4 → properData U m →
    ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O →
      (exitJoint p m V U).map (fun x : ExitPair U =>
          (reduceField p.r (restrictField O x.2), x.1.exitPath V)) ≪
        (entrance p).map (fun x : PlanePair p => (x.2.part O, x.1.exitPath V)) :=
  exit_transfer_of_coupled fun _ _ _ hp hV => coupled hp hV

/-- The stopped tip is absolutely continuous with respect to the plane. -/
theorem exit_tilt : ∀ (p : Seed) (U V : Window) (m : ℂ → ℝ), p.good → p.q < 4 → properData U m →
    exitWindow V U →
      (exitJoint p m V U).map (fun x => x.1.η) ≪ p.rayLaw.map fun e => (e.exitRay V).η :=
  exit_tilt_of_coupled fun _ _ _ hp hV => coupled hp hV

end IGBlueprint.Lib.N22_1Fin
