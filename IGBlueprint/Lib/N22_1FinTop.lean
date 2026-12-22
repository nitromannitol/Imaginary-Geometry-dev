import IGBlueprint.S22Data
import IGBlueprint.Lib.N22_1FinExistsExit
import IGBlueprint.Lib.N22_1FinGraph
import IGBlueprint.Lib.N22_1Local
import IGBlueprint.Lib.N22_1FinUniqOf

/-!
# Node 22.1 from the four facts about couplings

`Coupled p V`: the four facts about couplings of a stopped ray with the flat field. They give the
uniqueness of the exit law, node 22.1 and the two comparisons with the plane pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint

/-- the four facts about couplings -/
def Coupled (p : Seed) (V : Window) : Prop :=
  PassiveCharged p V ∧ NoiseChar p V ∧ LiftUnique p V ∧ PassiveZero p V

theorem uniqueExit_of_coupled {p : Seed} {U V : Window} {m : ℂ → ℝ} (hp : p.good)
    (hU : properData U m) (hV : exitWindow V U) (h : Coupled p V) : UniqueExit p U m V :=
  uniqueExit_of hp hU hV h.1 h.2.1 h.2.2.1 h.2.2.2

theorem n22_1_of_coupled (H : ∀ (p : Seed) (U V : Window), p.good → exitWindow V U → Coupled p V) :
    type_of% @IGBlueprint.n22_1 := by
  intro p U m hp hU
  have hQ : ∀ V, exitWindow V U → UniqueExit p U m V := fun V hV =>
    uniqueExit_of_coupled hp hU hV (H p U V hp hV)
  exact n22_1_of_core hU
    (fun V O hV hO hVO => existsExit p hp U m hU V O hV hO hVO) hQ
    fun V O hV hO hVO => graphExit_of_plane hp (entrance_fst hp) hV hO
      (existsExit p hp U m hU V O hV hO hVO) (hQ V hV) (N22_1Local.planeLocal p hp U V O hV hO hVO)

theorem exit_transfer_of_coupled
    (H : ∀ (p : Seed) (U V : Window), p.good → exitWindow V U → Coupled p V) :
    ∀ (p : Seed) (U : Window) (m : ℂ → ℝ), p.good → p.q < 4 → properData U m →
      ∀ V O, exitWindow V U → exitWindow O U → insideCompactly V O →
        (exitJoint p m V U).map (fun x : ExitPair U =>
            (reduceField p.r (restrictField O x.2), x.1.exitPath V)) ≪
          (entrance p).map (fun x : PlanePair p => (x.2.part O, x.1.exitPath V)) :=
  fun p U m hp _ hU V O hV hO hVO => exit_transfer_of_core hp (entrance_fst hp) hV hO
    (existsExit p hp U m hU V O hV hO hVO) (uniqueExit_of_coupled hp hU hV (H p U V hp hV))

theorem exit_tilt_of_coupled
    (H : ∀ (p : Seed) (U V : Window), p.good → exitWindow V U → Coupled p V) :
    ∀ (p : Seed) (U V : Window) (m : ℂ → ℝ), p.good → p.q < 4 → properData U m → exitWindow V U →
      (exitJoint p m V U).map (fun x => x.1.η) ≪ p.rayLaw.map fun e => (e.exitRay V).η :=
  fun p U V m hp _ hU hV => by
    obtain ⟨O, hO, hVO⟩ := exists_outer hU hV
    exact exit_tilt_of_core hp (entrance_fst hp) hO (existsExit p hp U m hU V O hV hO hVO)
      (uniqueExit_of_coupled hp hU hV (H p U V hp hV))

end IGBlueprint.Lib.N22_1Fin
