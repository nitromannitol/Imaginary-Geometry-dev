import IGBlueprint.S79Gaussian
import IGBlueprint.S80Clock
import IGBlueprint.Lib.GaMeasurable79
import IGBlueprint.Lib.N79_1LwcMen
import IGBlueprint.Lib.N80_4FinEnt
import IGBlueprint.Lib.N80_5FinJnCan3
import IGBlueprint.Lib.N80_5FinJnExc8
import IGBlueprint.Lib.N80_5FinJnGrt
import IGBlueprint.Lib.N80_5FinJnMkn4
import IGBlueprint.Lib.N80_5FinJnEru5
import IGBlueprint.Lib.N80_5FinJnRay2
import IGBlueprint.Lib.N80_5FinJnDsk4
import IGBlueprint.Lib.N80_5FinJnDrf2
import IGBlueprint.Lib.N80_5FinJnAsm
import IGBlueprint.Lib.N80_5FinNodCod

/-!
# Node 80.5 from the nodes 79.1, 80.1, 80.2 and the open pieces

* `n80_5_of_exteriorExit`: node 80.5 from 79.1, `ExteriorExit` and `Piece.GrowthAnalytic` ("`J` is the cut grown
  along `A` to the level `s`" is an analytic relation; `DriftRead` needs it).
* `chainCoupling`: `ChainCoupling` from 79.1, 80.1, 80.2 and `GrowthVersion`.
* `n80_5_of_nodes`: the reduction of the other group with all its proved pieces filled in. Open there are the five
  named statements `LevelStubs`, `LevelApproach`, `GroundedReading`, `MeanLimit` (at `T := TailCoupled p`) and
  `GrowthVersion`, and `Piece.GrowthAnalytic`.

WARNING. `LevelApproach` and `MeanLimit` are false as they are worded (notes L805B, L805C: the lift of the driver of
the ray is free, and the harmonic remainder of the disk chart is missing), so `n80_5_of_nodes` is only the frame.
The first two theorems do not use them; the repaired level texts have to give `ExteriorExit` from `ChainCoupling`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N80_5Fin

open IGBlueprint.Root80_5

/-- The text of node 80.5. -/
def Stm80_5 : Prop :=
  ∀ (p : PairParameters) (M : OuterObservation) (_hp : p.good) (_hM : M.good) (_hm : M.matched p)
    (s : ℕ → ℝ) (μ : ℕ → Measure AnnularCut) (_hs : selectedTransitions p M s μ)
    (R : Measure (markedHistory M)) (_h : unselectedEntrance p M s μ R)
    (ζ : Measure ℝ) (_hζ : gaussianSteps p s ζ (R.map Prod.fst)),
    let F := fun x : markedHistory M => annularLimit p x.1
    let V := win (D \ {0})
    ∃ L : ℝ → Measure (markedHistory M), AEMeasurable L ζ ∧ R = Measure.bind ζ L ∧
      ∀ᵐ c ∂ζ,
        IsProbabilityMeasure (L c) ∧
        HasLawOn (L c) (fun x => M.diskFieldAtZero p x.2)
          ((M.regularDisk p c).map (restrictField V)) ∧
        (∀ n, Conditional (L c) (fun x => x.1 n) id
          (fun I J => HasLawOn J (fun x => restrictField I.window x.2) (I.gaussian p))) ∧
        ∃ t₀ : ℝ, ∀ t ≤ t₀,
          durableInitial p M c t (L c) ∧
          durableInitial p M c t (normalize ((L c).withDensity
            (fun x => (x.1 0).successProbability p))) ∧
          (∀ᵐ x ∂L c, F x = c)

/-- `MeanBorel`: the Borel versions of the window and of the mean. -/
theorem meanBorel (p : PairParameters) : MeanBorel p := fun μ _ h => N79_1Lwc.exists_mean_borel p μ h

/-- `GrowsSome` is a clause of node 79.1. -/
theorem growsSome (h79 : N79_1) (p : PairParameters) (hp : p.good) : GrowsSome p := fun I h1 h2 h3 s hs =>
  ((h79 p I hp h1 h2 h3).2.2.2.2.2.2.2 s hs).1

/-- `LevelGrowth` from node 79.1 and `GrowthVersion`. -/
theorem levelGrowth (h79 : N79_1) (p : PairParameters) (hp : p.good) (hV : GrowthVersion p) : LevelGrowth p :=
  levelGrowth_of p (growsSome h79 p hp) hV markedNull (cutMeasurable_of p (meanBorel p) markedNull)

/-- `ExitField` from the nodes 79.1, 80.1, 80.2 and the five open statements. -/
theorem exitField (h79 : N79_1) (h801 : N80_1) (h802 : N80_2) (p : PairParameters) (hp : p.good)
    (hS : LevelStubs p (TailCoupled p)) (hA : LevelApproach p (TailCoupled p))
    (hG : GroundedReading p (TailCoupled p)) (hL : MeanLimit p (TailCoupled p)) (hV : GrowthVersion p) :
    ExitField p :=
  exitField_of_mean p hp QMeas.edgeAngle_borel h79 h801 h802 Root80_4.entrance (coupledExtension_of p hp hV)
    (meanBorel p) markedNull (levelGrowth h79 p hp hV) (levelReading_of p _ hS hA hG hL) exteriorRayUnique

/-- `ChainCoupling` from the nodes 79.1, 80.1, 80.2 and `GrowthVersion`. -/
theorem chainCoupling (h79 : N79_1) (h801 : N80_1) (h802 : N80_2) (p : PairParameters) (hp : p.good)
    (hV : GrowthVersion p) : ChainCoupling p :=
  chainCoupling_of p hp h79 h801 h802 Root80_4.entrance QMeas.edgeAngle_borel (coupledExtension_of p hp hV)

/-- `ExitField` from `ExteriorExit`: the uniqueness and the realization on the histories are proved. -/
theorem exitField_of_exteriorExit (p : PairParameters) (hp : p.good) (hE : ExteriorExit p) : ExitField p :=
  exitField_of_parts p hp hE exteriorRayUnique (cutField_of p)

/-- Node 80.5 from node 79.1, `ExitField` and `GrowthAnalytic`. -/
theorem n80_5_of_exitField (h791 : type_of% @IGBlueprint.n79_1)
    (hE : ∀ p : PairParameters, p.good → ExitField p) (hGA : Piece.GrowthAnalytic) : Stm80_5 :=
  fun p M hp hM hm => n80_5_of_drift p M hp hM hm h791 QMeas.edgeAngle_borel
    (driftRead p hp h791 QMeas.edgeAngle_borel hGA) (diskLimit p hp) (rayReading p hp)
    (domination_of p hp stubExit canonicalReading_holds (diskLimit p hp) (hE p hp))

/-- **Node 80.5** from node 79.1, `ExteriorExit` and `GrowthAnalytic`. -/
theorem n80_5_of_exteriorExit (h791 : type_of% @IGBlueprint.n79_1)
    (hE : ∀ p : PairParameters, p.good → ExteriorExit p) (hGA : Piece.GrowthAnalytic) : Stm80_5 :=
  n80_5_of_exitField h791 (fun p hp => exitField_of_exteriorExit p hp (hE p hp)) hGA

/-- The frame: node 80.5 from the nodes 79.1, 80.1 and 80.2 and the open statements (see the warning above). -/
theorem n80_5_of_nodes (h791 : type_of% @IGBlueprint.n79_1) (h801 : type_of% @IGBlueprint.n80_1)
    (h802 : type_of% @IGBlueprint.n80_2)
    (hS : ∀ p : PairParameters, p.good → LevelStubs p (TailCoupled p))
    (hA : ∀ p : PairParameters, p.good → LevelApproach p (TailCoupled p))
    (hG : ∀ p : PairParameters, p.good → GroundedReading p (TailCoupled p))
    (hL : ∀ p : PairParameters, p.good → MeanLimit p (TailCoupled p))
    (hV : ∀ p : PairParameters, p.good → GrowthVersion p) (hGA : Piece.GrowthAnalytic) : Stm80_5 :=
  n80_5_of_exitField h791 (fun p hp =>
    exitField h791 h801 h802 p hp (hS p hp) (hA p hp) (hG p hp) (hL p hp) (hV p hp)) hGA

end IGBlueprint.Lib.N80_5Fin
