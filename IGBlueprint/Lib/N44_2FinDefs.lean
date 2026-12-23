import IGBlueprint.S44OrderData
import IGBlueprint.Lib.N36_2FinDefs
import IGBlueprint.Lib.N33_1RepDefs
import IGBlueprint.Lib.N43_5FinDefs
import IGBlueprint.Lib.N44_1FinDefs

/-!
# Node 44.2: the statement and the steps

Below it, `flipField` (in 44.1) and `radialTarget` differ: here they are `N43_3Fin.flip` and `N33_1Rep.radialTarget` (which reads `jointDisk`).

Steps, each of which stands alone:
* `EdgeStep`: the projection to a fixed boundary target `e ≠ 0` (the hard part);
* `EndStep`: the pole is visited only at the end;
* `TargetStep`: from boundary targets to each target;
* `LastStep` (deterministic): a curve whose projection to the pole has no holes is this projection;
* `PhysStep`: the clauses in the bounded domain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N44_2Fin

export IGBlueprint (highProjections)

export IGBlueprint (radialTarget interiorTarget interiorGraph filledTargets)
export IGBlueprint (targetBranch physicalFilling FillingGraph)
export IGBlueprint.Lib.N36_2Fin (Open35_3)

open IGBlueprint
open IGBlueprint.Lib.N43_3Fin (flip)

/-! ### The statement -/

/-- The filling of 44.1. -/
def highFill (K : ℝ) (w : Word) : HGraph := N44_1Fin.highFill flip K w

/-- The conclusion of 44.1. -/
def highConclusion (K : ℝ) (w : Word) (U : Window) (f : SphereMap) : Prop := N44_1Fin.highConclusion flip K w U f

/-- **Node 44.2**. -/
def Statement : Prop :=
  ∀ (K : ℝ) (w : Word) (U : Window) (a b : Sph) (f : SphereMap)
    (_hK : 8 ≤ K) (_hw : w.twoEnded K) (_hb : Bornology.IsBounded (points U))
    (_hf : StripChart f (onSphere U) a b),
    highProjections K w U f ∧ highConclusion K w U f ∧
      highProjections K (w.complement K) U (f ∘ exchange)

/-! ### The steps -/

/-- What is known of the filling from 44.1: the shape of the arms from any dense list of seeds, and the order of the curve. -/
def Good (K : ℝ) (w : Word) (G : HGraph) : Prop :=
  Measurable G ∧ ∀ z, inHalf z → ∀ᵐ g ∂w.field K, N44_1Fin.Legs z (N44_1Fin.legs K w z g) ∧
    N44_1Fin.Fills z (N44_1Fin.legs K w z g) (G g)

/-- **The projection to a boundary target.** -/
def EdgeStep : Prop := N43_3Fin.Statement flip → N43_4Fin.Statement → N43_5Fin.Statement →
  ∀ (K : ℝ) (w : Word) (G : HGraph), 8 ≤ K → w.twoEnded K → Good K w G → ∀ e : ℝ, e ≠ 0 →
    ∀ᵐ h ∂w.field K, (G h).projectsTo half (realPt e) (boundaryTarget K w e h)

/-- **The pole is visited once.** -/
def EndStep : Prop := ∀ (z : SeedList) (a : Side → ℕ → Curve) (c : Curve), N44_1Fin.Legs z a → N44_1Fin.Fills z a c → c.times pole = {1}

/-- **From the boundary targets to each target.** -/
def TargetStep : Prop := Open35_3 → ∀ (K : ℝ) (w : Word) (G : HGraph), 8 ≤ K → w.twoEnded K → Good K w G →
  (∀ e : ℝ, e ≠ 0 → ∀ᵐ h ∂w.field K, (G h).projectsTo half (realPt e) (boundaryTarget K w e h)) →
    ∀ v ∈ closure half, ∀ᵐ h ∂w.field K, (G h).projectsTo half v (targetBranch K w v h)

/-- **A projection without holes** is the curve. -/
def LastStep : Prop := ∀ (z : SeedList) (a : Side → ℕ → Curve) (c b : Curve), N44_1Fin.Legs z a → N44_1Fin.Fills z a c →
  c.times pole = {1} → b.noHoles → c.projectsTo half pole b → c = b

/-- **The clauses in the bounded domain.** -/
def PhysStep : Prop := ∀ (K : ℝ) (w : Word) (G : HGraph) (U : Window) (a b : Sph) (f : SphereMap), Bornology.IsBounded (points U) →
  StripChart f (onSphere U) a b → Good K w G → Recovers (w.field K) G id →
  (∀ v ∈ closure half, ∀ᵐ h ∂w.field K, (G h).projectsTo half v (targetBranch K w v h)) → physicalFilling K w G f U

end IGBlueprint.Lib.N44_2Fin
