import IGBlueprint.CompactExits

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

/-! # Node 22.1: the vocabulary of the statement file

The frozen statement file `S22.lean` defines the exhaustions, the maximal ray and the graph
properties next to the theorem. The provider cannot import that file, so the definitions are
repeated here verbatim in the namespace `IGBlueprint.Lib.N22_1Fin`; they unfold to the frozen
ones. -/

namespace IGBlueprint.Lib.N22_1Fin

open IGBlueprint

abbrev Ray := ℕ → PlaneRay
abbrev OpenPath := ℕ → Curve

def Exhausts (U : Window) (V : ℕ → Window) :=
  (∀ i, exitWindow (V i) U ∧ insideCompactly (V i) (V (i+1))) ∧
  ⋃ i, points (V i) = points U

def exhauster (U : Window) := Classical.epsilon (Exhausts U)

def Ray.code (U : Window) (e : Ray) : OpenPath :=
  fun i => (e i).exitPath (exhauster U i)

def Ray.consistent (V : ℕ → Window) (e : Ray) :=
  ∀ i, (e i).stoppedAt (V i) ∧ (e (i+1)).exitRay (V i) = e i

abbrev MaxPair (U : Window) := Ray × Fld U

def Maximal (p : Seed) (U : Window) (m : ℂ → ℝ) (V : ℕ → Window) (J : Measure (MaxPair U)) :=
  IsProbabilityMeasure J ∧ (∀ᵐ x ∂J, Ray.consistent V x.1) ∧
    ∀ i, HasLawOn J (fun x => (x.1 i,x.2)) (exitJoint p m (V i) U)

def maximal (p : Seed) (U : Window) (m : ℂ → ℝ) :=
  Classical.epsilon (Maximal p U m (exhauster U))

def PlaneGraph (p : Seed) := Recovers (entrance p) Prod.snd (PlaneRay.path ∘ Prod.fst)

def ExitGraph (p : Seed) (m : ℂ → ℝ) (V O U : Window) :=
  Recovers (exitJoint p m V U) (fun x => reduceField p.r (restrictField O x.2))
    (fun x => x.1.exitPath V)

def ProperGraph (p : Seed) (U : Window) (m : ℂ → ℝ) :=
  Recovers (maximal p U m) (fun x => reduceField p.r x.2)
    (fun x => Ray.code U x.1)

end IGBlueprint.Lib.N22_1Fin
