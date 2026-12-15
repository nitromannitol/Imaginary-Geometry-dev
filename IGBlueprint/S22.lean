import IGBlueprint.CompactExits

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! The maximal ray is a countable code by compact exits.
Postterminal values and boundary landings are not coordinates. -/

abbrev Ray := ℕ → PlaneRay
abbrev OpenPath := ℕ → Curve

def Exhausts (U : Window) (V : ℕ → Window) :=
  (∀ i, exitWindow (V i) U ∧ insideCompactly (V i) (V (i+1))) ∧
  ⋃ i, points (V i) = points U

def exhauster (U : Window) := Classical.epsilon (Exhausts U)

def Ray.code (U : Window) (e : Ray) : OpenPath :=
  fun i => (e i).exitPath (exhauster U i)

/-- Use the first element of the exhaustion covering the window. -/
def Ray.stop (U V : Window) (e : Ray) :=
  let i := sInf {j | insideCompactly V (exhauster U j)}
  (e i).exitRay V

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

/-- 22.1. Through every compact exit. The regular field is absolute,
with fixed insertions restored by Seed.total. The graph conclusion
uses geometric observation, without the integer. -/
theorem n22_1 (p : Seed) (U : Window) (m : ℂ → ℝ) (hp : p.good) (hU : properData U m) :
    (∀ V, exitWindow V U →
      let J := exitJoint p m V U
      (∃! J' : Measure (ExitPair U), ExitPrescription p m V J') ∧
      (∀ τ, exitStop V J τ → posterior J τ) ∧
      ∀ O, exitWindow O U → insideCompactly V O →
        HasLawOn (exitJoint p m O U) (exitRestrict V) J ∧ (PlaneGraph p → ExitGraph p m V O U)) ∧
    (∃ V, Exhausts U V) ∧
    (∀ V, Exhausts U V → ∃! J, Maximal p U m V J) ∧
    (PlaneGraph p → ProperGraph p U m) := by
  sorry

end IGBlueprint
