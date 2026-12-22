import IGBlueprint.S28ReturnsData
import IGBlueprint.S24Order

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-- A measurable version of the *normalized* capacity trace given
the regular field modulo its common period. -/
def PlaneVersion (p : Seed) (F : WPField p.r → PlaneRay) :=
  Measurable F ∧ ∀ᵐ x ∂entrance p, F x.2 = x.1

def planeVersion (p : Seed) := Classical.epsilon (PlaneVersion p)

namespace Curve

def tailPairs (a b : Curve) :=
  {p : ℝ × ℝ | p.1 ∈ Ioo 0 1 ∧ p.2 ∈ Ioo 0 1 ∧ a.part p.1 1 = b.part p.2 1}

def merger (a b : Curve) := Classical.epsilon (IsLeast (a.tailPairs b))

def cleanJoin (a b : Curve) :=
  let t := a.merger b
  Disjoint (a.run '' Ico 0 t.1) (b.run '' Ico 0 t.2) ∧
    a.run t.1 ∉ a.run '' Ico 0 t.1 ∧ b.run t.2 ∉ b.run '' Ico 0 t.2

def joinPath (a b : Curve) :=
  if a.start = b.start then const a.start else
    let t := a.merger b
    (a.part 0 t.1).join (b.part 0 t.2).rev

end Curve

def coalesce (k θ : ℝ) (z w : ℂ) (X Y : Ray) :=
  let a := Passage.ray ⊤ z X k θ
  let b := Passage.ray ⊤ w Y k θ
  let c := Ray.limitPath ⊤ z X
  let d := Ray.limitPath ⊤ w Y
  directedLimit atTop (Ray.geometry ⊤ z X) c ∧ directedLimit atTop (Ray.geometry ⊤ w Y) d ∧
  c.finish = pole ∧ d.finish = pole ∧ a.crossPairs b = ∅ ∧
  IsLeast (c.tailPairs d) (c.merger d) ∧ (k ≤ 8/3 → c.cleanJoin d)

end IGBlueprint
