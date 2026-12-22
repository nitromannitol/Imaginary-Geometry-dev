import IGBlueprint.S29ConesData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def twoRegions (c y : Curve) :=
  let V := H \ c.finiteTrace
  Crosscut half c ∧ c.start = pt 0 ∧ c.finish = pole ∧
  ∃ l r : Pocket, l.ofChord c ∧ l.side = .left ∧ r.ofChord c ∧ r.side = .right ∧
    points l.dom ≠ points r.dom ∧ componentsOf V = {points l.dom,points r.dom} ∧
    l.entry = pt 0 ∧ r.entry = pt 0 ∧ l.exit = pole ∧ r.exit = pole ∧
    Disjoint y.finiteTrace (points l.dom) ∧ (y.finiteTrace ∩ points r.dom).Nonempty

def separatedRays {ι : Type} (γ : ι → Ray) :=
  (∀ i, (Ray.limitPath ⊤ 0 (γ i)).Simple) ∧
  ∀ i j, i ≠ j → Disjoint (Ray.limitPath ⊤ 0 (γ i)).openTrace
    (Ray.limitPath ⊤ 0 (γ j)).openTrace

def spacingValue (n : ℕ) (k : ℝ) := (n+2 : ℝ)*Real.sqrt k/4 - 2/Real.sqrt k

end IGBlueprint
