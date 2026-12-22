import IGBlueprint.S51BoundaryData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def Curve.separatingCut (X : Curve) (t : ℝ) :=
  t ∈ Ioo (0 : ℝ) 1 ∧ X.times (X.run t) = {t} ∧
    (X.part 0 t).trace ∩ (X.part t 1).trace = {X.run t}

def Curve.rootCuts (X : Curve) :=
  (∃ t : ℕ → ℝ, StrictAnti t ∧ Tendsto t atTop (𝓝 0) ∧
    ∀ n, X.separatingCut (t n)) ∧
  ∀ t ∈ Ioc (0 : ℝ) 1, ∃ U ∈ 𝓝 X.start, Disjoint U (X.part t 1).trace

def BoundaryList.original (e : BoundaryList) :=
  range e ⊆ frontier half ∧ frontier half ⊆ closure (range e)

def Fusion.witness (d : Fusion) (e : Sph) :=
  let X := targetBranch d.K d.w e d.g
  let Y := interiorTarget d.K d.w d.u d.g
  e ∈ frontier half ∧ e ∉ d.past.trace ∧
  d.past.StrictPrefix X ∧ d.past.StrictPrefix Y ∧
  (∀ t ∈ Ico (0 : ℝ) 1, availableTogether half e (pt d.u) d.past t) ∧
  ¬ availableTogether half e (pt d.u) d.past 1 ∧
  d.cell ∈ X.faces

def Fusion.witnessInterval (d : Fusion) (e : BoundaryList) :=
  d.marked ∧ ∃ a b : ℝ, a < b ∧
    let I := realPt '' Ioo a b
    (I ∩ range e).Nonempty ∧ ∀ v ∈ I ∩ range e, d.witness v

end IGBlueprint
