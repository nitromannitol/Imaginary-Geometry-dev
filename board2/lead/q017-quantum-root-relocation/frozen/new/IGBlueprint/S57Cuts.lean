import IGBlueprint.S51Boundary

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

/-- 57.1. The real parameter x chooses the temporary closing.
All cuts are compared before any noninjective boundary projection. -/
theorem n57_1 (K : ℝ) (s : Side) (x : ℝ) (u : ℂ) (hK : narrow K) (hu : u ∈ H) :
    ∀ᵐ h ∂s.rootLaw K, (rootBranch K s x (pt u) h).rootCuts := by
  sorry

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

/-- 58.1. The extra statement about all rooted disks uses
the list with the original closing included as in 51.1. -/
theorem n58_1 (K : ℝ) (w : Word) (e : BoundaryList) (hK : narrow K)
    (hw : w.branching K) (he : e.original) :
    (∀ u ∈ H, ∀ᵐ g ∂w.field K, (fusedAt K w g u).witnessInterval e) ∧
    (e.good → ∀ᵐ g ∂w.field K,
      ∀ U ∈ componentsOf (half \ (boundaryTree K w e g).skeleton),
        ∃ u ∈ H, let d := fusedAt K w g u
                 d.cell = U ∧ d.witnessInterval e) := by
  sorry

end IGBlueprint
