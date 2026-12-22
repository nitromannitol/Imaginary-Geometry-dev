import IGBlueprint.HighOrder

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
def highConclusion (K : ℝ) (w : Word) (U : Window) (f : SphereMap) :=
  highOrder K w (highFill K w) ∧
    (∀ G, highOrder K w G → G =ᵐ[w.field K] highFill K w) ∧
    realizesHigh K w U f ∧ reverseHigh K w U f

def highProjections (K : ℝ) (w : Word) (U : Window) (f : SphereMap) :=
  let G := highFill K w
  let P := w.field K
  physicalFilling K w G f U ∧
    (∀ᵐ h ∂P, (G h).times pole = {1}) ∧
    (∀ v ∈ closure half, ∀ᵐ h ∂P, (G h).projectsTo half v (targetBranch K w v h)) ∧
    (w.filling K → G =ᵐ[P] graphPath K w ∧ filledTargets K w)

def betweenArms (K : ℝ) (w : Word) (z : ℂ) (h : HField) :=
  let p := matchingPair K w z h
  let L := p.1.path
  let R := p.2.path
  let c := highFill K w h
  let E := linePiece (value L.finish).re (value R.finish).re
  let A := openingSide p
  L.finish ≠ R.finish ∧ L.finish ∈ Side.left.physicalRay ∧ R.finish ∈ Side.right.physicalRay ∧
  L.Simple ∧ R.Simple ∧ (L.rev.join R).Simple ∧ Crosscut half (L.rev.join R) ∧
    JordanDisk A ∧ frontier A = E.trace ∪ L.trace ∪ R.trace ∧
    (c.through {pt z}).trace = closure A ∧ ∃! t, t ∈ c.times (pt z)

end IGBlueprint
