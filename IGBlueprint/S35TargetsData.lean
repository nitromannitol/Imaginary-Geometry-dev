import IGBlueprint.S35FusionData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
/-! Compare in a common Jordan chart. All targets are expressed
as points of the closed half-plane on the sphere. -/

def targetBranch (K : ℝ) (w : Word) (y : Sph) (h : HField) :=
  if y = pt 0 then Curve.const (pt 0)
  else if y = pole then graphPath K w h
  else if y ∈ half then interiorTarget K w (value y) h
  else boundaryTarget K w (value y).re h

def availableTogether (U : Region) (v w : Sph) (a : Curve) (t : ℝ) :=
  let B := (a.part 0 t).trace
  v ∉ B ∧ w ∉ B ∧ ∃ A, IsComp (U \ B) A ∧ v ∈ closure A ∧ w ∈ closure A

def Curve.toSplit (a : Curve) (U : Region) (v w : Sph) :=
  a.part 0 (sSup (insert 0 {t ∈ unitInterval | availableTogether U v w a t}))

def agreeToSplit (U : Region) (v w : Sph) (a b : Curve) :=
  a.toSplit U v w = b.toSplit U v w

def boundaryGraph (K : ℝ) (w : Word) (e : ℝ) :=
  let a := w.retarget K e
  a.legal ∧ FieldGraph K a (graphPath K a) ∧
  HasLawOn (w.field K) (fun h => ((boundaryTarget K w e h).map (targetMap (-e)),
    targetField K e h)) (paired K a)

end IGBlueprint
