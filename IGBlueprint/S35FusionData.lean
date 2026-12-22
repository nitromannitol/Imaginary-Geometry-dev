import IGBlueprint.S31InverseData
import IGBlueprint.S34ProjectionData

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace Radial

def fullFusion (r : Radial) (a : CircleWord) (t : ℝ≥0) :=
  ∀ i : a.Idx, r.gap a i t = 0

def fuseTime (r : Radial) (a : CircleWord) := sInf {t | r.fullFusion a t}

def fuses (r : Radial) (a : CircleWord) :=
  IsLeast {t | r.fullFusion a t} (r.fuseTime a)

/-- If the initial list is empty the comparison adds a geometric
zero mark. Otherwise all labels have identical translated paths. -/
def fusedPath (r : Radial) (a : CircleWord) (f : Radial) :=
  let Y := r.rest (r.fuseTime a)
  r.fuses a ∧ Y.W = f.W ∧ Y.life = f.life ∧
    ∀ i : a.Idx, ∀ t, Y.V i.val t + a.offset i = f.V 0 t

end Radial

def CircleWord.fusedConstant (a : CircleWord) (K C : ℝ) :=
  C + (∑ i, a.ρ i * a.offset i)/(2*Real.sqrt K)

def lastFusion (K b C : ℝ) (a : CircleWord) :=
  let T := fun r : Radial => r.fuseTime a
  let P := diskK K b C a
  RecordStop (P.map Prod.fst) Radial.past T ∧
  ∃ F : Radial → Radial,
    AEMeasurable F (P.map Prod.fst) ∧ (∀ᵐ x ∂P, x.1.fusedPath a (F x.1)) ∧
    Given P (fun x => x.1.record a (T x.1)) (fun x =>
        (F x.1,x.1.rechart (a.strength K) (chi K) b (T x.1) x.2))
      (fun z => diskK K b (a.fusedConstant K C) (.one z.2.2.w z.2.2.w a.total))

end IGBlueprint
