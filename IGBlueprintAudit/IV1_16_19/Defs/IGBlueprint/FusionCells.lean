import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S49SplitData
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S49RootData

/-! Copies from `IGBlueprint/FusionCells.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace Fusion

def W (d : Fusion) := d.r.W d.time

/-- In the root chart infinity is the marked driver access,
and i is the probe. Use the lift from the unfused stage. -/
def F (d : Fusion) := atInfinity (fun z => cis d.W*z) ∘ roundIn Complex.I

def chart (d : Fusion) :=
  diskToHalf d.u ∘ atInfinity (d.r.inv d.time) ∘ d.F

def arg (d : Fusion) (z : ℂ) :=
  d.W-fullTurn-π/2 + 2*(1-localCoord (roundIn Complex.I) z).arg

def unsigned (d : Fusion) :=
  let h := d.r.rechart 0 (chi d.K) 0 d.time (diskTargetField d.K d.u d.g)
  Neg.neg (coordField hWin (localCoord d.F) d.arg (chi d.K) h)

def marked (d : Fusion) :=
  d.valid ∧ Extended d.chart half d.cell ∧ d.chart pole = d.past.finish ∧
    d.chart (pt Complex.I) = pt d.u ∧ d.F pole = cpt d.W ∧
    Lift H (localCoord d.F) d.arg ∧
    ∀ i : d.a.Idx, d.r.gap d.a i d.time = d.side.select fullTurn 0

def block (d : Fusion) := (rootFill d.K d.side d.unsigned).map d.chart

def inserted (d : Fusion) (X : Curve) :=
  d.marked ∧ X.singleBlock d.cell ∧ X.inBlock d.cell = d.block ∧
    d.block.start = d.past.finish ∧ d.block.finish = d.past.finish

end Fusion

def fusedAt (K : ℝ) (w : Word) (g : HField) (z : ℂ) : Fusion := ⟨K,w,z,g⟩

end IGBlueprint

end

end
