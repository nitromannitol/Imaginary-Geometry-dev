import IGBlueprint.S49SplitData
import IGBlueprint.S49RootData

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

def code (d : Fusion) :=
  (d.past,d.time,d.side,d.W,fun z => if z ∈ closure half then d.chart z else pole)

def marked (d : Fusion) :=
  d.valid ∧ Extended d.chart half d.cell ∧ d.chart pole = d.past.finish ∧
    d.chart (pt Complex.I) = pt d.u ∧ d.F pole = cpt d.W ∧
    Lift H (localCoord d.F) d.arg ∧
    ∀ i : d.a.Idx, d.r.gap d.a i d.time = d.side.select fullTurn 0

def block (d : Fusion) := (rootFill d.K d.side d.unsigned).map d.chart

def inserted (d : Fusion) (X : Curve) :=
  d.marked ∧ X.singleBlock d.cell ∧ X.inBlock d.cell = d.block ∧
    d.block.start = d.past.finish ∧ d.block.finish = d.past.finish

def sameAccess (d e : Fusion) :=
  d.cell = e.cell ∧ d.past = e.past ∧ d.side = e.side ∧
  ∃ (a b : ℝ), 0 < a ∧
    let T := translate b ∘ dilation a
    EqOn d.chart (e.chart ∘ T) (closure half) ∧
    d.unsigned = pullAdd hWin (localCoord T) 0 e.unsigned

end Fusion

def fusedAt (K : ℝ) (w : Word) (g : HField) (z : ℂ) : Fusion := ⟨K,w,z,g⟩

def Curve.born (c : Curve) (V : Region) (t : ℝ) :=
  t ∈ Ioo (0 : ℝ) 1 ∧ V ∈ c.faces ∧ V ∈ (c.part 0 t).faces ∧
  pole ∉ closure V ∧ frontier V ⊆ (c.part 0 t).trace ∧
  ∀ s ∈ Ico (0 : ℝ) t, V ⊆ c.survivor half pole s

def Curve.singleBirths (c : Curve) :=
  (∀ V ∈ c.faces, ∃! t, c.born V t) ∧
    ∀ U V t, c.born U t → c.born V t → U = V

def chordInsertions (K : ℝ) (w : Word) (g : HField) (z : SeedList) (a : Curve) :=
  let c := graphPath K w g
  let B := fusedAt K w g ∘ z
  c.singleBirths ∧ frontier half ⊆ c.trace ∧ volume c.finiteTrace = 0 ∧
    c.faces = range (fun i => (B i).cell) ∧
    ∃ T, a.collapse half pole c T ∧
      ∀ i, let d := B i
           d.inserted a ∧
           ∃ t, c.born d.cell t ∧ c.part 0 t = d.past ∧
             ∀ s ∈ unitInterval, T s = t ↔ s ∈ Icc (a.firstIn d.cell) (a.lastIn d.cell)

end IGBlueprint
