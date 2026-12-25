import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.PreSlit

/-! Copies from `IGBlueprint/S49SplitData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

namespace Curve

def collarAt (A : Curve) (U : Region) := ((frontier half \ A.trace) ∩ closure U).Nonempty

def atPoint (A : Curve) (z : ℂ) := connectedComponentIn (half \ A.trace) (pt z)

end Curve

namespace Radial

def firstFull (r : Radial) (a : CircleWord) := sInf {t | r.allFused a t}

def fusionSide (r : Radial) (a : CircleWord) :=
  if r.fullFusion a (r.firstFull a) then Side.right else Side.left

end Radial

structure Fusion where
  K : ℝ
  w : Word
  u : ℂ
  g : HField

namespace Fusion

def r (d : Fusion) := radialTarget d.K d.w d.u d.g
def a (d : Fusion) := d.w.circular d.K d.u
def time (d : Fusion) := d.r.firstFull d.a
def side (d : Fusion) := d.r.fusionSide d.a

def past (d : Fusion) := (d.r.arc d.time).map (diskToHalf d.u)
def cell (d : Fusion) := d.past.atPoint d.u

def valid (d : Fusion) :=
  0 < d.time ∧ IsLeast {t | d.r.allFused d.a t} d.time ∧
    pt d.u ∈ d.cell ∧ ¬ d.past.collarAt d.cell ∧
    ∀ B, Curve.StrictPrefix B d.past → B.collarAt (B.atPoint d.u)

end Fusion

end IGBlueprint

end

end
