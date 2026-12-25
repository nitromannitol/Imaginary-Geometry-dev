import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S64RecordsData

/-! Copies from `IGBlueprint/JoiningData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def lapArc (a b : ℝ) := Curve.ofFun fun t => lapAt (a+(b-a)*t)

namespace Fusion

def embeds (d : Fusion) (F : SphereMap) :=
  F (pt 0) = pt 0 ∧ F pole = d.rPlus ∧
  F (d.side.toRight (lapAt (-1))) = d.rMinus ∧
  ContinuousOn F (closure half) ∧ InjOn F (closure half) ∧
  MapsTo F half half ∧ F '' (frontier half \ {pt 0}) = d.Γ ∧
  DifferentiableOn ℂ (localCoord F) H ∧
  EqOn (coverIn d.u ∘ F) (d.chart ∘ coverOut Complex.I) (closure half)

def inclusion (d : Fusion) := Classical.epsilon d.embeds
def up (d : Fusion) := d.inclusion ∘ d.side.toRight

def lap (d : Fusion) := (lapArc 0 (-1)).map d.up
def T (d : Fusion) := (d.oldBanks d.side).after d.lap
def Z (d : Fusion) := d.oldBanks d.side.opp
def q (d : Fusion) := d.up d.foot

def ahead (d : Fusion) := (lapArc (lapOf d.foot) (-1)).map d.up
def newPart (d : Fusion) (e : Side) :=
  ((d.rootedArm e).part 0 (d.beforeFoot e)).map d.up

def retained (d : Fusion) := d.ahead.join d.T

def joined (d : Fusion) : BankPair :=
  fun s => let e := d.side.orient s
           (d.newPart e).join (e.select d.Z d.retained)

def oldWords (d : Fusion) :=
  ∀ s t, t ∈ Ioo (0 : ℝ) 1 →
    let a := (d.oldBanks s).part t 1
    ∃ c ∈ radialComparisons d.K d.w d.u, d.before c ∧
      (a.map (coverIn d.u)).suffixOf (c.originalArm d.K d.w d.g s)

end Fusion

end IGBlueprint

end

end
