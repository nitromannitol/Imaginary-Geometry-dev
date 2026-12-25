import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S59SideData

/-! Copies from `IGBlueprint/S60ShoreData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def Curve.subarc (A B : Curve) :=
  ∃ p ∈ unitInterval, ∃ q ∈ Icc p 1, B.part p q = A

def Curve.suffixOf (A B : Curve) :=
  ∃ p ∈ unitInterval, B.part p 1 = A

def Candidate.originalArm (c : Candidate) (K : ℝ) (w : Word) (g : HField) (s : Side) :=
  (c.front K w g s).map exchange

namespace Fusion

def before (d : Fusion) (c : Candidate) :=
  ∃ t < d.time, c.represents d.K d.w d.u d.g t

def birthTimes (d : Fusion) :=
  {t ∈ Ico (0 : ℝ) 1 | coverIn d.u (d.old.run t) = d.past.finish}

def rPlus (d : Fusion) := d.old.finish
def rMinus (d : Fusion) := d.old.run (sSup d.birthTimes)

def oneTurn (d : Fusion) :=
  d.old.liftsFrom d.u (d.r.arc d.time) ∧ d.old.map (coverIn d.u) = d.past ∧
  IsGreatest d.birthTimes (sSup d.birthTimes) ∧ sSup d.birthTimes < 1 ∧
  d.old.run '' d.birthTimes = {d.rMinus} ∧ d.old.times d.rPlus = {1} ∧ d.rMinus ≠ d.rPlus ∧
    (coverShift 1 d.rMinus = d.rPlus ∨ coverShift (-1) d.rMinus = d.rPlus)

end Fusion

end IGBlueprint

end

end
