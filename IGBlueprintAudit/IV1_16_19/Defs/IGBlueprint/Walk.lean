import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Pockets
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Restart
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Boundary

/-! Copies from `IGBlueprint/Walk.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def Sampler (S : ℝ × Word × HField → Stage) : Prop :=
  Measurable S ∧ ∀ k : ℝ, ordinary k → ∀ w : Word, w.ready →
    ∀ᵐ p ∂coupled k w, S (k,w,p.2) = p.1

def sampleStage := Classical.epsilon Sampler

def alongRay (s : Side) : Curve :=
  Curve.ofFun fun t => if t < 1 then realPt (s.sign * t/(1-t)) else pole

def linePiece (x y : ℝ) : Curve := Curve.ofFun fun t => realPt (x + t*(y-x))

def Word.breaks (w : Word) : Finset ℝ :=
  insert 0 ((w.left ++ w.right).map Prod.fst).toFinset

def Word.atNewRoot (w : Word) (k x : ℝ) :=
  Steps.word ⟨w.heights k,w.breaks⟩ k x 0

/-- Active chart, current word, field and trace already traversed. -/
structure Cursor where
  chart : SphereMap
  w : Word
  h : HField
  past : Curve
  done : Bool

namespace Cursor

def complete (c : Cursor) (d : Curve) : Cursor :=
  {c with past := c.past.join (d.map c.chart), done := true}

end Cursor

end IGBlueprint

end

end
