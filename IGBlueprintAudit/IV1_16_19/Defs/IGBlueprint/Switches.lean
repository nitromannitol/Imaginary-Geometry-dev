import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Walk
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Inherited

/-! Copies from `IGBlueprint/Switches.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

abbrev SwitchRecord := List (ℝ × Stage)
abbrev OwnTest := SwitchRecord → Stage → ℝ≥0∞

def Stage.readAt (a : Stage) (t : ℝ≥0) :=
  (a.W ∘ min t, fun s i => a.V s i ∘ min t, a.η ∘ min t,
    if a.life ≤ (t : ℝ≥0∞) then a.life else ⊤)

abbrev Switch := ℝ × OwnTest

structure SwitchState extends Cursor where
  last : ℝ
  record : SwitchRecord

namespace SwitchState

def start (k : ℝ) (b : Steps) (x : ℝ) (h : HField) : SwitchState :=
  ⟨⟨translate x,b.word k x 0,pullAdd hWin (fun z => z+x) (fun _ => 0) h,
      .const (realPt x),false⟩,0,[]⟩

/-- Store h unshifted. Only the weight word includes the last angle.
Add two zero-position labels even on a resumption of the same angle. -/
def turn (c : SwitchState) (k θ : ℝ) : Word :=
  let δ := (θ-c.last)*chi k/lam k
  ⟨(0,-δ)::c.w.left,(0,δ)::c.w.right⟩

def strand (c : SwitchState) (k θ : ℝ) :=
  sampleStage (k,c.turn k θ,shift c.h (θ*chi k))

def runs (c : SwitchState) (k θ : ℝ) :=
  c.done = false ∧ (c.turn k θ).ready

def advance (c : SwitchState) (k : ℝ) (i : Switch) (a : Stage) : SwitchState :=
  let τ := i.2 c.record a
  let d := min τ a.life
  let terminal := decide (a.life ≤ τ)
  if d = ⊤ then ⟨c.complete a.path,i.1,c.record ++ [(i.1,a)]⟩
  else
    let t := d.toNNReal
    ⟨⟨c.chart ∘ a.zipChart t,a.reword (c.turn k i.1) t,a.active k c.h t,
      c.past.join ((a.segment t).map c.chart),terminal⟩, i.1,
      c.record ++ [(i.1,RootData.stopped a t)]⟩

end SwitchState

end IGBlueprint

end

end
