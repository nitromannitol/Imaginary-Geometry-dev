import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.PreSlit
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S36JordanData

/-! Copies from `IGBlueprint/S49SeparatedData.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

structure OneCut where
  u : ℂ
  r : Radial
  index : ℕ
  t : ℝ≥0

namespace OneCut

def W (a : OneCut) := a.r.W a.t
def V (a : OneCut) := a.r.V a.index a.t
def gap (a : OneCut) := a.V - a.W
def separated (a : OneCut) := a.gap ∈ Ioo 0 fullTurn

/-- The target has modulus one in the new half-plane.
The ordered accesses at zero and infinity are the driver and force. -/
def v (a : OneCut) := cis ((fullTurn-a.gap)/2)
def F (a : OneCut) := atInfinity (fun z => cis a.V*z) ∘ roundIn a.v
def f (a : OneCut) := diskToHalf a.u ∘ atInfinity (a.r.inv a.t) ∘ a.F
def U (a : OneCut) := diskToHalf a.u '' (pt '' a.r.dom a.t)

def α (a : OneCut) (z : ℂ) :=
  a.V-fullTurn-π/2 + 2*(1-localCoord (roundIn a.v) z).arg

def field (a : OneCut) (K : ℝ) (g : HField) :=
  let h := a.r.rechart 0 (chi K) 0 a.t (diskTargetField K a.u g)
  coordField hWin (localCoord a.F) a.α (chi K) h

def resolves (a : OneCut) (K : ℝ) (g : HField) (X : Curve) :=
  a.separated ∧ a.F (pt 0) = cpt a.W ∧ a.F pole = cpt a.V ∧
    Lift H (localCoord a.F) a.α ∧ Extended a.f half a.U ∧
    a.f (pt a.v) = pt a.u ∧ X.singleBlock a.U ∧
    X.inBlock a.U = (plainFill K (a.field K g)).map a.f

end OneCut

end IGBlueprint

end

end
