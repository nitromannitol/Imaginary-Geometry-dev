import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Lenses

/-! Copies from `IGBlueprint/LensFields.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

def Ray.groundIndex (a : Ray) := -(Ray.atClock ⊤ a 0).index 0
def Ray.ground (a : Ray) := a.addIndex a.groundIndex
def Ray.companion (a b : Ray) := b.addIndex a.groundIndex
def Ray.groundField (a : Ray) (p : Seed) (h : PlaneField) := shift h (a.groundIndex*p.r)

def planeList : ℕ → ℂ := Classical.epsilon DenseRange

namespace Lens

def scaled (l : Lens) :=
  let j := sInf {i | planeList i ∈ l.physical}
  ∃ z ∈ H, ‖z‖ = 1 ∧ l.project z = planeList j

def agrees (l : Lens) (a : Passage) (e : Side) :=
  ∀ s ∈ a.I, ∀ t ∈ a.I, s < t → ∀ x ∈ e.ray, ∀ y ∈ e.ray,
    l.liftMap x = a.pos s → l.liftMap y = a.pos t →
      a.arg s t = l.turn x y + e.select π 0

def calibrated (l : Lens) (a c : Passage) := l.agrees a .right ∧ l.agrees c .left

def argument (l : Lens) (z : ℂ) := limUnder (𝓝[≠] z) (l.turn z)

/-- Pull back the regular field and restore both singular terms.
The derivative of exp contributes the additional -σ Im F. -/
def field {U : Window} (l : Lens) (p : Seed) (θ : ℝ) (h : Fld U) :=
  pullAdd hWin l.project (fun z => θ*p.σ - (p.A+p.σ)*(l.liftMap z).im -
      p.b*(l.liftMap z).re - p.σ*l.argument z) h

end Lens

def AcrossLenses {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y] (P : Measure Ω)
    (select : Lens → Prop) (obs : Lens → Ω → Y) :=
  ∀ (n : ℕ) (l : Fin n → Lens), (∀ i, select (l i)) →
    Function.Injective (Lens.dom ∘ l) → iIndepFun (fun i => obs (l i)) P

end IGBlueprint

end

end
