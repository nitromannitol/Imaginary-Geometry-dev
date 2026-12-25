import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S22Data

/-! Copies from `IGBlueprint/Gauges.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

inductive Gauge
  | absolute
  | constants
  | turns (r : ℝ)
deriving Inhabited

namespace Gauge

def plane : Gauge → Prop
  | absolute => False
  | constants => True
  | turns r => 0 < r

variable {U : Window}

def pin (g : Gauge) (h : Fld U) : Fld U :=
  match g with
  | absolute => h
  | constants => shift h (-h (unitTest U))
  | turns r => (reduceField r h).rep

def localize (g : Gauge) (V : Window) (h : Fld U) := g.pin (restrictField V h)

def planeLaw (g : Gauge) (V : Window) :=
  let r := match g with | turns r => r | _ => 1
  (wpField r).map (fun h => g.localize V h.rep)

end Gauge

structure Background where
  U : Window
  m : ℂ → ℝ
  gauge : Gauge

namespace Background

def proper (U : Window) (m : ℂ → ℝ) : Background := ⟨U,m,.absolute⟩
def plane (r : ℝ) : Background := ⟨⊤,fun _ => 0,.turns r⟩

def valid (b : Background) :=
  (Greenian b.U ∧ b.U ≠ ⊤ ∧ Harmonic (points b.U) b.m ∧ b.gauge = .absolute) ∨
  (b.U = ⊤ ∧ b.m = 0 ∧ b.gauge.plane)

def law (b : Background) : Measure (Fld b.U) :=
  if b.U = ⊤ then b.gauge.planeLaw b.U else gffLaw b.U b.m

end Background

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {Y : Type} [MeasurableSpace Y]

end IGBlueprint

end

end
