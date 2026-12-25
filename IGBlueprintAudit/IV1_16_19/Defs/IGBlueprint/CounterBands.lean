import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Boundary
import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.Restart

/-! Copies from `IGBlueprint/CounterBands.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint

/-- One ordered Jordan component with physical entrance and exit.
For non-Jordan settings later in the text, distinct accesses belong
to the uniformizing chart instead of this structure. -/
structure Chamber where
  U : Region
  enter : Sph
  leave : Sph
deriving Inhabited

namespace Chamber

def marked (C : Chamber) := ∃ f, StripChart f C.U C.enter C.leave

def first (C : Chamber) (c : Curve) := c.firstTime {C.enter}
def last (C : Chamber) (c : Curve) := c.firstTime {C.leave}
def inside (C : Chamber) (c : Curve) := Ioo (C.first c) (C.last c)
def interval (C : Chamber) (c : Curve) := Icc (C.first c) (C.last c)
def piece (C : Chamber) (c : Curve) := c.between C.enter C.leave

def covered (C : Chamber) (c : Curve) :=
  C.enter ∈ c.trace ∧ C.leave ∈ c.trace ∧ C.first c < C.last c ∧
  (C.piece c).trace ⊆ closure C.U ∧ frontier C.U ⊆ (C.piece c).trace

def prior (C D : Chamber) (c : Curve) := C.last c ≤ D.first c

end Chamber

def Tiled (c : Curve) (A : Set Chamber) :=
  (∀ C ∈ A, C.marked ∧ C.covered c) ∧
  (∀ C ∈ A, ∀ D ∈ A, C ≠ D → C.prior D c ∨ D.prior C c) ∧
  ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
    ∃ C ∈ A, (Ioo s t ∩ C.inside c).Nonempty

def BackwardsOn (c a : Curve) :=
  a.trace ⊆ c.trace ∧ ∀ x ∈ a.trace, ∀ y ∈ a.trace,
    a.precedes x y ↔ c.precedes y x

end IGBlueprint

end

end
