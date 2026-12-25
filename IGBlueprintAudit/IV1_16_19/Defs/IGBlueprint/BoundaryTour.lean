import IGBlueprintAudit.IV1_16_19.Defs.IGBlueprint.S51BoundaryData

/-! Copies from `IGBlueprint/BoundaryTour.lean`: the declarations which the statement uses. -/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint
namespace BoundaryTree

/-- A directed interior occurrence is named by its whole past.
Later visits to the same geometric point are separate positions. -/
def events (T : BoundaryTree) := {A : Curve | A.finish ∈ half ∧ ∃ i, A.Prefix (T i)}

def forks (A B C : Curve) :=
  C.StrictPrefix A ∧ C.StrictPrefix B ∧
    ∀ D : Curve, D.Prefix A → D.Prefix B → D.Prefix C

def follows (C A X : Curve) :=
  ∃ D, C.StrictPrefix D ∧ D.Prefix A ∧ D.Prefix X

/-- The detached side of a split from the closing branch
is toured first. Within that side labels are on a single
shore, in order from zero. -/
def earlier (T : BoundaryTree) (e : BoundaryList) (A B : Curve) :=
  A.StrictPrefix B ∨
  ∃ C, forks A B C ∧
    ∃ i j b, A.Prefix (T i) ∧ B.Prefix (T j) ∧ e b = pole ∧
      if C.Prefix (T b) then follows C B (T b) ∧ ¬ follows C A (T b)
      else ‖value (e i)‖ < ‖value (e j)‖

def tours (T : BoundaryTree) (e : BoundaryList) (Z : Curve) (v : Curve → ℝ) :=
  IsChord half (pt 0) pole Z ∧ Z.trace = T.skeleton ∧
  (∀ A ∈ T.events, v A ∈ unitInterval ∧ Z.run (v A) = A.finish) ∧
  closure (v '' T.events) = unitInterval ∧ InjOn v T.events ∧
  ∀ A ∈ T.events, ∀ B ∈ T.events, T.earlier e A B ↔ v A < v B

def position (T : BoundaryTree) (v : Curve → ℝ) (d : Fusion) :=
  sSup (v '' {A ∈ T.events | A.StrictPrefix d.past})

end BoundaryTree

end IGBlueprint

end

end
