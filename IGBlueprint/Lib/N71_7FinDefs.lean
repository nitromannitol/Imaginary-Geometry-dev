import IGBlueprint.S71SummaryData

/-!
# Node 71.7: the steps and the assembly

At `K = 8` the word `(3;3)` exceeds `K/2-2 = 2`, so its path misses the open boundary. A curve which fills the closed half-plane and
projects to this path would visit a point near `1` before its end, while this point stays in the component of the target after each past
of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology

namespace IGBlueprint.Lib.N71_7Fin

open IGBlueprint

/-- The statement of the node, as in the shared text. -/
def Shared71_7 : Prop :=
  let w := Word.adjacent 3 3
  chordal 8 withZeroJumps = chordal 8 w ∧
  ∀ᵐ g ∂w.field 8, ¬∃ A : Curve, A.start = pt 0 ∧ A.finish = pole ∧
    A.times pole = {1} ∧ A.trace = closure half ∧
    A.projectsTo half pole (graphPath 8 w g)

/-- Redundant zero jumps change nothing. -/
def ZeroStep : Prop := chordal 8 withZeroJumps = chordal 8 (.adjacent 3 3)

/-- The path misses the part `[1,∞)` of the boundary. -/
def MissStep : Prop := ∀ᵐ c ∂chordal 8 (.adjacent 3 3), ∀ y : ℝ, 1 ≤ y → realPt y ∉ c.trace

/-- The same for the path which is read from the field. -/
def GraphStep : Prop :=
  ∀ᵐ g ∂(Word.adjacent 3 3).field 8, ∀ y : ℝ, 1 ≤ y → realPt y ∉ (graphPath 8 (.adjacent 3 3) g).trace

/-- The deterministic contradiction: a curve which visits the whole half-plane and reaches the closing only at its end does not
project to a curve which misses `[1,∞)`. -/
def DetStep : Prop :=
  ∀ A b : Curve, (∀ y : ℝ, 1 ≤ y → realPt y ∉ b.trace) → A.start = pt 0 → A.times pole = {1} → half ⊆ A.trace →
    ¬ A.projectsTo half pole b

theorem shared_of_steps (h1 : ZeroStep) (h2 : GraphStep) (h3 : DetStep) : Shared71_7 := by
  refine ⟨h1, h2.mono fun g hg => ?_⟩
  rintro ⟨A, a1, -, a3, a4, a5⟩
  exact h3 A _ hg a1 a3 (a4 ▸ subset_closure) a5

end IGBlueprint.Lib.N71_7Fin
