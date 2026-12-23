import IGBlueprint.Lib.N77_2FinPrc
import IGBlueprint.Lib.N77_2FinSec

/-!
# Node 77.2: the corrected statement

`StubStep`: the two paths have the stub geometry. `ExteriorStep`: the second clause for the pair itself. `ReverseStep`: the resampling
property passes to the reversed pair. `assembly`: the three steps give the corrected statement. `corrected`: the statement.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology

namespace IGBlueprint.Lib.N77_2Fin
open IGBlueprint IGBlueprint.Lib

/-- Both paths have the stub geometry. -/
def StubStep : Prop :=
  ∀ (p : PairParameters) (P : Measure DirectedPair), OrderedResampling' p P → ∀ᵐ x ∂P, stubGeometry' x.1 ∧ stubGeometry' x.2

/-- The second clause for the pair itself. -/
def ExteriorStep : Prop :=
  ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling' p P → ∀ τ : Curve → ℝ, Measurable τ →
    Conditional (P.restrict {x | singleTip' x.1 (τ x.1)}) Prod.fst Prod.snd (fun A M => prefixProduct' p A (τ A) M)

/-- The resampling property of the reversed pair. -/
def ReverseStep : Prop :=
  ∀ (p : PairParameters) (P : Measure DirectedPair), p.good → OrderedResampling' p P →
    p.swap.good ∧ OrderedResampling' p.swap (P.map directedReverse)

theorem assembly (h1 : StubStep) (h2 : ExteriorStep) (h3 : ReverseStep) : Corrected := by
  intro p P hp hP j
  cases j
  · exact ⟨h1 p P hP,h2 p P hp hP⟩
  · obtain ⟨h4,h5⟩ := h3 p P hp hP
    exact ⟨h1 _ _ h5,h2 _ _ h4 h5⟩

theorem stubStep : StubStep := fun _ _ h => stub_ae h

theorem exteriorStep : ExteriorStep := fun _ _ hp h _ hτ => second hp h hτ

theorem reverseStep : ReverseStep := fun _ _ hp h => ⟨good_swap hp,resampling_rev hp h⟩

/-- **Node 77.2, the corrected statement.** -/
theorem corrected : Corrected := assembly stubStep exteriorStep reverseStep

end IGBlueprint.Lib.N77_2Fin
