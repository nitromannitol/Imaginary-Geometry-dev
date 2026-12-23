import IGBlueprint.S77Ordered
import IGBlueprint.S77Support
import IGBlueprint.S78Annulus

/-! Node 78.1, two inputs of the supply of ribbons: the statements `retained_meas` and `pairSupport` of node 77.5 at the
real levels `u + s`, `u + t` in place of the rational levels `s`, `t`. They serve for every fixed real `u`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.E3

/-- The outer stub of a retained pair, as a curve. -/
def stubD (w : Curve × Curve × ℤ) : Curve := invertedReverse w.2.1

/-- The retained pair is measurable on the event of simple ends. -/
def RetainedMeasurable (P : Measure DirectedPair) (u : ℝ) : Prop :=
  ∀ s t : ℚ, NullMeasurableSet {x : DirectedPair | singleEnds x.1 (u + s) (u + t)} P ∧
    AEMeasurable (fun x : DirectedPair => retainedPair x.1 (u + s) (u + t))
      (P.restrict {x | singleEnds x.1 (u + s) (u + t)})

/-- Part 2 (77.5, `stubs_apart`, `stubs_kept`, `tips_free`, `lifts_ordered`). -/
def StubsAE (P : Measure DirectedPair) (u : ℝ) : Prop :=
  ∃ N : ℕ, ∀ s t : ℚ, s ≤ -(N : ℚ) → t ≤ -(N : ℚ) →
    ∀ᵐ x ∂P.restrict {x | singleEnds x.1 (u + s) (u + t)},
      keepsStubs (retainedPair x.1 (u + s) (u + t)).1 (stubD (retainedPair x.1 (u + s) (u + t)))
        (retainedPair x.1 (u + s) (u + t)).2.2 x ∧
      Disjoint (innerFill (retainedPair x.1 (u + s) (u + t)).1)
        (outerFill (stubD (retainedPair x.1 (u + s) (u + t))))

/-- Part 3 (77.5, `support_first`, `support_second`, `support_product`). -/
def PairSupportAE (p : PairParameters) (P : Measure DirectedPair) (u : ℝ) : Prop :=
  ∀ s t : ℚ, ∀ K : Kernel (Curve × Curve × ℤ) DirectedPair, IsMarkovKernel K →
    (((P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map fun x => retainedPair x.1 (u + s) (u + t)) ⊗ₘ K) =
      (P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map (fun x => (retainedPair x.1 (u + s) (u + t), x)) →
    ∀ᵐ w ∂((P.restrict {x | singleEnds x.1 (u + s) (u + t)}).map fun x => retainedPair x.1 (u + s) (u + t)),
      Disjoint (innerFill w.1) (outerFill (stubD w)) → pairSupport (K w) w.1 (stubD w) w.2.2 p

theorem retained_measurable_level (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) : RetainedMeasurable P u := by
  sorry

theorem stubs_ae (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) : StubsAE P u := by
  sorry

theorem pair_support_ae (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) : PairSupportAE p P u := by
  sorry

end IGBlueprint.E3
