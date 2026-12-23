import IGBlueprint.Lib.N77_5RlvTop
import IGBlueprint.S78AnnulusData

/-! Nodes 77.5, 78.1: the words of `PairAtRealLevels-STATEMENT.lean`, unchanged, and their proofs (copy of `N77_5Rlv`). -/

section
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

end IGBlueprint.E3
end

section
set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set

namespace IGBlueprint.Lib.N77_5Rlv

/-- **77.5, `retained_meas` and `singleEnds_meas`, at real levels.** -/
theorem retained_measurable (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) : E3.RetainedMeasurable P u :=
  fun s t => retained_real p P hp hP (u + s) (u + t)

/-- **77.5, the stubs, at real levels.** -/
theorem stubs_ae (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) : E3.StubsAE P u := by
  obtain ⟨N, hN⟩ := exists_nat_ge (u + 3)
  have key : ∀ s : ℚ, s ≤ -(N : ℚ) → u + s ≤ -3 := fun s hs => by
    have : (s : ℝ) ≤ -(N : ℝ) := by exact_mod_cast hs
    linarith
  exact ⟨N, fun s t hs ht => stubs_real p P hp hP (key s hs) (key t ht)⟩

/-- **77.5, `pairSupport`, at real levels.** -/
theorem pair_support_ae (p : PairParameters) (P : Measure DirectedPair) (hp : p.good)
    (hP : OrderedResampling p P) (u : ℝ) : E3.PairSupportAE p P u := by
  intro s t K hKm hK
  exact support_real p P hp hP (u + s) (u + t) K hK

end IGBlueprint.Lib.N77_5Rlv

end
