import IGBlueprint.Lib.N15_3Sole
import IGBlueprint.Lib.N4_1Transfer
import IGBlueprint.Lib.N6_1C9M
import IGBlueprint.Lib.N6_1Geom
import IGBlueprint.Lib.N1_1Prefix

/-!
# Node 6.3: the interval comparison of chord laws away from the boxes

IG.tex 1953-1962 and 2386: the law of the changed graph agrees with the chord law "up to
equivalence" on curves that miss the changed interval. The local ingredient is node 6.1: for a
comparison `L.comparison w v δ` the stopped laws `L.stopped q w` and `L.stopped q v` are
equivalent. A curve that misses the closed union of the boxes is its own stopped curve, and the
stopped curve of a curve that meets the union meets it too. So on the event of missing the union
the stopped law is the chord law (`stopped_restrict`), and the restricted chord laws are
equivalent (`chordal_restrict_equiv`). The node 6.1 input is a hypothesis here, so this module
does not import `S06`; the frozen root supplies it as `(n6_1 q hq).1`.

The rest is measure-theoretic glue for chaining finitely many box steps on a common event
(`ac_chain`, `ac_restrict_mono`) and for exhausting an event by countably many pieces
(`ac_restrict_iUnion`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_3Box

open IGBlueprint

/-- A curve that misses `A` is its own curve stopped at `A`. -/
theorem through_eq_self {c : Curve} {A : Set Sph} (h : Disjoint c.trace A) : c.through A = c := by
  unfold Curve.through
  rw [N6_1C.firstTime_eq_one fun u hu =>
    Set.disjoint_left.1 h ⟨u, u.2, by rw [N61_1.run_of_mem u.2]⟩ hu]
  exact N1_1.part_zero_one c

/-- For a closed `A`, the curve stopped at `A` misses `A` only if the whole curve does: the first
visit is attained and is the end of the stopped curve. -/
theorem disjoint_of_through {c : Curve} {A : Set Sph} (hA : IsClosed A)
    (h : Disjoint (c.through A).trace A) : Disjoint c.trace A := by
  rw [Set.disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ htA
  obtain ⟨u, hu, huA⟩ := N2_9.exists_first hA c ⟨⟨t, ht⟩, by rwa [← N61_1.run_of_mem ht]⟩
  refine Set.disjoint_left.1 h ?_ huA
  rw [N15_3Acc.trace_through_eq]
  exact ⟨u, ⟨u.2.1, hu.le⟩, by rw [N61_1.run_of_mem u.2]⟩

/-- The event that a curve misses the union of the boxes. -/
def Miss (L : Boxes) : Set Curve := {c | Disjoint c.trace L.union}

theorem measurableSet_miss (L : Boxes) : MeasurableSet (Miss L) :=
  N4_1.measurableSet_disjoint_trace (N6_1.isClosed_union L).isCompact

/-- **On curves missing the boxes the stopped law is the chord law.** -/
theorem stopped_restrict (L : Boxes) (q : ℝ) (w : Word) :
    (L.stopped q w).restrict (Miss L) = (chordal q w).restrict (Miss L) := by
  have hU := N6_1.isClosed_union L
  ext T hT
  rw [Measure.restrict_apply hT, Measure.restrict_apply hT, Boxes.stopped,
    Measure.map_apply (N6_1C.measurable_through hU) (hT.inter (measurableSet_miss L))]
  congr 1
  ext c
  simp only [Miss, mem_preimage, mem_inter_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have hd := disjoint_of_through hU h2
    rw [through_eq_self hd] at h1
    exact ⟨h1, hd⟩
  · rintro ⟨h1, h2⟩
    rw [through_eq_self h2]
    exact ⟨h1, h2⟩

/-- **The interval comparison from node 6.1**: for a box comparison of two words, their chord
laws are equivalent on the event of missing the boxes. -/
theorem chordal_restrict_equiv {q : ℝ}
    (hcomp : ∀ (L : Boxes) (w v : Word) (δ : ℝ), L.comparison w v δ →
      Equivalent (L.stopped q w) (L.stopped q v))
    {L : Boxes} {w v : Word} {δ : ℝ} (h : L.comparison w v δ) :
    Equivalent ((chordal q w).restrict (Miss L)) ((chordal q v).restrict (Miss L)) := by
  rw [← stopped_restrict, ← stopped_restrict]
  exact ⟨(hcomp L w v δ h).1.restrict _, (hcomp L w v δ h).2.restrict _⟩

/-- Absolute continuity of restrictions passes to a smaller measurable event. -/
theorem ac_restrict_mono {X : Type*} [MeasurableSpace X] {μ ν : Measure X} {S T : Set X}
    (hST : S ⊆ T) (h : μ.restrict T ≪ ν.restrict T) :
    μ.restrict S ≪ ν.restrict S := by
  have e1 : (μ.restrict T).restrict S = μ.restrict S := Measure.restrict_restrict_of_subset hST
  have e2 : (ν.restrict T).restrict S = ν.restrict S := Measure.restrict_restrict_of_subset hST
  rw [← e1, ← e2]
  exact h.restrict S

/-- **Chaining finitely many comparisons** on a common event. -/
theorem ac_chain {X : Type*} [MeasurableSpace X] (μ : ℕ → Measure X) (S : Set X) (m : ℕ)
    (h : ∀ i < m, (μ i).restrict S ≪ (μ (i+1)).restrict S) :
    (μ 0).restrict S ≪ (μ m).restrict S := by
  induction m with
  | zero => exact Measure.AbsolutelyContinuous.rfl
  | succ m ih =>
    exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).trans (h m (Nat.lt_succ_self m))

/-- **Countable exhaustion**: absolute continuity on each piece gives it on the union. -/
theorem ac_restrict_iUnion {X : Type*} [MeasurableSpace X] {μ ν : Measure X} (S : ℕ → Set X)
    (h : ∀ n, μ.restrict (S n) ≪ ν) : μ.restrict (⋃ n, S n) ≪ ν := by
  intro A hA
  have hle := Measure.restrict_iUnion_le (μ := μ) (s := S)
  refine nonpos_iff_eq_zero.1 ((hle A).trans ?_)
  rw [Measure.sum_apply_of_countable]
  simp [h _ hA]

end IGBlueprint.Lib.N6_3Box
