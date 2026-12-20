import IGBlueprint.CounterBands

/-!
# Node 15.1 (C): the deterministic part of the frontier order

IG.tex 7135-7138: "Common points separate successive portions of the band, ordering first
visits in reverse walk order."

* `prior_iff`: once the counterflow traverses the left walk backwards, the order of two gaps in
  time is the reverse walk order of their ends. This is the order clause of `frontierOrder`.
* `FrontierCore`: the clauses of `frontierOrder` other than that order clause and the marking
  part of `Tiled` (the marking is part of `Chamber.gap`).
* `frontierOrder_of_core`: `frontierOrder` from the core. (`FrontierCase` is defined in the
  node's own module, so the almost sure step is left to the glue.)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N15_1

open IGBlueprint

theorem leave_mem {L R : Curve} {C : Chamber} (hC : C.gap L R) : C.leave ∈ L.trace :=
  hC.2.2.1.1

theorem enter_mem {L R : Curve} {C : Chamber} (hC : C.gap L R) : C.enter ∈ L.trace :=
  hC.2.2.1.2.1

theorem leave_mem_right {L R : Curve} {C : Chamber} (hC : C.gap L R) : C.leave ∈ R.trace :=
  hC.2.2.2.1.1

theorem enter_mem_right {L R : Curve} {C : Chamber} (hC : C.gap L R) : C.enter ∈ R.trace :=
  hC.2.2.2.1.2.1

/-- **Gaps occur in reverse walk order.** -/
theorem prior_iff {L R c : Curve} {C D : Chamber} (hC : C.gap L R) (hD : D.gap L R)
    (hB : BackwardsOn c L) : C.prior D c ↔ L.precedes D.enter C.leave := by
  rw [hB.2 _ (enter_mem hD) _ (leave_mem hC)]
  unfold Chamber.prior Chamber.last Chamber.first Curve.precedes
  exact ⟨fun h => ⟨hB.1 (leave_mem hC), hB.1 (enter_mem hD), h⟩, fun h => h.2.2⟩

/-- The second clause of `frontierOrder` with the walk ends of each gap on both walks. -/
theorem prior_or_of_backwards {L R c : Curve} {C D : Chamber} (hC : C.gap L R) (hD : D.gap L R)
    (hB : BackwardsOn c L) (h : L.precedes D.enter C.leave ∨ L.precedes C.enter D.leave) :
    C.prior D c ∨ D.prior C c := by
  rcases h with h | h
  · exact Or.inl ((prior_iff hC hD hB).2 h)
  · exact Or.inr ((prior_iff hD hC hB).2 h)

/-- The clauses of `frontierOrder` that are not consequences of the others. -/
structure FrontierCore (L R c : Curve) : Prop where
  simpleL : L.Simple
  simpleR : R.Simple
  chordL : halfChord L
  chordR : halfChord R
  same : ∀ x ∈ L.trace ∩ R.trace, ∀ y ∈ L.trace ∩ R.trace, L.precedes x y ↔ R.precedes x y
  noArc : ∀ d : Curve, d.Simple → ¬ d.trace ⊆ L.trace ∩ R.trace
  gaps : ∀ V ∈ InteractingSLE.betweenComponents R.finiteTrace L.finiteTrace,
    ∃! C ∈ {C : Chamber | C.gap L R}, C.U = pt '' V
  covered : ∀ C : Chamber, C.gap L R → C.covered c
  linear : ∀ C D : Chamber, C.gap L R → D.gap L R → C ≠ D →
    L.precedes D.enter C.leave ∨ L.precedes C.enter D.leave
  dense : ∀ s t : ℝ, 0 ≤ s → s < t → t ≤ 1 →
    ∃ C : Chamber, C.gap L R ∧ (Ioo s t ∩ C.inside c).Nonempty
  backL : BackwardsOn c L
  backR : BackwardsOn c R
  once : ∀ x ∈ L.trace ∩ R.trace, c.visits x = 1
  own : ∀ x ∈ c.trace \ (L.trace ∩ R.trace), ∃! C ∈ {C : Chamber | C.gap L R},
    x ∈ closure C.U ∧ c.times x ⊆ C.interval c

/-- **The frontier order from its core.** -/
theorem frontierOrder_of_core {L R c : Curve} (h : FrontierCore L R c) :
    frontierOrder L R c := by
  refine ⟨h.simpleL, h.simpleR, h.chordL, h.chordR, h.same, h.noArc, h.gaps, ?_, h.backL,
    h.backR, fun C hC D hD _ => prior_iff hC hD h.backL, h.once, h.own⟩
  refine ⟨fun C hC => ⟨hC.1, h.covered C hC⟩, fun C hC D hD hne =>
    prior_or_of_backwards hC hD h.backL (h.linear C D hC hD hne), fun s t hs hst ht => ?_⟩
  obtain ⟨C, hC, hne⟩ := h.dense s t hs hst ht
  exact ⟨C, hC, hne⟩

end IGBlueprint.Lib.N15_1
