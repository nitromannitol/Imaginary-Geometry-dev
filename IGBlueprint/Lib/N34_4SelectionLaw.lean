import IGBlueprint.Lib.N34_3_NoiseDefs
import IGBlueprint.Lib.N34_4OfChordMeas

/-! Piece `selection_law` of `bandNoise` (node 34.4): a measurable selection which is
good on the sample is good for the law of ray and chord, because `Pocket.ofChord` is
Borel on measurable families. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N34_4

open IGBlueprint.Lib.N34_3 (chordT rayA Selection)

variable {Ω : Type} [MeasurableSpace Ω]

/-- A measurable selection which is good on the sample is good for the law of ray and
chord. -/
theorem selection_law (k : ℝ) (P : Measure Ω) (γ : Ω → Fin 2 → Ray)
    (hp : IsProbabilityMeasure P) (q : Side → Ray × Curve → Pocket) (hq : Selection P k γ q)
    (hm : AEMeasurable (fun x => (rayA γ x, chordT k γ x)) P) :
    ∀ᵐ y ∂P.map (fun x => (rayA γ x, chordT k γ x)), ∀ e,
      (q e y).ofChord y.2 ∧ (q e y).side = e := by
  have hs : ∀ e, MeasurableSet {y : Ray × Curve | (q e y).ofChord y.2 ∧ (q e y).side = e} := by
    intro e
    refine MeasurableSet.inter
      (OfChordMeas.measurableSet_ofChord (hq.1 e) measurable_snd) ?_
    have hτ : Measurable fun y => ((q e y).side, (q e y).first, (q e y).last, (q e y).dom,
        (q e y).chart, (q e y).arg,
        decide (ContinuousOn (q e y).chart (closure half) ∧ ContinuousOn (q e y).arg H)) :=
      (comap_measurable _).comp (hq.1 e)
    exact hτ.fst (show MeasurableSet ({e} : Set Side) from trivial)
  have h : {y : Ray × Curve | ∀ e, (q e y).ofChord y.2 ∧ (q e y).side = e}
      = {y | (q .left y).ofChord y.2 ∧ (q .left y).side = .left}
        ∩ {y | (q .right y).ofChord y.2 ∧ (q .right y).side = .right} := by
    ext y
    refine ⟨fun h => ⟨h _, h _⟩, fun h e => ?_⟩
    cases e
    exacts [h.1, h.2]
  refine (ae_map_iff hm ?_).2 hq.2
  rw [h]
  exact (hs _).inter (hs _)

end IGBlueprint.Lib.N34_4
