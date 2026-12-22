import IGBlueprint.Lib.N18_1FinPrbA

/-!
# Node 18.1: the winding side is Borel in the pair (chord, point)

`measurableSet_leftPairs`: the pairs of a chord and a point of the strip off it, on its left.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real

namespace IGBlueprint.Lib.N18_1Fin

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-- The pairs of a chord and a point of the strip off it. -/
def offPairs : Set (Curve × ℂ) :=
  {x | halfChord x.1 ∧ x.2 ∈ points Vstrip ∧ pt (stripToH x.2) ∉ x.1.trace}

/-- The pairs with the point on the left. -/
def leftPairs : Set (Curve × ℂ) := {x | x ∈ offPairs ∧ onLeft x.1 x.2}

theorem measurableSet_halfChord : MeasurableSet {c : Curve | halfChord c} := by
  have h : {c : Curve | halfChord c} = (fun c : Curve => c.run 0) ⁻¹' {pt 0} ∩
      ((fun c : Curve => c.run 1) ⁻¹' {pole} ∩ {c | c.trace ⊆ closure half}) := rfl
  rw [h]
  exact (N10_9Fin.measurable_run 0 (measurableSet_singleton _)).inter
    ((N10_9Fin.measurable_run 1 (measurableSet_singleton _)).inter
      (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet)

theorem measurableSet_offPairs : MeasurableSet offPairs :=
  (measurable_fst measurableSet_halfChord).inter ((measurable_snd Vstrip.isOpen.measurableSet).inter
    (((cont_ptH.measurable.comp measurable_snd).prodMk measurable_fst) N10_9Fin.measurableSet_on).compl)

theorem measurableSet_leftPairs : MeasurableSet leftPairs := by
  have : SecondCountableTopology Curve := UniformSpace.secondCountable_of_separable Curve
  have h : ∀ x ∈ leftPairs, ∃ O : Set (Curve × ℂ), IsOpen O ∧ x ∈ O ∧ O ∩ offPairs ⊆ leftPairs := by
    rintro ⟨c, z⟩ ⟨⟨hc, hz, hn⟩, hl⟩
    obtain ⟨r, hr, h1⟩ := side_near hc hz hn
    exact ⟨ball c r ×ˢ ball z r, isOpen_ball.prod isOpen_ball, ⟨mem_ball_self hr, mem_ball_self hr⟩,
      fun y hy => ⟨hy.2, (h1 y.1 hy.2.1 hy.1.1 y.2 hy.1.2).2.2.1 hl⟩⟩
  choose! O hO hx hs using h
  have e : leftPairs = (⋃ x ∈ leftPairs, O x) ∩ offPairs := by
    ext y
    refine ⟨fun hy => ⟨mem_iUnion₂.2 ⟨y, hy, hx y hy⟩, hy.1⟩, fun hy => ?_⟩
    obtain ⟨x, hxl, hxy⟩ := mem_iUnion₂.1 hy.1
    exact hs x hxl ⟨hxy, hy.2⟩
  rw [e]
  exact (isOpen_biUnion hO).measurableSet.inter measurableSet_offPairs

end IGBlueprint.Lib.N18_1Fin
