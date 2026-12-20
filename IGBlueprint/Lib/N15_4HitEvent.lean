import IGBlueprint.Lib.N6_1C9M
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N1_1RestartJoin
import IGBlueprint.Lib.N17_2Chart

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N15_4

open IGBlueprint

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- A compact target is reached within a closed tube exactly when the first target
prefix stays in that tube and has its endpoint in the target. -/
theorem hit_prefix_iff {c : Curve} {K T : Set Sph} (hK : IsClosed K) :
    (∃ t ∈ unitInterval, c.run t ∈ K ∧ c.run '' Icc 0 t ⊆ T) ↔
      (c.through K).finish ∈ K ∧ (c.through K).trace ⊆ T := by
  have h0 := N6_1C.firstTime_nonneg c K
  have h1 := N6_1C.firstTime_le_one c K
  unfold Curve.through
  rw [N1_1J.part_finish, N15_1.trace_part c le_rfl h0 h1]
  constructor
  · rintro ⟨t, ht, hk, hT⟩
    have hrep : c.rep ⟨t,ht⟩ ∈ K := by rwa [← N61_1.run_of_mem ht]
    obtain ⟨u, hu, huK⟩ := N6_1C.exists_first hK c ⟨⟨t,ht⟩,hrep⟩
    have hle : c.firstTime K ≤ t := csInf_le (N6_1C.bdd_first c K) (mem_insert_of_mem _ ⟨ht,hk⟩)
    refine ⟨?_, (image_mono (Icc_subset_Icc_right hle)).trans hT⟩
    rw [← hu, N61_1.run_of_mem u.property]
    exact huK
  · rintro ⟨hK,hT⟩
    exact ⟨c.firstTime K,⟨h0,h1⟩,hK,hT⟩

/-- The compact-target, closed-tube event is Borel on directed curves. -/
theorem measurable_hit_prefix {K T : Set Sph} (hK : IsClosed K) (hT : IsClosed T) :
    MeasurableSet {c : Curve | ∃ t ∈ unitInterval, c.run t ∈ K ∧ c.run '' Icc 0 t ⊆ T} := by
  have h := N6_1C.measurable_through hK
  have e : {c : Curve | ∃ t ∈ unitInterval, c.run t ∈ K ∧ c.run '' Icc 0 t ⊆ T} =
      (fun c : Curve => c.through K) ⁻¹' {c : Curve | c.finish ∈ K ∧ c.trace ⊆ T} := by
    ext c
    exact hit_prefix_iff hK
  rw [e]
  exact h ((N1_1.measurable_finish hK.measurableSet).inter (N17_2Chart.isClosed_traceIn hT).measurableSet)

end IGBlueprint.Lib.N15_4
