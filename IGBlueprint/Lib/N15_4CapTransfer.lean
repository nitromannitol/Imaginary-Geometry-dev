import IGBlueprint.Lib.N15_4HitEvent
import IGBlueprint.Lib.N4_1SegmentMap
import IGBlueprint.Lib.N4_1Loc
import IGBlueprint.Lib.N4_5ZT
import IGBlueprint.Lib.N4_6
import IGBlueprint.Lib.StrongMarkovPrefix

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory

namespace IGBlueprint.Lib.N15_4

open IGBlueprint

/-- Confined hitting can equivalently be witnessed by a directed prefix. -/
theorem hit_iff_prefix {c : Curve} {K T : Set Sph} :
    (∃ t ∈ unitInterval, c.run t ∈ K ∧ c.run '' Icc 0 t ⊆ T) ↔
    ∃ p : Curve, p.Prefix c ∧ p.finish ∈ K ∧ p.trace ⊆ T := by
  constructor
  · rintro ⟨t,ht,hK,hT⟩
    exact ⟨c.part 0 t,⟨t,ht,rfl⟩,by rwa [N1_1J.part_finish],by rwa [N15_1.trace_part c le_rfl ht.1 ht.2]⟩
  · rintro ⟨p,⟨t,ht,rfl⟩,hK,hT⟩
    exact ⟨t,ht,by simpa only [N1_1J.part_finish] using hK,
      by simpa only [N15_1.trace_part c le_rfl ht.1 ht.2] using hT⟩

/-- Cutting on an edge disjoint from the closed tube preserves the entire
confined hitting event, including its terminal point. -/
theorem hit_through_iff {c : Curve} {K T G : Set Sph} (hG : IsClosed G) (hdis : Disjoint T G) :
    (∃ t ∈ unitInterval, (c.through G).run t ∈ K ∧ (c.through G).run '' Icc 0 t ⊆ T) ↔
    (∃ t ∈ unitInterval, c.run t ∈ K ∧ c.run '' Icc 0 t ⊆ T) := by
  have hτ : c.firstTime G ∈ unitInterval := ⟨N6_1C.firstTime_nonneg c G,N6_1C.firstTime_le_one c G⟩
  constructor
  · intro h
    obtain ⟨p,hp,hK,hT⟩ := hit_iff_prefix.mp h
    exact hit_iff_prefix.mpr ⟨p,StrongMarkov.prefix_trans hp ⟨_,hτ,rfl⟩,hK,hT⟩
  · rintro ⟨t,ht,hK,hT⟩
    have hle : t ≤ c.firstTime G := by
      by_contra! hlt
      by_cases hn : ∃ u : unitInterval, c.rep u ∈ G
      · obtain ⟨u,hu,huG⟩ := N6_1C.exists_first hG c hn
        have huT : c.run u ∈ T := hT ⟨u,⟨u.property.1,hu.le.trans hlt.le⟩,rfl⟩
        rw [N61_1.run_of_mem u.property] at huT
        exact disjoint_left.1 hdis huT huG
      · push_neg at hn
        rw [N6_1C.firstTime_eq_one hn] at hlt
        exact not_lt_of_ge ht.2 hlt
    exact hit_iff_prefix.mpr ⟨c.part 0 t,StrongMarkov.prefix_part ht hτ hle,
      by rwa [N1_1J.part_finish],by rwa [N15_1.trace_part c le_rfl ht.1 ht.2]⟩

/-- At an identity launch the observed segment has the same directed prefix
as the original curve cut on the inner edge. -/
theorem id_segment {N : Nest} (hN : N.valid) {w : Word} (hw : w.ready) {c : Curve}
    (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half) :
    (N4_6.idLaunch w).segment N c = c.through N.inner.edge.trace := by
  have h := (N4_1.launch_segment_map_spec hN (N4_6.idLaunch_valid hN hw) h0 hc).2
  change ((N4_6.idLaunch w).segment N c).map id = c.through (id '' N.inner.edge.trace) at h
  simpa only [N1_1.map_id,image_id] using h

/-- The actual launch experiment transports the Borel confined-hit event
between each full chord and its common directed segment. -/
theorem experiment_hit_measure {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid)
    {w : Word} (hw : w.ready) {K T : Set Sph} (hK : IsClosed K) (hT : IsClosed T)
    (hd : Disjoint T N.inner.edge.trace) :
    let S : Set Curve := {c | ∃ t ∈ unitInterval, c.run t ∈ K ∧ c.run '' Icc 0 t ⊆ T}
    (N4_6.idLaunch w).experiment N k (Prod.fst ⁻¹' S) = chordal k w S := by
  intro S
  have hS : MeasurableSet S := measurable_hit_prefix hK hT
  have hA := N4_6.idLaunch_valid hN hw
  rw [Launch.experiment,Measure.map_apply_of_aemeasurable (N4_1.experiment_aemeasurable hN hA hk)
    (measurable_fst hS),←N4_5ZT.paired_fst hk hw.1,Measure.map_apply measurable_fst hS]
  apply measure_congr
  filter_upwards [N4_1.ae_paired_geom hk hw.1] with p hp
  change ((N4_6.idLaunch w).segment N p.1 ∈ S) = (p.1 ∈ S)
  rw [id_segment hN hw hp.1 hp.2]
  exact propext (hit_through_iff (N4_1.isCompact_trace _).isClosed hd)

/-- A strictly buffered compact-target test passes between two identity
launches whenever their actual launch experiments are equivalent. -/
theorem local_hit_transfer {k : ℝ} (hk : 0 < k) {N : Nest} (hN : N.valid)
    {w v : Word} (hw : w.ready) (hv : v.ready)
    (hE : Equivalent ((N4_6.idLaunch w).experiment N k) ((N4_6.idLaunch v).experiment N k))
    {K T : Set Sph} (hK : IsClosed K) (hT : IsClosed T) (hd : Disjoint T N.inner.edge.trace) :
    let S : Set Curve := {c | ∃ t ∈ unitInterval, c.run t ∈ K ∧ c.run '' Icc 0 t ⊆ T}
    0 < chordal k v S → 0 < chordal k w S := by
  intro S hp
  rw [← experiment_hit_measure hk hN hv hK hT hd] at hp
  rw [← experiment_hit_measure hk hN hw hK hT hd]
  by_contra! hn
  have hz : (N4_6.idLaunch w).experiment N k (Prod.fst ⁻¹' S) = 0 := nonpos_iff_eq_zero.mp hn
  exact hp.ne' (hE.2 hz)

end IGBlueprint.Lib.N15_4
