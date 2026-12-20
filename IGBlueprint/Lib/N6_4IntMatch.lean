import IGBlueprint.Lib.N6_4IntFresh
import IGBlueprint.Lib.N6_4IntThrough
import IGBlueprint.Lib.N5_4MappedPrefix

/-! Node 6.4, interior tips. The matched first-visit cut. If a stage segment,
read through a sphere map that is continuous and injective on a compact set
containing it, is a segment of a second stage, then the first visit of the
second stage to the image of a closed set is the image of the first visit of
the first stage to the closed set, with matched tips. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N6_4

open IGBlueprint InteractingSLE
open IGBlueprint.Lib.N4_6PrefixGeom IGBlueprint.Lib.N4_6ClockAlive IGBlueprint.Lib.StrongMarkov
open IGBlueprint.Lib.N4_6ClosedHit IGBlueprint.Lib.N4_6PrefixStop IGBlueprint.Lib.N2_8

/-- The end of a mapped curve is the image of its end. -/
theorem map_finish_of_injOn {c : Curve} {F : SphereMap} {K : Set Sph} (hK : IsCompact K)
    (hc : c.trace ⊆ K) (hF : ContinuousOn F K) (hFi : InjOn F K) (hne : ¬ c.trace.Subsingleton) :
    (c.map F).finish = F c.finish := by
  obtain ⟨-,-,-,-,h1,hrun,-⟩ := N5_4.mapped_prefix_clock hK hc hF hFi hne
  have h := hrun 1
  rw [h1] at h
  simpa [Curve.finish] using h

/-- The end of a stage segment is its tip. -/
theorem segment_finish {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    (hl : 0 < a.life) (t : ℝ≥0) : (a.segment t).finish = pt (a.η t) := by
  have hL := clock_raw_pos_alive hg hW h0 hl
  rw [segment_eq_part_alive hg hL t,N1_1J.part_finish,run_cl_eq hg hL t]

/-- The first-visit cut of a stage segment at a closed set met by its tip is
the first-visit cut of the whole path. -/
theorem segment_through {a : Stage} (hg : a.generated) (hW : Continuous a.W) (h0 : a.W 0 = 0)
    {t : ℝ≥0} (htL : (t : ℝ≥0∞) < a.life) {F : Set Sph} (hF : IsClosed F) (htF : pt (a.η t) ∈ F) :
    (a.segment t).through F = a.path.through F := by
  have hL := clock_raw_pos_alive hg hW h0 (lt_of_le_of_lt bot_le htL)
  rw [segment_eq_part_alive hg hL t]
  have hhit : a.path.run (cl a t) ∈ F := by rw [run_cl_eq hg hL]; exact htF
  have hfirst : a.path.firstTime F ≤ cl a t :=
    csInf_le (N6_1C.bdd_first a.path F) (mem_insert_of_mem _ ⟨cl_mem a t,hhit⟩)
  have hp : ¬ Disjoint a.path.trace F := not_disjoint_iff.2 ⟨_,N9_8.run_mem_trace a.path _,hhit⟩
  exact through_part (cl_mem a t) hfirst (first_hits hF hp)

/-- **Matched first-visit cut.** -/
theorem exists_matched_cut {Φ : SphereMap} {K₀ : Set Sph} (hK₀ : IsCompact K₀)
    (hΦc : ContinuousOn Φ K₀) (hΦi : InjOn Φ K₀)
    {a b : Stage} (hga : a.generated) (hWa : Continuous a.W) (ha0 : a.W 0 = 0)
    (hgb : b.generated) (hWb : Continuous b.W) (hb0 : b.W 0 = 0) (hsb : SimpleStage b)
    {t q : ℝ≥0} (htL : (t : ℝ≥0∞) < a.life) (hqL : (q : ℝ≥0∞) < b.life)
    (htK : (a.segment t).trace ⊆ K₀) (hseg : (a.segment t).map Φ = b.segment q)
    {F : Set Sph} (hF : IsClosed F) (hFK : F ⊆ K₀) (htF : pt (a.η t) ∈ F)
    {T : ℝ≥0} (hTt : T ≤ t) (hTseg : a.segment T = a.path.through F)
    (hTne : ¬ (a.segment T).trace.Subsingleton) :
    ∃ Q ≤ q, (Q : ℝ≥0∞) < b.life ∧ b.segment Q = b.path.through (Φ '' F) ∧
      (a.segment T).map Φ = b.segment Q ∧ pt (b.η Q) = Φ (pt (a.η T)) := by
  have hla : 0 < a.life := lt_of_le_of_lt bot_le htL
  have hlb : 0 < b.life := lt_of_le_of_lt bot_le hqL
  have hTtr : (a.segment T).trace ⊆ (a.segment t).trace := by
    rw [trace_segment_generated hga,trace_segment_generated hga]
    exact image_mono (image_mono (Icc_subset_Icc_right hTt))
  have hne : ¬ (a.segment t).trace.Subsingleton := fun h => hTne (h.anti hTtr)
  have hbq : pt (b.η q) = Φ (pt (a.η t)) := by
    rw [← segment_finish hgb hWb hb0 hlb q,← hseg,map_finish_of_injOn hK₀ htK hΦc hΦi hne,
      segment_finish hga hWa ha0 hla t]
  have hFc : IsCompact F := hK₀.of_isClosed_subset hF hFK
  have hΦF : IsClosed (Φ '' F) := (hFc.image_of_continuousOn (hΦc.mono hFK)).isClosed
  have hmemB : pt (b.η q) ∈ Φ '' F := hbq ▸ mem_image_of_mem Φ htF
  obtain ⟨hQq,hQL,-,hQseg⟩ := N15_4.target_stop_of_live_hit hgb hWb hb0 hsb hΦF hqL le_rfl hmemB
  have hmapT : (a.segment T).map Φ = b.segment (aliveHitN (closedHit (Φ '' F)) q b) := by
    rw [hQseg,← segment_through hgb hWb hb0 hqL hΦF hmemB,← hseg,
      through_map_injOn hK₀ htK hΦc hΦi hF hFK,segment_through hga hWa ha0 htL hF htF,← hTseg]
  refine ⟨_,hQq,hQL,hQseg,hmapT,?_⟩
  rw [← segment_finish hgb hWb hb0 hlb,← hmapT,
    map_finish_of_injOn hK₀ (hTtr.trans htK) hΦc hΦi hTne,segment_finish hga hWa ha0 hla T]

end IGBlueprint.Lib.N6_4
