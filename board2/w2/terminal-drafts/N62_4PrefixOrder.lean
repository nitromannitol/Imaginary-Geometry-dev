import IGBlueprint.Lib.N62_4Sector
import IGBlueprint.Lib.N62_4CapacityMatch
import IGBlueprint.Lib.N59_2MapSimple

set_option autoImplicit false
noncomputable section
open Set Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N62_4
open StrongMarkov N4_6ClockAlive N4_6PrefixGeom

/-- The smaller of two finite capacity prefixes gives the smaller
canonical clock after any injective continuous comparison map. -/
theorem mapped_prefix_order {a : Stage} (ha : a.generated) (haW : Continuous a.W)
    (ha0 : a.W 0=0) (haTop : a.life=⊤) (haS : N2_8.SimpleStage a)
    {F : SphereMap} (hFc : ContinuousOn F a.path.trace) (hFi : InjOn F a.path.trace)
    (hSimple : (a.path.map F).Simple)
    {t u : ℝ≥0} (htu : t≤u) {p q : ℝ} (hp : p∈Icc 0 1) (hq : q∈Icc 0 1)
    (hA : (a.path.part 0 (cl a t)).map F=(a.path.map F).part 0 p)
    (hB : (a.path.part 0 (cl a u)).map F=(a.path.map F).part 0 q) :
    p≤q ∧ (a.path.map F).run q=F (pt (a.η u)) := by
  have hLife : 0<a.life := by rw [haTop]; exact ENNReal.zero_lt_top
  have hL := clock_raw_pos_alive ha haW ha0 hLife
  have hcl : cl a t≤cl a u := by
    rcases htu.eq_or_lt with he|he
    · rw [he]
    · exact (cl_strict ha haS hL (by rw [haTop]; exact ENNReal.coe_lt_top)
        (by rw [haTop]; exact ENNReal.coe_lt_top) he).le
  have hT (v : ℝ≥0) : (a.path.part 0 (cl a v)).trace⊆a.path.trace := by
    rw [N15_1.trace_part _ le_rfl (cl_mem a v).1 (cl_mem a v).2]
    exact image_mono (Icc_subset_Icc_right (cl_mem a v).2)
  have hsub : ((a.path.map F).part 0 p).trace⊆((a.path.map F).part 0 q).trace := by
    rw [←hA,←hB,N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (hFc.mono (hT t)),
      N4_1.trace_map_compact (N4_1.isCompact_trace _) subset_rfl (hFc.mono (hT u)),
      N15_1.trace_part _ le_rfl (cl_mem a t).1 (cl_mem a t).2,
      N15_1.trace_part _ le_rfl (cl_mem a u).1 (cl_mem a u).2]
    exact image_mono (image_mono (Icc_subset_Icc_right hcl))
  have htip : (a.path.map F).run p∈((a.path.map F).part 0 p).trace := by
    rw [N15_1.trace_part _ le_rfl hp.1 hp.2]
    exact ⟨p,⟨hp.1,le_rfl⟩,rfl⟩
  have hm := hsub htip
  rw [N15_1.trace_part _ le_rfl hq.1 hq.2] at hm
  obtain ⟨v,hv,he⟩ := hm
  have hvp := hSimple ⟨hv.1,hv.2.trans hq.2⟩ hp he
  have hEq := congrArg Curve.finish hB
  change ((a.path.part 0 (cl a u)).map F).finish = ((a.path.map F).part 0 q).finish at hEq
  rw [(N59_2.map_endpoints (hFc.mono (hT u))).2, N1_1J.part_finish a.path 0 (cl a u),
    N1_1J.part_finish (a.path.map F) 0 q, run_cl_eq ha hL] at hEq
  exact ⟨hvp ▸ hv.2,hEq.symm⟩

/-- A compact comparison carrier remains compact under a continuous
initial or finite stopped inverse chart, with the actual composed
comparison continuous on that carrier. -/
theorem compact_composed_window {F Z : SphereMap} {K : Set Sph}
    (hK : IsCompact K) (hFc : ContinuousOn F K) (hZc : ContinuousOn Z (closure half)) :
    let L := closure half∩Z⁻¹' K
    IsCompact L ∧ ContinuousOn (F ∘ Z) L := by
  let L := closure half∩Z⁻¹' K
  have hL : IsClosed L := hZc.preimage_isClosed_of_isClosed isClosed_closure hK.isClosed
  exact ⟨isClosed_closure.isCompact.of_isClosed_subset hL inter_subset_left,
    hFc.comp (hZc.mono inter_subset_left) inter_subset_right⟩

end IGBlueprint.Lib.N62_4
