import IGBlueprint.Lib.N14_1GraphAgreement
import IGBlueprint.Lib.N15_1Simple

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N14_1
open IGBlueprint

attribute [local instance] CurveBorel.sphMetric

/-- Once two simple holder paths share a positive initial piece, no later
part of either path can enter a sufficiently small neighborhood of the
common root. Their complete traces therefore coincide in that neighborhood. -/
theorem exists_common_opening_trace {c d : Curve} (hc : c.Simple) (hd : d.Simple)
    {t s : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) (hs : s ∈ Ioc (0 : ℝ) 1)
    (hpre : c.part 0 t = d.part 0 s) :
    ∃ r > 0, c.trace ∩ Metric.ball c.start r = d.trace ∩ Metric.ball c.start r := by
  have h0 : c.start = d.start := by
    change c.run 0 = d.run 0
    simpa only [N1_1J.part_start] using congrArg Curve.start hpre
  let T := (c.part t 1).trace ∪ (d.part s 1).trace
  have hT : IsClosed T := ((N37_3.isCompact_trace _).union (N37_3.isCompact_trace _)).isClosed
  have hroot : c.start ∉ T := by
    intro hz
    rcases hz with hz | hz
    · rw [N15_1.trace_part c ht.1.le ht.2 le_rfl] at hz
      obtain ⟨a,ha,he⟩ := hz
      exact (ht.1.trans_le ha.1).ne' (hc ⟨ht.1.le.trans ha.1,ha.2⟩ ⟨le_rfl,zero_le_one⟩ he)
    · rw [h0,N15_1.trace_part d hs.1.le hs.2 le_rfl] at hz
      obtain ⟨a,ha,he⟩ := hz
      exact (hs.1.trans_le ha.1).ne' (hd ⟨hs.1.le.trans ha.1,ha.2⟩ ⟨le_rfl,zero_le_one⟩ he)
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.1 hT.isOpen_compl c.start hroot
  have hsplit (e : Curve) {u : ℝ} (hu : u ∈ Ioc (0 : ℝ) 1) :
      e.trace = (e.part 0 u).trace ∪ (e.part u 1).trace := by
    rw [N15_1.trace_part e le_rfl hu.1.le hu.2,N15_1.trace_part e hu.1.le hu.2 le_rfl]
    change e.run '' Icc (0 : ℝ) 1 = _
    rw [← image_union, Icc_union_Icc_eq_Icc hu.1.le hu.2]
  refine ⟨r,hr,?_⟩
  rw [hsplit c ht,hsplit d hs,hpre]
  ext z
  constructor
  · rintro ⟨hz,hzB⟩
    exact ⟨Or.inl (hz.resolve_right fun he => hball hzB (Or.inl he)),hzB⟩
  · rintro ⟨hz,hzB⟩
    exact ⟨Or.inl (hz.resolve_right fun he => hball hzB (Or.inr he)),hzB⟩

end IGBlueprint.Lib.N14_1
