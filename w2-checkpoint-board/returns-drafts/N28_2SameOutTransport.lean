import IGBlueprint.Lib.N28_2PieceTransport
import IGBlueprint.Lib.N28_2ShortShare

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

namespace LocalClockMatch

/-- Equality of outgoing pieces is a pointed local property of the
two physical traversals, even when the original witnessing shared
pieces extend far beyond the local clock neighborhoods. -/
theorem sameOut {k : ℝ} {a b A B : Passage} {s t u v : ℝ}
    (M : LocalClockMatch k a A s u) (N : LocalClockMatch k b B t v)
    (ha : ContinuousOn a.pos a.I) (hb : ContinuousOn b.pos b.I)
    (hA : ContinuousOn A.pos A.I) (hB : ContinuousOn B.pos B.I)
    (hia : OrdConnected a.I) (hib : OrdConnected b.I)
    (hiA : OrdConnected A.I) (hiB : OrdConnected B.I)
    (hsa : a.localArc s) (htb : b.localArc t) (h : a.sameOut b s t) : A.sameOut B u v := by
  obtain ⟨δ,hδ,hballM⟩ := Metric.mem_nhds_iff.1 M.nhds
  obtain ⟨ε,hε,hballN⟩ := Metric.mem_nhds_iff.1 N.nhds
  obtain ⟨x,hx,y,hy,hxI,hyI,he⟩ := sameOut_short ha hb hia hib hsa htb hδ hε h
  have hxJ : Icc s x ⊆ M.J := by
    intro z hz
    apply hballM
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hz.1)]
    linarith [hz.2,hx.2]
  have hyJ : Icc t y ⊆ N.J := by
    intro z hz
    apply hballN
    rw [mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.2 hz.1)]
    linarith [hz.2,hy.2]
  have hM := M.piece_eq hx.1 hxJ hA hiA
  have hN := N.piece_eq hy.1 hyJ hB hiB
  rw [M.center] at hM
  rw [N.center] at hN
  refine ⟨M.R x,M.target (hxJ ⟨hx.1.le,le_rfl⟩),N.R y,N.target (hyJ ⟨hy.1.le,le_rfl⟩),?_,?_,
    hM.symm.trans (he.trans hN)⟩
  · rw [← M.center]
    exact M.mono (mem_of_mem_nhds M.nhds) (hxJ ⟨hx.1.le,le_rfl⟩) hx.1
  · rw [← N.center]
    exact N.mono (mem_of_mem_nhds N.nhds) (hyJ ⟨hy.1.le,le_rfl⟩) hy.1

end LocalClockMatch

end IGBlueprint.Lib.N28_2
