import IGBlueprint.Lib.N62_4ProbeEvent
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N15_3Side

/-! The left-side probe test follows by actual reflection of the chordal
law. Its event remains a Borel property of the directed path. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N62_4

open N15_3 N5_4 N1_1

/-- The total reading is the eventual finite cumulative reading, so it
is exchanged by the existing reflected-word cumulative identity. -/
theorem total_swap (w : Word) (s : Side) : w.swap.total s=w.total s.opp := by
  obtain ⟨r,h₁,h₂⟩ := ((N5_2.eventually_cum_total w.swap s).and
    (N5_2.eventually_cum_total w s.opp)).exists
  exact h₁.symm.trans ((N5_4.cum_swap w s r).trans h₂)

/-- A genuine left probe strictly beyond all left vertices is strictly
overshot by an infinite ordinary chord with the indicated terminal weights. -/
theorem ae_left_chord_overshot {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready)
    {x : ℝ} (hx : x<0) (hfar : ∀ q∈w.left,x≤q.1) (hc : crit k<w.cum .left |x|)
    (hL : w.total .left<avoid k) (hR : -2<w.total .right) :
    ∀ᵐ c ∂chordal k w,c.finish=pole → realPt x∉c.trace ∧ ∃ y<x,realPt y∈c.trace := by
  have hfar' : ∀ q∈w.swap.right,q.1≤-x := by
    rintro _ hq
    change _∈w.left.map (fun p : ℝ×ℝ=>(-p.1,p.2)) at hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.1 hq
    exact neg_le_neg (hfar p hp)
  have hg := ae_chord_overshot hk (swap_ready w hw) (neg_pos.2 hx) hfar'
    (by rw [cum_swap_right,abs_neg]; exact hc)
    (by rw [total_swap]; exact hL) (by rw [total_swap]; exact hR)
  have hE : MeasurableSet {c : Curve | c.finish=pole → Overshot c (-x)} := by
    rw [show {c : Curve | c.finish=pole → Overshot c (-x)} =
      {c : Curve | c.finish=pole}ᶜ ∪ {c | Overshot c (-x)} by
      ext c; simp only [mem_setOf_eq,mem_union,mem_compl_iff,imp_iff_not_or]]
    exact N15_3.measurableSet_finish_pole.compl.union ((measurable_id.prodMk measurable_const) measurableSet_overshot)
  rw [chordal_swap hk.1 hw.1] at hg
  have hg' := (ae_map_iff (measurable_cmap iso_mirror).aemeasurable hE).1 hg
  filter_upwards [hg'] with c h hfin
  have hmirror : (cmap iso_mirror c).finish=pole := by rw [finish_cmap,hfin];rfl
  obtain ⟨hno,y,hy,ht⟩ := h hmirror
  refine ⟨?_,⟨-y,by linarith,?_⟩⟩
  · intro hxmem
    apply hno
    obtain ⟨t,ht,he⟩ := hxmem
    refine ⟨t,ht,?_⟩
    rw [N1_3.run_cmap iso_mirror c t,he,N5_4.mirror_realPt]
  ·
    obtain ⟨t,ht,he⟩ := ht
    refine ⟨t,ht,?_⟩
    apply N15_3S.mirror_injective
    have hz : mirror (c.run t)=realPt y := by
      rw [←N1_3.run_cmap iso_mirror c t]
      exact he
    rw [hz,N15_3S.mirror_realPt]

end IGBlueprint.Lib.N62_4
