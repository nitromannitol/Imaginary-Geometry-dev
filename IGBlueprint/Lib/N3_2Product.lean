import IGBlueprint.Lib.N3_2Join

/-! The right pocket of the transported path is the image of its right
pocket in the input coordinates. The same order holds after reversal. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ComplexConjugate
namespace IGBlueprint.Lib.N3_2
open IGBlueprint QuantumZipper.CA

variable {c y r : Curve} {p b q : Pocket}

theorem product_chart (hc : Free c) (hy : Free y) (hp : N9_8.ispec c 1 p)
    (hb : N9_8.ispec y 1 b) (hq : N9_8.ispec (joinRight (c,y)) 1 q) :
    EqOn q.chart (p.chart ∘ b.chart) (closure half) := by
  rw [joinRight_eq hp hy.2.1] at hq
  have hs := positive_side hp
  have h := free_pasted hc.2.2 hc.1 hc.2.1 hp.1 hs hy.1 hy.2.1
  refine N6_6Compose.composite_chart hp h.2.1 (h.2.2.2.1 p hp.1 hs) ?_ ?_ hq
  · rw [(free_between hc.2.2 hc.1 hc.2.1 hp.1 hs h.2.1 h.1).2]
    exact inter_subset_left
  · rw [free_branch_inverse hc.2.2 hc.1 hc.2.1 hp.1 hs hy.1 hy.2.1,hs]
    exact hb

theorem closed_upper (hp : N9_8.ispec c 1 p)
    {w : ℂ} (hw : w ∈ Complex.slitPlane) (hi : 0 ≤ w.im) :
    pt w ∈ closure half ∧ p.chart (pt w) = pt (localCoord p.chart w) ∧
    0 ≤ (localCoord p.chart w).im := by
  rcases hi.eq_or_lt with he|ht
  · have hr := (Complex.mem_slitPlane_iff.mp hw).resolve_right (not_ne_iff.2 he.symm)
    obtain ⟨a,_,ha⟩ := real_positive hp hr
    have e : pt w = realPt w.re := congrArg pt
      (show w = (w.re : ℂ) from Complex.ext (by simp) (by simpa using he.symm))
    have hu : localCoord p.chart w = (a : ℂ) := by
      change value (p.chart (pt w)) = _
      rw [e,ha];rfl
    rw [e,ha,hu]
    exact ⟨N9_8.realPt_mem_closure_half _,rfl,by simp⟩
  exact ⟨subset_closure (N6_6.pt_mem_half ht),(upper_positive hp ht).2,
    (upper_positive hp ht).1.le⟩

theorem product_slit (hb : N9_8.ispec y 1 b)
    (he : EqOn q.chart (p.chart ∘ b.chart) (closure half)) :
    EqOn (schwarzReflect (localCoord q.chart))
      (schwarzReflect (localCoord p.chart) ∘ schwarzReflect (localCoord b.chart))
      Complex.slitPlane := by
  have H {w : ℂ} (hw : w ∈ Complex.slitPlane) (hi : 0 ≤ w.im) :
      localCoord q.chart w = localCoord p.chart (localCoord b.chart w) ∧
      0 ≤ (localCoord b.chart w).im := by
    obtain ⟨h,e,m⟩ := closed_upper hb hw hi
    refine ⟨?_,m⟩
    change value (q.chart (pt w)) = _
    rw [he h,Function.comp_apply,e];rfl
  intro z hz
  rw [Function.comp_apply]
  unfold schwarzReflect
  by_cases h : 0 ≤ z.im
  · have a := H hz h
    rw [if_pos h,if_pos h,if_pos a.2,a.1]
  · have hz' : 0 < (conj z).im := by simpa using lt_of_not_ge h
    have a := H (slit_of_upper hz') hz'.le
    have hneg : ¬ 0 ≤ (conj (localCoord b.chart (conj z))).im := by
      rw [Complex.conj_im]
      exact not_le.2 (neg_neg_of_pos (upper_positive hb hz').1)
    simp only [if_neg h,if_neg hneg,a.1,Complex.conj_conj]

theorem product_code (hc : Free c) (hy : Free y) (hr : Free (joinRight (c,y))) :
    diskCode (joinRight (c,y)) = N3_1.comp (diskCode c) (diskCode y) := by
  have h := product_slit hy.spec (product_chart hc hy hc.spec hy.spec hr.spec)
  apply Subtype.ext
  change (diskCode (joinRight (c,y))).val = (diskCode c).val ∘ (diskCode y).val
  rw [diskCode_eq hr hr.spec,diskCode_eq hc hc.spec,diskCode_eq hy hy.spec,
    ← padChart_comp (reflect_one hc.spec) (reflect_mem hy.spec)]
  funext z
  by_cases hz : z ∈ D
  · rw [padChart_at _ hz,padChart_at _ hz,h (toSlit_mem hz)]
  · exact (if_neg hz).trans (if_neg hz).symm

theorem reflected_product_code (hc : Free c) (hy : Free y) (hr : Free (joinRight (c,y))) :
    diskCode (starPath (joinRight (c,y))) =
      N3_1.comp (diskCode (starPath c)) (diskCode (starPath y)) := by
  have a := hr.star
  rw [joinRight_star hc hy] at a ⊢
  exact product_code hc.star hy.star a

end IGBlueprint.Lib.N3_2
