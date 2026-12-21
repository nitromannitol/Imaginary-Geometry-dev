import IGBlueprint.Lib.N4_1LaunchFilledCap
import InteractingSLE.Foundations.Loewner.CapacityEstimates

/-! The retargeted outer complement stays disjoint from the closed
filled hull of every compact prefix in the inner cap. -/
set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
open InteractingSLE
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem not_mem_closure_hdiff_of_halfball {D : Set ℂ} {y : ℂ} {ε : ℝ} (hε : 0 < ε)
    (hball : ball y ε ∩ H ⊆ D) : y ∉ closure (H \ D) := by
  intro h
  obtain ⟨w,hw,hD⟩ := mem_closure_iff.1 h _ isOpen_ball (mem_ball_self hε)
  exact hD.2 (hball ⟨hw,hD.1⟩)

theorem anchorMap_not_mem_closure_hdiff {D : Set ℂ} {a : ℝ} {y : ℂ}
    (hy : y ≠ (a : ℂ)) (h : y ∉ closure (H \ D)) :
    anchorMap a y ∉ closure (H \ anchorMap a '' D) := by
  intro hcl
  have hne : anchorMap a y ≠ 0 := by
    unfold anchorMap
    exact neg_ne_zero.mpr (inv_ne_zero (sub_ne_zero.mpr hy))
  have hc : ContinuousAt (anchorInv a) (anchorMap a y) :=
    continuousAt_const.sub (continuousAt_id.inv₀ hne)
  have hsub : anchorInv a '' (H \ anchorMap a '' D) ⊆ H \ D := by
    rintro w ⟨z,hz,rfl⟩
    refine ⟨anchorInv_upper _ hz.1,?_⟩
    intro hzD
    exact hz.2 ⟨anchorInv a z,hzD,anchorMap_anchorInv a z⟩
  have hi := closure_mono hsub (mem_closure_image hc hcl)
  rw [anchorInv_anchorMap] at hi
  exact h hi

theorem launch_inner_clear_outer {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {z : ℂ} (hz : z ∈ closure (points N.inner.inside)) :
    localCoord A.embed z ∉ closure (H \ localCoord A.embed '' points N.outer.inside) := by
  let D := localCoord A.embed '' points N.outer.inside
  have hzi : 0 ≤ z.im := closure_minimal
    (fun w hw => (show (0 : ℝ) < w.im from inside_le_hWin hN.1 hw).le)
    (isClosed_le continuous_const continuous_im) hz
  rcases hzi.eq_or_lt with hzero|hpos
  · have he : z = (z.re : ℂ) := Complex.ext (by simp) (by simpa using hzero.symm)
    have hm : (z.re : ℂ) ∈ closure (points N.middle.inside) := he ▸
      closure_mono (points_subset_of_onSphere hN.2.2.2.1.2.2.1) hz
    obtain ⟨ε,hε,hy,hb⟩ := launch_image_halfball hN hA hm
    rw [he,hy]
    exact not_mem_closure_hdiff_of_halfball hε hb
  · have hzo := closure_inner_upper_subset_outer hN hz hpos
    have hDo : IsOpen D := QuantumZipper.CA.isOpen_image_of_injOn' N.outer.inside.isOpen
      hA.2.2.2.2.2.2.1 (injOn_localCoord hA)
    obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.1 hDo _ ⟨z,hzo,rfl⟩
    exact not_mem_closure_hdiff_of_halfball hε (inter_subset_left.trans hb)

theorem launch_retarget_closed_inner {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : x ∈ Ioo N.inner.r N.middle.r) :
    let f := anchorMap (A.wall x) ∘ localCoord A.embed
    IsCompact (f '' closure (points N.inner.inside)) ∧
      Disjoint (closure (H \ anchorMap (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
        (f '' closure (points N.inner.inside)) := by
  intro f
  have hne : ∀ z ∈ closure (points N.inner.inside), localCoord A.embed z ≠ (A.wall x : ℂ) :=
    fun z hz => sub_ne_zero.mp (launch_anchor_sub_ne_zero hN hA hx z hz)
  refine ⟨(isCompact_closure_cap hN.1).image_of_continuousOn (launch_retarget_coordinate hN hA hx).1,?_⟩
  · refine Set.disjoint_left.2 ?_
    rintro y hy ⟨z,hz,rfl⟩
    exact anchorMap_not_mem_closure_hdiff (hne z hz) (launch_inner_clear_outer hN hA hz) hy

theorem launch_retarget_filled_disjoint {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : x ∈ Ioo N.inner.r N.middle.r) {P : Set ℂ}
    (hP : P ⊆ (anchorMap (A.wall x) ∘ localCoord A.embed) '' closure (points N.inner.inside)) :
    Disjoint (closure (H \ anchorMap (A.wall x) '' (localCoord A.embed '' points N.outer.inside)))
      (insert (anchorMap (A.wall x) 0) (closure (fillH P))) := by
  obtain ⟨hcompact,hdisj⟩ := launch_retarget_closed_inner hN hA hx
  apply hdisj.mono_right
  have hfill := (fillH_mono hP).trans (le_of_eq (launch_retarget_inner_fill hN hA hx))
  have hsubset : fillH P ⊆ (anchorMap (A.wall x) ∘ localCoord A.embed) '' closure (points N.inner.inside) :=
    hfill.trans inter_subset_left
  refine insert_subset_iff.2 ⟨?_,closure_minimal hsubset hcompact.isClosed⟩
  refine ⟨0,?_,?_⟩
  · exact cap_real_mem_closure hN.1 (show 0 ∈ N.inner.flat from ⟨hN.1.1.le,hN.1.2.1.le⟩)
  · change anchorMap (A.wall x) (value (A.embed (pt 0))) = anchorMap (A.wall x) 0
    rw [hA.2.1]
    rfl

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.not_mem_closure_hdiff_of_halfball
#print axioms IGBlueprint.Lib.N4_1.anchorMap_not_mem_closure_hdiff
#print axioms IGBlueprint.Lib.N4_1.launch_inner_clear_outer
#print axioms IGBlueprint.Lib.N4_1.launch_retarget_closed_inner
#print axioms IGBlueprint.Lib.N4_1.launch_retarget_filled_disjoint
