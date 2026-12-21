import IGBlueprint.Lib.N4_1PassiveFlow
import InteractingSLE.Foundations.Loewner.Hull

/-! The usual normalized target-change map has the same separated
outer complement as the real-anchor inversion, up to a positive
affine homeomorphism. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
open InteractingSLE
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem targetChange_eq_anchor_affine {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ≠ (a : ℂ)) :
    Sec7.targetChange a z = affHomeo a ha (-1) (anchorMap a z) := by
  rw [coe_affHomeo,Sec7.targetChange,anchorMap,ofReal_neg,ofReal_one]
  field_simp [sub_ne_zero.mpr hz,sub_ne_zero.mpr hz.symm]
  ring

theorem right_anchor_wall_pos {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : x ∈ Ioo N.inner.r N.middle.r) : 0 < A.wall x := by
  have hx0 : 0 < x := hN.1.2.1.trans hx.1
  have hxmid : x ∈ N.middle.flat := ⟨hN.2.1.1.le.trans hx0.le,hx.2.le⟩
  have hxout : x ∈ N.outer.flat := Ioo_subset_Icc_self (contact_strict hN (cap_real_mem_closure hN.2.1 hxmid)).1
  have h0 : (0 : ℝ) ∈ N.outer.flat := ⟨hN.2.2.1.1.le,hN.2.2.1.2.1.le⟩
  have hw : A.wall 0 = 0 := by
    unfold Launch.wall
    rw [show realPt 0 = pt 0 by simp [realPt],hA.2.1]
    rfl
  rw [← hw]
  exact hA.2.2.2.2.2.2.2.2.1 h0 hxout hx0

theorem launch_target_hull_data {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : x ∈ Ioo N.inner.r N.middle.r) {c : Curve} (h0 : c.start = pt 0)
    (hc : c.trace ⊆ closure half) :
    let D := localCoord A.embed '' points N.outer.inside
    let K := H \ Sec7.targetChange (A.wall x) '' D
    IsHPHull K ∧ Disjoint (closure K)
      (insert 0 (closure (Sec7.targetChange (A.wall x) ''
        fillH (c.through (A.embed '' N.inner.edge.trace)).finiteTrace))) := by
  intro D K
  let a := A.wall x
  have ha : 0 < a := right_anchor_wall_pos hN hA hx
  let e := affHomeo a ha (-1)
  let E := anchorMap a '' D
  let A₀ := H \ E
  let C := (anchorMap a ∘ localCoord A.embed) '' closure (points N.inner.inside)
  have hD : D ⊆ H := by rintro z ⟨w,hw,rfl⟩; exact (embed_pt hA hw).2
  have hdE : Sec7.targetChange a '' D = e '' E := by
    change Sec7.targetChange a '' D = e '' (anchorMap a '' D)
    rw [image_image e (anchorMap a) D]
    apply EqOn.image_eq
    intro z hz
    have hzne : z ≠ (a : ℂ) := by
      intro he
      have hzH : 0 < z.im := hD hz
      rw [he,ofReal_im] at hzH
      exact lt_irrefl _ hzH
    exact targetChange_eq_anchor_affine ha hzne
  have hKeq : K = e '' A₀ := by
    change H \ Sec7.targetChange a '' D = e '' (H \ E)
    rw [hdE]
    exact (image_affHomeo_diff_H (x := -1) ha E).symm
  have hxmid : x ∈ N.middle.flat := ⟨hN.2.1.1.le.trans (hN.1.2.1.le.trans hx.1.le),hx.2.le⟩
  have hA₀ : IsHPHull A₀ := launch_retarget_hull hN hA (cap_real_mem_closure hN.2.1 hxmid)
  obtain ⟨hCc,hd⟩ := launch_retarget_closed_inner hN hA hx
  have hcd : Disjoint (closure A₀) C := hd
  have hd' := disjoint_image_of_injective e.injective hcd
  rw [e.image_closure,← hKeq] at hd'
  refine ⟨hKeq ▸ (hA₀.image_affHomeo (x := -1) ha),hd'.mono_right ?_⟩
  have hfill := (fillH_mono (launch_prefix_subset hN hA h0 hc)).trans (le_of_eq (launch_inner_fill hN hA))
  have hs : Sec7.targetChange a '' fillH (c.through (A.embed '' N.inner.edge.trace)).finiteTrace ⊆ e '' C := by
    rintro w ⟨z,hz,rfl⟩
    obtain ⟨y,hy,he⟩ := (hfill hz).1
    have hne := sub_ne_zero.mp (launch_anchor_sub_ne_zero hN hA hx y hy)
    refine ⟨anchorMap a z,⟨y,hy,?_⟩,?_⟩
    · change anchorMap a (localCoord A.embed y) = anchorMap a z
      rw [he]
    · exact (targetChange_eq_anchor_affine ha (he ▸ hne)).symm
  refine insert_subset_iff.2 ⟨?_,closure_minimal hs (hCc.image e.continuous).isClosed⟩
  refine ⟨anchorMap a 0,⟨0,?_,?_⟩,?_⟩
  · exact cap_real_mem_closure hN.1 (show 0 ∈ N.inner.flat from ⟨hN.1.1.le,hN.1.2.1.le⟩)
  · change anchorMap a (value (A.embed (pt 0))) = anchorMap a 0
    rw [hA.2.1]
    rfl
  · rw [← targetChange_eq_anchor_affine ha (by exact ofReal_ne_zero.2 ha.ne' |> Ne.symm)]
    simp [Sec7.targetChange]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.targetChange_eq_anchor_affine
#print axioms IGBlueprint.Lib.N4_1.right_anchor_wall_pos
#print axioms IGBlueprint.Lib.N4_1.launch_target_hull_data
