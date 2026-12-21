import InteractingSLE.Foundations.Loewner.CapacityEstimates
import IGBlueprint.Lib.N4_1CapImageFill
import IGBlueprint.Lib.N4_1AnchorClearance

/-! The actual retargeted inner cap is filled. The outer complement
stays away from its compact image, uniformly through the observed
prefix and its swallowed components. -/
set_option autoImplicit false
noncomputable section
open Set Topology Complex Metric
open InteractingSLE
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem launch_inner_pt_closure {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {z : ℂ} (hz : z ∈ closure (points N.inner.inside)) :
    pt (localCoord A.embed z) = A.embed (pt z) := by
  exact (embed_eq_pt_value hA (closure_inner_subset hN
    (map_mem_closure (f := pt) OnePoint.continuous_coe hz (mapsTo_image _ _)))).symm

theorem launch_closed_inner_coordinate {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) :
    ContinuousOn (localCoord A.embed) (closure (points N.inner.inside)) ∧
    InjOn (localCoord A.embed) (closure (points N.inner.inside)) := by
  have hpt : MapsTo pt (closure (points N.inner.inside)) (closure (onSphere N.outer.inside)) :=
    fun z hz => closure_inner_subset hN (map_mem_closure (f := pt) OnePoint.continuous_coe hz (mapsTo_image _ _))
  refine ⟨?_,?_⟩
  · intro z hz
    have hc : ContinuousAt value (A.embed (pt z)) := by
      rw [← launch_inner_pt_closure hN hA hz]
      exact N1_1.continuousAt_value _
    have hf : ContinuousWithinAt (A.embed ∘ pt) (closure (points N.inner.inside)) z :=
      (hA.2.2.1.comp OnePoint.continuous_coe.continuousOn hpt) z hz
    exact ContinuousAt.comp_continuousWithinAt (f := A.embed ∘ pt) (g := value) hc hf
  · intro z hz w hw he
    apply OnePoint.coe_injective
    apply hA.2.2.2.1 (hpt hz) (hpt hw)
    rw [← launch_inner_pt_closure hN hA hz,← launch_inner_pt_closure hN hA hw,he]

theorem closure_inner_upper_subset_outer {N : Nest} (hN : N.valid) {z : ℂ}
    (hz : z ∈ closure (points N.inner.inside)) (hzH : z ∈ H) : z ∈ points N.outer.inside := by
  have hpt : pt z ∈ closure (onSphere N.inner.inside) :=
    map_mem_closure (f := pt) OnePoint.continuous_coe hz (mapsTo_image _ _)
  have hm : pt z ∈ closure (onSphere N.middle.inside) := closure_mono hN.2.2.2.1.2.2.1 hpt
  have ho : pt z ∈ closure (onSphere N.outer.inside) := closure_mono hN.2.2.2.2.2.2.1 hm
  rw [closure_eq_self_union_frontier,frontier_of_valid hN.2.2.1] at ho
  rcases ho with ⟨w,hw,hwe⟩|he|⟨r,hr,hre⟩
  · exact OnePoint.coe_injective hwe ▸ hw
  · exact absurd he (Set.disjoint_left.1 hN.2.2.2.2.2.2.2 hm)
  · have heq : (r : ℂ) = z := OnePoint.coe_injective hre
    have h : 0 < z.im := hzH
    rw [← heq,ofReal_im] at h
    exact (lt_irrefl _ h).elim

theorem anchorMap_real (a x : ℝ) : anchorMap a (x : ℂ) = ((-(x-a)⁻¹ : ℝ) : ℂ) := by
  simp only [anchorMap,ofReal_neg,ofReal_inv,ofReal_sub]

theorem anchorMap_order {a : ℝ} : StrictMonoOn (fun x : ℝ => (anchorMap a (x : ℂ)).re) (Iio a) := by
  intro x hx y hy hxy
  change (anchorMap a (x : ℂ)).re < (anchorMap a (y : ℂ)).re
  rw [anchorMap_real,anchorMap_real,ofReal_re,ofReal_re]
  exact neg_lt_neg ((inv_lt_inv_of_neg (sub_neg.mpr hy) (sub_neg.mpr hx)).2 (sub_lt_sub_right hxy a))

theorem launch_anchor_sub_ne_zero {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : x ∈ Ioo N.inner.r N.middle.r) :
    ∀ z ∈ closure (points N.inner.inside), localCoord A.embed z - (A.wall x : ℂ) ≠ 0 := by
  have hxmid : x ∈ N.middle.flat := ⟨hN.2.1.1.le.trans (hN.1.2.1.le.trans hx.1.le),hx.2.le⟩
  have hxcl := cap_real_mem_closure hN.2.1 hxmid
  have hxnot : (x : ℂ) ∉ closure (points N.inner.inside) := fun h =>
    (not_le_of_gt hx.1) (cap_real_mem_flat_of_closure hN.1 h).2
  obtain ⟨ε,hε,hεclear⟩ := launch_anchor_clearance hN hA hxcl hxnot
  intro z hz hzero
  have hp : pt (localCoord A.embed z) ∈ A.embed '' closure (onSphere N.inner.inside) :=
    ⟨pt z, map_mem_closure (f := pt) OnePoint.continuous_coe hz (mapsTo_image _ _), (launch_inner_pt_closure hN hA hz).symm⟩
  have hn := hεclear _ hp
  rw [hzero,norm_zero] at hn
  exact (not_le_of_gt hε) hn

theorem launch_retarget_coordinate {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : x ∈ Ioo N.inner.r N.middle.r) :
    let f := anchorMap (A.wall x) ∘ localCoord A.embed
    ContinuousOn f (closure (points N.inner.inside)) ∧ InjOn f (closure (points N.inner.inside)) := by
  intro f
  obtain ⟨hc,hi⟩ := launch_closed_inner_coordinate hN hA
  refine ⟨?_,(anchorMap_injective _).injOn.comp hi (mapsTo_univ _ _)⟩
  intro z hz
  have ha : ContinuousAt (anchorMap (A.wall x)) (localCoord A.embed z) :=
    ((continuousAt_id.sub continuousAt_const).inv₀ (launch_anchor_sub_ne_zero hN hA hx z hz)).neg
  exact ha.comp_continuousWithinAt (hc z hz)

theorem launch_retarget_inner_fill {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : x ∈ Ioo N.inner.r N.middle.r) :
    let f := anchorMap (A.wall x) ∘ localCoord A.embed
    fillH (f '' closure (points N.inner.inside)) = f '' closure (points N.inner.inside) ∩ H := by
  intro f
  have hxmid : x ∈ N.middle.flat := ⟨hN.2.1.1.le.trans (hN.1.2.1.le.trans hx.1.le),hx.2.le⟩
  have hxcl := cap_real_mem_closure hN.2.1 hxmid
  obtain ⟨hc,hi⟩ := launch_retarget_coordinate hN hA hx
  have hd : DifferentiableOn ℂ f (points N.inner.inside) :=
    (anchorMap_differentiableOn _).comp (hA.2.2.2.2.2.2.1.mono (inner_subset_outer hN))
      (fun z hz => (embed_pt hA (inner_subset_outer hN hz)).2)
  have hfH : MapsTo f (points N.inner.inside) H := fun z hz =>
    anchorMap_upper _ (embed_pt hA (inner_subset_outer hN hz)).2
  have hflatOut : ∀ y ∈ N.inner.flat, y ∈ N.outer.flat := fun y hy =>
    Ioo_subset_Icc_self (flat_mem_outer hN hy)
  have hxout : x ∈ N.outer.flat := Ioo_subset_Icc_self (contact_strict hN hxcl).1
  refine cap_image_fill hN.1 hc hi hd hfH ?_ ?_ ?_
  · intro z hz
    have hzH : z ∈ H := by
      obtain ⟨w,hw,he⟩ := hN.1.2.2.1.1.2.1 hz
      exact OnePoint.coe_injective he ▸ hw
    have hzcl : z ∈ closure (points N.inner.inside) := by
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
      change pt z ∈ closure (onSphere N.inner.inside)
      apply frontier_subset_closure
      rw [frontier_of_valid hN.1]
      exact Or.inl (image_mono Ioo_subset_Icc_self hz)
    exact anchorMap_upper _ (embed_pt hA (closure_inner_upper_subset_outer hN hzcl hzH)).2
  · intro y hy
    change anchorMap (A.wall x) (localCoord A.embed y) = ((anchorMap (A.wall x) (localCoord A.embed y)).re : ℂ)
    rw [localCoord_real hA (hflatOut y hy),anchorMap_real,ofReal_re]
  · intro y hy z hz hyz
    have hmono := hA.2.2.2.2.2.2.2.2.1
    have hyx : A.wall y < A.wall x := hmono (hflatOut y hy) hxout (hy.2.trans_lt hx.1)
    have hzx : A.wall z < A.wall x := hmono (hflatOut z hz) hxout (hz.2.trans_lt hx.1)
    change (anchorMap (A.wall x) (localCoord A.embed y)).re < (anchorMap (A.wall x) (localCoord A.embed z)).re
    rw [localCoord_real hA (hflatOut y hy),localCoord_real hA (hflatOut z hz)]
    exact anchorMap_order hyx hzx (hmono (hflatOut y hy) (hflatOut z hz) hyz)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.launch_inner_pt_closure
#print axioms IGBlueprint.Lib.N4_1.launch_closed_inner_coordinate
#print axioms IGBlueprint.Lib.N4_1.closure_inner_upper_subset_outer
#print axioms IGBlueprint.Lib.N4_1.anchorMap_real
#print axioms IGBlueprint.Lib.N4_1.anchorMap_order
#print axioms IGBlueprint.Lib.N4_1.launch_retarget_inner_fill
#print axioms IGBlueprint.Lib.N4_1.launch_anchor_sub_ne_zero
#print axioms IGBlueprint.Lib.N4_1.launch_retarget_coordinate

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
