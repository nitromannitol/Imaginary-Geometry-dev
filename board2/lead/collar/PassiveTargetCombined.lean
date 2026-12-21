import InteractingSLE.Foundations.Loewner.Hull
import IGBlueprint.Lib.N4_1CapImageRate
import InteractingSLE.Spec.ZhanGT4.D9Clear
import InteractingSLE.WangWu.ReverseContactBdryChart
import InteractingSLE.Spec.Zhan.TargetChangeProcessPullHull

/-! The passive right anchor follows an unswallowed real Loewner
flow throughout each stopped prefix, without a distinct-word or
nonzero-weight premise. -/
set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex Filter
open scoped NNReal ENNReal
open InteractingSLE
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem launch_inner_edge_upper {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {z : ℂ} (hz : pt z ∈ N.inner.edge.openTrace) : localCoord A.embed z ∈ H := by
  have hzH : z ∈ H := by
    obtain ⟨w,hw,he⟩ := hN.1.2.2.1.1.2.1 hz
    exact OnePoint.coe_injective he ▸ hw
  have hzcl : z ∈ closure (points N.inner.inside) := by
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
    change pt z ∈ closure (onSphere N.inner.inside)
    apply frontier_subset_closure
    rw [frontier_of_valid hN.1]
    exact Or.inl (image_mono Ioo_subset_Icc_self hz)
  exact (embed_pt hA (closure_inner_upper_subset_outer hN hzcl hzH)).2

theorem launch_inner_fill {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) :
    fillH (localCoord A.embed '' closure (points N.inner.inside)) =
      localCoord A.embed '' closure (points N.inner.inside) ∩ H := by
  obtain ⟨hc,hi⟩ := launch_closed_inner_coordinate hN hA
  have hflat : ∀ y ∈ N.inner.flat, y ∈ N.outer.flat := fun y hy =>
    Ioo_subset_Icc_self (flat_mem_outer hN hy)
  refine cap_image_fill hN.1 hc hi (hA.2.2.2.2.2.2.1.mono (inner_subset_outer hN))
    (fun z hz => (embed_pt hA (inner_subset_outer hN hz)).2) (fun z hz => launch_inner_edge_upper hN hA hz) ?_ ?_
  · intro y hy
    rw [localCoord_real hA (hflat y hy),ofReal_re]
  · intro y hy z hz hyz
    change (localCoord A.embed y).re < (localCoord A.embed z).re
    rw [localCoord_real hA (hflat y hy),localCoord_real hA (hflat z hz),ofReal_re,ofReal_re]
    exact hA.2.2.2.2.2.2.2.2.1 (hflat y hy) (hflat z hz) hyz

theorem launch_prefix_subset {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {c : Curve} (h0 : c.start = pt 0) (hc : c.trace ⊆ closure half) :
    (c.through (A.embed '' N.inner.edge.trace)).finiteTrace ⊆
      localCoord A.embed '' closure (points N.inner.inside) := by
  intro z hz
  obtain ⟨y,hy,he⟩ := segment_trace_subset hN hA h0 hc hz
  have hp : y ≠ pole := fun h => hN.1.2.2.2.2.2.2.2 (h ▸ hy)
  rcases e : y with _ | w
  · exact absurd e hp
  · rw [e] at hy he
    have hw : w ∈ closure (points N.inner.inside) := by
      rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
      exact hy
    exact ⟨w,hw,OnePoint.coe_injective ((launch_inner_pt_closure hN hA hw).trans he)⟩

theorem launch_anchor_off_filled_prefix {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : x ∈ Ioo N.inner.r N.middle.r) {c : Curve} (h0 : c.start = pt 0)
    (hc : c.trace ⊆ closure half) :
    (A.wall x : ℂ) ∉ closure (fillH (c.through (A.embed '' N.inner.edge.trace)).finiteTrace) := by
  have hKc := (isCompact_closure_cap hN.1).image_of_continuousOn (launch_closed_inner_coordinate hN hA).1
  have hfill := (fillH_mono (launch_prefix_subset hN hA h0 hc)).trans (le_of_eq (launch_inner_fill hN hA))
  intro h
  obtain ⟨z,hz,he⟩ := closure_minimal (hfill.trans inter_subset_left) hKc.isClosed h
  exact launch_anchor_sub_ne_zero hN hA hx z hz (sub_eq_zero.mpr he)

theorem exists_passive_pullData {W : ℝ → ℝ} (hW : Continuous W) (hW0 : W 0 = 0)
    {a : ℝ} (ha : 0 < a) {T : ℝ≥0} (hd : (a : ℂ) ∉ closure (QuantumZipper.fwdHull W T)) :
    ∃ vk : ℝ≥0 → ℝ, Zhan.Retarget.PullData (fun t => W t) vk a (T : ℝ≥0∞) ∧
      ContinuousOn vk (Icc 0 T) ∧ ∀ t ≤ T, W t < vk t := by
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hd
  have hdisj : Disjoint (ball (a : ℂ) r) (QuantumZipper.fwdHull W T) :=
    Set.disjoint_left.2 fun z hz h => hball hz (subset_closure h)
  obtain ⟨v,hv⟩ := ZhanGT4.exists_isForwardSol_of_disjoint_ball_gen hW (by rw [hW0]; exact ha.ne') T.coe_nonneg hr hdisj
  have hp := WangWu.isPosSol_of_isForwardSol hW hW0 ha hv
  let vk : ℝ≥0 → ℝ := fun t => (v t).re + W t
  have hvc : ContinuousOn (fun t : ℝ => (v t).re + W t) (Icc 0 (T : ℝ)) := hp.1.add hW.continuousOn
  have hkcont : ContinuousOn vk (Icc 0 T) := hvc.comp NNReal.continuous_coe.continuousOn
    (fun t ht => ⟨t.coe_nonneg,by exact_mod_cast ht.2⟩)
  have hkpos : ∀ t ≤ T, W t < vk t := fun t ht => by
    have h := (hp.2 t ⟨t.coe_nonneg,by exact_mod_cast ht⟩).1
    change W t < (v t).re + W t
    linarith
  refine ⟨vk,⟨ha,hW0,?_,?_⟩,hkcont,hkpos⟩
  · intro S hS hST
    have hST' : S ≤ (T : ℝ) := by
      have hnn : S.toNNReal < T := ENNReal.coe_lt_coe.1 hST
      exact (Real.toNNReal_le_iff_le_coe.1 hnn.le)
    refine ⟨hS,?_,?_,?_⟩
    · exact (hW.comp (NNReal.continuous_coe.comp continuous_real_toNNReal)).continuousOn
    · exact hkcont.comp continuous_real_toNNReal.continuousOn fun s hs => ⟨bot_le,Real.toNNReal_le_iff_le_coe.2 (hs.2.trans hST')⟩
    · intro s hs
      exact sub_pos.mpr (hkpos s.toNNReal (Real.toNNReal_le_iff_le_coe.2 (hs.2.trans hST')))
  · intro t ht
    have htT : t ≤ T := (ENNReal.coe_lt_coe.1 ht).le
    have he := (hp.2 t ⟨t.coe_nonneg,by exact_mod_cast htT⟩).2
    change (v t).re = a - W t + ∫ r in (0 : ℝ)..t, 2 / (v r).re at he
    have hi : ∫ s in (0 : ℝ)..t, 2 / (vk s.toNNReal - W s.toNNReal) = ∫ s in (0 : ℝ)..t, 2 / (v s).re := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le t.coe_nonneg] at hs
      simp only [vk,add_sub_cancel_right,Real.coe_toNNReal _ hs.1]
    change (v t).re + W t = _
    rw [hi,he]
    ring

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.launch_inner_edge_upper
#print axioms IGBlueprint.Lib.N4_1.launch_inner_fill
#print axioms IGBlueprint.Lib.N4_1.launch_prefix_subset
#print axioms IGBlueprint.Lib.N4_1.launch_anchor_off_filled_prefix
#print axioms IGBlueprint.Lib.N4_1.exists_passive_pullData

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
