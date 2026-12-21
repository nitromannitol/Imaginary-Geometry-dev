import IGBlueprint.Lib.N4_1CapRetarget
import IGBlueprint.Lib.N4_1FlatImage
import IGBlueprint.Lib.N7_1Curve
import IGBlueprint.Lib.N4_1FlatL
import IGBlueprint.Lib.SphereRiemann
import InteractingSLE.GFF.LocalSets.Prop38Geom

/-! The cap is simply connected and its buffered middle base has a
point outside the closed inner cap. This fixes a retargeting point
before observing a path up to the inner edge. -/
set_option autoImplicit false
noncomputable section
open Set Topology Metric Complex
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE
open IGBlueprint.Lib.SphereTopology IGBlueprint.Lib.SphereRiemann

theorem cap_edge_finite {C : Cap} (hC : C.valid) : pole ∉ C.edge.trace := by
  rintro ⟨u,hu,he⟩
  rcases hu.1.eq_or_lt with rfl|h0
  · exact OnePoint.infty_ne_coe (C.l : ℂ) (he.symm.trans hC.2.2.2.1)
  rcases hu.2.eq_or_lt with rfl|h1
  · exact OnePoint.infty_ne_coe (C.r : ℂ) (he.symm.trans hC.2.2.2.2.1)
  obtain ⟨w,hw,hw'⟩ := hC.2.2.1.1.2.1 ⟨u,⟨h0,h1⟩,rfl⟩
  exact OnePoint.infty_ne_coe w (he.symm.trans hw'.symm)

theorem cap_simplyConnected {C : Cap} (hC : C.valid) : IsSimplyConnected (points C.inside) := by
  let S : Set ℂ := pt ⁻¹' C.edge.trace
  have hp := cap_edge_finite hC
  have hSc : IsClosed S := (isCompact_trace _).isClosed.preimage OnePoint.continuous_coe
  have htr : IsConnected C.edge.trace := by
    rw [N7_1C.trace_eq_range]
    exact isConnected_range C.edge.rep.continuous
  have hSp : IsPreconnected S := (isConnected_preimage_pt htr hp).isPreconnected
  have hSx : (C.l : ℂ) ∈ S := by
    change realPt C.l ∈ C.edge.trace
    rw [← hC.2.2.2.1]
    exact ⟨0,unitInterval.zero_mem,rfl⟩
  have hun := LocalSets.not_isBounded_of_isPreconnected_union_real
    (hSp.union (C.l : ℂ) hSx (by simp)
      (convex_hyperplane (f := fun z : ℂ => z.im) Complex.imLm.isLinear 0).isPreconnected)
  obtain ⟨z,hz,he⟩ := hC.2.2.2.2.2.1
  obtain ⟨y,hy,rfl⟩ := hz.1
  have hp' : pole ∉ connectedComponentIn (half \ C.edge.trace) (pt y) := by
    intro h
    obtain ⟨v,hv,hv'⟩ := ((connectedComponentIn_subset _ _ h).1)
    exact OnePoint.coe_ne_infty v hv'
  have hcomp := preimage_pt_connectedComponentIn hp'
  have hpt : Function.Injective pt := OnePoint.coe_injective
  have hpre : pt ⁻¹' (half \ C.edge.trace) = H \ S := by
    rw [preimage_sdiff]
    change pt ⁻¹' (pt '' H) \ S = H \ S
    rw [preimage_image_eq _ hpt]
  have hmain : points C.inside = connectedComponentIn (H \ S) y := by
    rw [← hpre,← hcomp,← he,onSphere,preimage_image_eq _ hpt]
  rw [hmain]
  exact LocalSets.isSimplyConnected_connectedComponentIn_compl
    (QuantumZipper.isOpen_H.sdiff hSc) hun ⟨hy,hz.2⟩

theorem cap_real_mem_closure {C : Cap} (hC : C.valid) {x : ℝ} (hx : x ∈ C.flat) :
    (x : ℂ) ∈ closure (points C.inside) := by
  rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
  exact realPt_mem_closure hC hx

theorem cap_real_mem_flat_of_closure {C : Cap} (hC : C.valid) {x : ℝ}
    (hx : (x : ℂ) ∈ closure (points C.inside)) : x ∈ C.flat := by
  have h : realPt x ∈ closure (onSphere C.inside) :=
    map_mem_closure (f := ((↑) : ℂ → OnePoint ℂ)) OnePoint.continuous_coe hx (mapsTo_image _ _)
  rw [closure_eq_self_union_frontier,frontier_of_valid hC] at h
  rcases h with hin|hE|⟨y,hy,hxy⟩
  · exact absurd hin (real_not_onSphere_cap hC x)
  · obtain ⟨u,hu,he⟩ := hE
    rcases hu.1.eq_or_lt with rfl|h0
    · have heq : C.l = x := Complex.ofReal_injective (OnePoint.coe_injective (hC.2.2.2.1.symm.trans he))
      rw [← heq]
      exact left_mem_Icc.2 (hC.1.le.trans hC.2.1.le)
    rcases hu.2.eq_or_lt with rfl|h1
    · have heq : C.r = x := Complex.ofReal_injective (OnePoint.coe_injective (hC.2.2.2.2.1.symm.trans he))
      rw [← heq]
      exact right_mem_Icc.2 (hC.1.le.trans hC.2.1.le)
    have hhalf := hC.2.2.1.1.2.1 ⟨u,⟨h0,h1⟩,he⟩
    obtain ⟨z,hz,hzx⟩ := hhalf
    have heq : z = (x : ℂ) := OnePoint.coe_injective hzx
    rw [heq] at hz
    exact absurd (show 0 < (x : ℂ).im from hz) (by simp)
  · rwa [Complex.ofReal_injective (OnePoint.coe_injective hxy)] at hy

theorem exists_buffer_anchor {N : Nest} (hN : N.valid) :
    ∃ x : ℝ, (x : ℂ) ∈ closure (points N.middle.inside) ∧
      (x : ℂ) ∉ closure (points N.inner.inside) := by
  let x := (N.middle.l + N.inner.l)/2
  have hgap := hN.2.2.2.1.1
  have hleft : N.middle.l < x := by dsimp [x]; linarith
  have hright : x < N.inner.l := by dsimp [x]; linarith
  have hmid : x ∈ N.middle.flat := by
    exact ⟨hleft.le,hright.le.trans (hN.1.1.le.trans hN.2.1.2.1.le)⟩
  exact ⟨x,cap_real_mem_closure hN.2.1 hmid,
    fun h => (not_le_of_gt hright) (cap_real_mem_flat_of_closure hN.1 h).1⟩

/-- In either actual launch coordinate, the complement of the common
outer cap becomes a bounded half-plane hull at a buffered real anchor. -/
theorem launch_retarget_hull {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : (x : ℂ) ∈ closure (points N.middle.inside)) :
    IsHPHull (H \ anchorMap (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) := by
  let f := localCoord A.embed
  let D := f '' points N.outer.inside
  have hf : DifferentiableOn ℂ f (points N.outer.inside) := hA.2.2.2.2.2.2.1
  have hi : InjOn f (points N.outer.inside) := injOn_localCoord hA
  have hm : MapsTo f (points N.outer.inside) H := fun z hz => (embed_pt hA hz).2
  have hD : D ⊆ H := hm.image_subset
  have hDo : IsOpen D := QuantumZipper.CA.isOpen_image_of_injOn' N.outer.inside.isOpen hf hi
  have hb : SupercriticalConformalCovariance.IsConformalBijection f (points N.outer.inside) D :=
    ⟨hf,hi.bijOn_image⟩
  have hDc : IsSimplyConnected D :=
    isSimplyConnected_of_isConformalBijection N.outer.inside.isOpen hb
      (cap_simplyConnected hN.2.2.1)
  obtain ⟨ε,hε,he,hball⟩ := launch_image_halfball hN hA hx
  exact anchorMap_hull hD hDo hDc hε hball

theorem exists_common_retarget_anchor {N : Nest} {A B : Launch}
    (hN : N.valid) (hA : A.valid N) (hB : B.valid N) :
    ∃ x : ℝ, (x : ℂ) ∈ closure (points N.middle.inside) ∧
      (x : ℂ) ∉ closure (points N.inner.inside) ∧
      IsHPHull (H \ anchorMap (A.wall x) '' (localCoord A.embed '' points N.outer.inside)) ∧
      IsHPHull (H \ anchorMap (B.wall x) '' (localCoord B.embed '' points N.outer.inside)) := by
  obtain ⟨x,hx,houtside⟩ := exists_buffer_anchor hN
  exact ⟨x,hx,houtside,launch_retarget_hull hN hA hx,launch_retarget_hull hN hB hx⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.cap_simplyConnected
#print axioms IGBlueprint.Lib.N4_1.exists_buffer_anchor

#print axioms IGBlueprint.Lib.N4_1.launch_retarget_hull
#print axioms IGBlueprint.Lib.N4_1.exists_common_retarget_anchor
