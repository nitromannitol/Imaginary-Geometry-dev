import IGBlueprint.Lib.N4_1CapAnchor
import IGBlueprint.Lib.N4_1Mean
import Mathlib.Order.Interval.Set.Infinite

/-! A buffered real retargeting anchor stays uniformly away from all
prefixes stopped at the inner edge, in each actual launch coordinate. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Complex
namespace IGBlueprint.Lib.N4_1
open IGBlueprint

theorem launch_anchor_clearance {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : (x : ℂ) ∈ closure (points N.middle.inside))
    (houtside : (x : ℂ) ∉ closure (points N.inner.inside)) :
    ∃ ε > 0, ∀ z : ℂ,
      pt z ∈ A.embed '' closure (onSphere N.inner.inside) →
      ε ≤ ‖z - (A.wall x : ℂ)‖ := by
  have hout : realPt x ∈ closure (onSphere N.outer.inside) :=
    closure_mono hN.2.2.2.2.2.2.1
      (map_mem_closure (f := ((↑) : ℂ → OnePoint ℂ)) OnePoint.continuous_coe hx (mapsTo_image _ _))
  have hin : realPt x ∉ closure (onSphere N.inner.inside) := by
    intro hi
    apply houtside
    rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
    exact hi
  have hflat := (contact_strict hN hx).1
  have hw : A.embed (realPt x) = realPt (A.wall x) :=
    hA.2.2.2.2.2.2.2.2.2 _ ⟨hflat.1.le,hflat.2.le⟩
  let K := pt ⁻¹' (A.embed '' closure (onSphere N.inner.inside))
  have hKc : IsClosed K := (isCompact_F hN hA).isClosed.preimage OnePoint.continuous_coe
  have hn : (A.wall x : ℂ) ∉ K := by
    rintro ⟨y,hy,he⟩
    have hEq : A.embed y = A.embed (realPt x) := he.trans hw.symm
    have hyx := hA.2.2.2.1 (closure_inner_subset hN hy) hout hEq
    exact hin (hyx ▸ hy)
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.1 hKc.isOpen_compl _ hn
  refine ⟨ε,hε,fun z hz => ?_⟩
  by_contra! hlt
  exact hb (by rwa [mem_ball,dist_eq_norm]) hz

theorem launch_prefix_retarget_bound {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {x : ℝ} (hx : (x : ℂ) ∈ closure (points N.middle.inside))
    (houtside : (x : ℂ) ∉ closure (points N.inner.inside)) :
    ∃ R > 0, ∀ c : Curve, c.start = pt 0 → c.trace ⊆ closure half →
      ∀ z : ℂ, pt z ∈ (c.through (A.embed '' N.inner.edge.trace)).trace →
      ‖anchorMap (A.wall x) z‖ ≤ R := by
  obtain ⟨ε,hε,hclear⟩ := launch_anchor_clearance hN hA hx houtside
  refine ⟨ε⁻¹,inv_pos.2 hε,fun c hc ht z hz => ?_⟩
  have h := hclear z (segment_trace_subset hN hA hc ht hz)
  unfold anchorMap
  rw [norm_neg,norm_inv]
  exact (inv_le_inv₀ (hε.trans_le h) hε).2 h

/-- A common passive anchor can be chosen to the right of the closed
inner cap. Its two launch coordinates are positive and neither is a
force site. -/
theorem exists_right_passive_anchor {N : Nest} {A B : Launch} {q : ℝ}
    (hN : N.valid) (hA : A.valid N) (hB : B.valid N) (hAB : A.matchesOn N q B) :
    ∃ x : ℝ, (x : ℂ) ∈ closure (points N.middle.inside) ∧
      (x : ℂ) ∉ closure (points N.inner.inside) ∧
      0 < A.wall x ∧ 0 < B.wall x ∧
      A.wall x ∉ A.word.marks ∧ B.wall x ∉ B.word.marks := by
  let I := Ioo N.inner.r N.middle.r
  have hgap : N.inner.r < N.middle.r := hN.2.2.2.1.2.1
  have hIout : I ⊆ Ioo N.outer.l N.outer.r := by
    intro x hx
    exact ⟨hN.2.2.1.1.trans (hN.1.2.1.trans hx.1),
      hx.2.trans hN.2.2.2.2.2.1⟩
  let F := {x | x ∈ I ∧ A.wall x ∈ A.word.marks}
  have hF : F.Finite := by
    refine Set.Finite.of_finite_image (f := A.wall) ((marks_finite A.word).subset ?_) ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    · intro x hx y hy hxy
      exact hA.2.2.2.2.2.2.2.2.1.injOn
        (Ioo_subset_Icc_self (hIout hx.1)) (Ioo_subset_Icc_self (hIout hy.1)) hxy
  have hex : ∃ x ∈ I, x ∉ F := by
    by_contra! h
    exact (Ioo_infinite hgap) (hF.subset h)
  obtain ⟨x,hx,hxF⟩ := hex
  have hxA : A.wall x ∉ A.word.marks := fun h => hxF ⟨hx,h⟩
  have hxB : B.wall x ∉ B.word.marks := fun h => hxA ((hAB x (hIout hx)).1.mpr h)
  have hx0 : 0 < x := hN.1.2.1.trans hx.1
  have hmid : x ∈ N.middle.flat := ⟨hN.2.1.1.le.trans hx0.le,hx.2.le⟩
  have h0 : 0 ∈ N.outer.flat := ⟨hN.2.2.1.1.le,hN.2.2.1.2.1.le⟩
  have hxOut : x ∈ N.outer.flat := Ioo_subset_Icc_self (hIout hx)
  have hwA : A.wall 0 = 0 := by
    unfold Launch.wall
    rw [show realPt 0 = pt 0 by simp [realPt],hA.2.1]
    rfl
  have hwB : B.wall 0 = 0 := by
    unfold Launch.wall
    rw [show realPt 0 = pt 0 by simp [realPt],hB.2.1]
    rfl
  refine ⟨x,cap_real_mem_closure hN.2.1 hmid,?_,?_,?_,hxA,hxB⟩
  · exact fun h => (not_le_of_gt hx.1) (cap_real_mem_flat_of_closure hN.1 h).2
  · rw [← hwA]
    exact hA.2.2.2.2.2.2.2.2.1 h0 hxOut hx0
  · rw [← hwB]
    exact hB.2.2.2.2.2.2.2.2.1 h0 hxOut hx0

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.launch_anchor_clearance
#print axioms IGBlueprint.Lib.N4_1.launch_prefix_retarget_bound
#print axioms IGBlueprint.Lib.N4_1.exists_right_passive_anchor
