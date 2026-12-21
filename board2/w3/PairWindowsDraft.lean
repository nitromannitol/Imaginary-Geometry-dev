import IGBlueprint.Lib.N5_3PairCellGeometry
import IGBlueprint.Lib.N5_3PairSlit
import IGBlueprint.Lib.N5_3FixedPocketConditioning

set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N5_3
open IGBlueprint N6_6Region

def PairWindows (c y : Curve) (side : Side) := {U : Window // PairCell c y side (onSphere U)}

theorem pair_window_le {c y : Curve} {side : Side} (hc : c.Simple) (hy : Pasted c y side)
    (i : PairWindows c y side) : i.val ≤ pairWindow c y := by
  intro z hz
  change z ∈ points (pairWindow c y)
  rw [points_pairWindow]
  have h := (pairCell_region hc hy i.property).2.1 ⟨z,hz,rfl⟩
  exact ⟨(N1_1.pt_mem_half_iff.mp h.1),fun hn => h.2 hn.2⟩

theorem pair_windows_cover {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c) (hy : Pasted c y side) :
    points (pairWindow c y) = ⋃ i : PairWindows c y side, points i.val := by
  apply Subset.antisymm
  · intro z hz
    rw [points_pairWindow] at hz
    have hz' : pt z ∈ half \ (c.trace ∪ y.trace) := ⟨N4_5.pt_mem_half hz.1,fun hm => hz.2 ⟨hz.1,hm⟩⟩
    obtain ⟨D,hD,hzD⟩ := pairCell_cover hc hy hz'
    have hreg := pairCell_region hc.1 hy hD
    let U : Window := ⟨pt ⁻¹' D,hreg.1.1.preimage OnePoint.continuous_coe⟩
    have he : onSphere U = D := by
      refine image_preimage_eq_of_subset ?_
      exact (hreg.2.1.trans sdiff_subset).trans (image_subset_range _ _)
    exact mem_iUnion.2 ⟨⟨U,he.symm ▸ hD⟩,hzD⟩
  · exact iUnion_subset (pair_window_le hc.1 hy)

theorem pair_window_relclosed {c y : Curve} {side : Side} (hc : c.Simple) (hy : Pasted c y side)
    (i : PairWindows c y side) :
    closure (points i.val) ∩ points (pairWindow c y) ⊆ points i.val := by
  intro z hz
  have hcl : pt z ∈ closure (onSphere i.val) :=
    (OnePoint.continuous_coe.continuousOn (s := closure (points i.val))).image_closure (mem_image_of_mem pt hz.1)
  have hwin : pt z ∈ half \ (c.trace ∪ y.trace) := by
    have hh := hz.2
    rw [points_pairWindow] at hh
    exact ⟨N4_5.pt_mem_half hh.1,fun hm => hh.2 ⟨hh.1,hm⟩⟩
  obtain ⟨w,hw,he⟩ := (pairCell_region hc hy i.property).2.2 ⟨hcl,hwin⟩
  exact OnePoint.coe_injective he ▸ hw

theorem pair_windows_disjoint {c y : Curve} {side : Side} (hc : c.Simple) (hy : Pasted c y side) :
    Pairwise fun i j : PairWindows c y side => Disjoint (points i.val) (points j.val) := by
  intro i j hij
  rw [disjoint_left]
  intro z hzi hzj
  have hi := pairCell_region hc hy i.property
  have hj := pairCell_region hc hy j.property
  have hEq : onSphere i.val = onSphere j.val := by
    refine Subset.antisymm
      (hi.1.2.isPreconnected.subset_of_closure_inter_subset hj.1.1 ⟨pt z,⟨z,hzi,rfl⟩,z,hzj,rfl⟩ ?_)
      (hj.1.2.isPreconnected.subset_of_closure_inter_subset hi.1.1 ⟨pt z,⟨z,hzj,rfl⟩,z,hzi,rfl⟩ ?_)
    · exact (inter_subset_inter_right _ hi.2.1).trans hj.2.2
    · exact (inter_subset_inter_right _ hj.2.1).trans hi.2.2
  apply hij
  apply Subtype.ext
  apply SetLike.coe_injective
  exact Set.image_injective.mpr OnePoint.coe_injective hEq

/-- The common complement of the two paths has only countably many cells. -/
theorem countable_pair_windows {c y : Curve} {side : Side} (hc : c.Simple) (hy : Pasted c y side) :
    Countable (PairWindows c y side) := by
  classical
  obtain ⟨q,hq⟩ := TopologicalSpace.exists_dense_seq ℂ
  have h (i : PairWindows c y side) : ∃ n, q n ∈ points i.val := by
    obtain ⟨_,⟨z,hz,rfl⟩⟩ := (pairCell_region hc hy i.property).1.2.nonempty
    have hdense : Dense (range q) := hq
    obtain ⟨_,hmem,⟨n,rfl⟩⟩ := hdense.inter_open_nonempty (U := points i.val) i.val.isOpen ⟨z,hz⟩
    exact ⟨n,hmem⟩
  choose f hf using h
  refine Function.Injective.countable (f := f) ?_
  intro i j he
  by_contra hn
  exact disjoint_left.1 (pair_windows_disjoint hc hy hn) (hf i) (he.symm ▸ hf j)

/-- Each physical component in one order is the identical physical component
in the other order. -/
def pairWindowsEquiv {c y : Curve} {side : Side} (hc : c.Simple ∧ halfChord c)
    (hy : y.Simple ∧ halfChord y) (hcy : Pasted c y side) (hyc : Pasted y c side.opp) :
    PairWindows c y side ≃ PairWindows y c side.opp where
  toFun i := ⟨i.val,(pairCell_orders hc hy hcy hyc).1 i.property⟩
  invFun i := ⟨i.val,(pairCell_orders hc hy hcy hyc).2 i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end IGBlueprint.Lib.N5_3
