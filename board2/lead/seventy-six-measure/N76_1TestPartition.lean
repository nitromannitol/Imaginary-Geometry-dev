import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.Algebra.Support

/-! A compactly supported nonnegative continuous test can be split into
finitely many nonnegative tests subordinate to a given open cover. This
permits spatially varying circle radii on a fixed sample. -/

set_option autoImplicit false
noncomputable section

open Set Topology
open scoped BigOperators

namespace IGBlueprint.Lib.N76_1TestPartition

variable {X : Type*} [TopologicalSpace X] [T2Space X] [NormalSpace X] [ParacompactSpace X]

theorem exists_finite_test_partition {ι : Type*} (U : ι → Set X)
    (hU : ∀ i,IsOpen (U i)) {f : X → ℝ} (hf : Continuous f) (hfc : HasCompactSupport f)
    (hf0 : ∀ x,0≤f x) (hcover : tsupport f⊆⋃ i,U i) :
    ∃ I : Finset ι,∃ g : ι → X → ℝ,
      (∀ i,Continuous (g i) ∧ HasCompactSupport (g i) ∧ (∀ x,0≤g i x) ∧
        tsupport (g i)⊆tsupport f ∩ U i) ∧
      ∀ x, (∑ i∈I,g i x)=f x := by
  classical
  obtain ⟨ρ,hρ⟩ := PartitionOfUnity.exists_isSubordinate (isClosed_tsupport f) U hU hcover
  let I := (ρ.locallyFinite_tsupport.finite_nonempty_inter_compact hfc.isCompact).toFinset
  let g : ι → X → ℝ := fun i x=>f x*ρ i x
  refine ⟨I,g,?_,?_⟩
  · intro i
    refine ⟨hf.mul (ρ i).continuous,hfc.mul_right,fun x=>mul_nonneg (hf0 x) (ρ.nonneg i x),?_⟩
    exact subset_inter tsupport_mul_subset_left (tsupport_mul_subset_right.trans (hρ i))
  · intro x
    by_cases hx : x∈tsupport f
    · have hsub : Function.support (fun i=>ρ i x)⊆(I:Set ι) := by
        intro i hi
        exact (Set.Finite.mem_toFinset _).2 ⟨x,subset_closure hi,hx⟩
      have hs := ρ.sum_eq_one hx
      rw [finsum_eq_sum_of_support_subset _ hsub] at hs
      change (∑ i∈I,f x*ρ i x)=f x
      rw [←Finset.mul_sum,hs,mul_one]
    · have hzero : f x=0 := image_eq_zero_of_notMem_tsupport hx
      simp [g,hzero]

end IGBlueprint.Lib.N76_1TestPartition

#print axioms IGBlueprint.Lib.N76_1TestPartition.exists_finite_test_partition
