import Mathlib.Topology.Compactness.Bases

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace IGBlueprint.Lib.N5_2

/-- A countable family of open-inner, compact-outer pairs from an
arbitrary collection suffices to place any compact set in the inner
region while keeping the outer region in a prescribed open set. -/
theorem countable_buffer_family {X T : Type} [TopologicalSpace X] [SecondCountableTopology X]
    (I O : T → Set X) (hI : ∀ t,IsOpen (I t)) (hO : ∀ t,IsCompact (O t)) :
    ∃ F : Set T,F.Countable ∧ ∀ t : T,∀ K V : Set X,IsCompact K → IsOpen V →
      K⊆I t → O t⊆V → ∃ s∈F,K⊆I s ∧ O s⊆V := by
  classical
  obtain ⟨B,hBc,-,hB⟩ := TopologicalSpace.exists_countable_basis X
  letI : Countable B := hBc.to_subtype
  let U (J : Finset B) : Set X := ⋃ i∈J,(i:Set X)
  have cover (K V : Set X) (hK : IsCompact K) (hV : IsOpen V) (hKV : K⊆V) :
      ∃ J : Finset B,K⊆U J ∧ U J⊆V := by
    let D := {s : B | (s:Set X)⊆V}
    have hsub : K⊆⋃ s : D,((s.1):Set X) := by
      intro x hx
      obtain ⟨s,hs,hxs,hsV⟩ := hB.exists_subset_of_mem_open (hKV hx) hV
      exact mem_iUnion.2 ⟨⟨⟨s,hs⟩,hsV⟩,hxs⟩
    obtain ⟨J,hJ⟩ := hK.elim_finite_subcover (fun s : D=>(s.1:Set X))
      (fun s=>hB.isOpen s.1.2) hsub
    let L := J.image Subtype.val
    refine ⟨L,?_,?_⟩
    · intro x hx
      obtain ⟨s,hs,hxs⟩ := mem_iUnion₂.1 (hJ hx)
      exact mem_iUnion₂.2 ⟨s.1,Finset.mem_image.2 ⟨s,hs,rfl⟩,hxs⟩
    · intro x hx
      obtain ⟨s,hs,hxs⟩ := mem_iUnion₂.1 hx
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.1 hs
      exact d.2 hxs
  let J := {p : Finset B×Finset B // ∃ t : T,U p.1⊆I t ∧ O t⊆U p.2}
  let f (j : J) : T := Classical.choose j.2
  refine ⟨range f,Set.countable_range _,fun t K V hK hV hKI hOV=>?_⟩
  obtain ⟨p,hpK,hpI⟩ := cover K (I t) hK (hI t) hKI
  obtain ⟨q,hqO,hqV⟩ := cover (O t) V (hO t) hV hOV
  let j : J := ⟨(p,q),⟨t,hpI,hqO⟩⟩
  have hj := Classical.choose_spec j.2
  exact ⟨f j,mem_range_self j,hpK.trans hj.1,hj.2.trans hqV⟩

end IGBlueprint.Lib.N5_2
