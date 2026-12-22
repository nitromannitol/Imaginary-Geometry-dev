import IGBlueprint.Lib.N21_1DiskHarmonicAE
import IGBlueprint.Lib.N25_6ReciprocalTube

set_option autoImplicit false
noncomputable section
open Set Filter Topology TopologicalSpace
namespace IGBlueprint.Lib.N25_6
open IGBlueprint IGBlueprint.Lib N21_1Pair

/-- Finite unions of a fixed countable basis cover the closed crossing,
including its two boundary endpoints. The containment is relative to
the fixed past domain; the basis sets themselves may meet its banks. -/
theorem exists_relative_basis_cover {K O V U : Set ℂ}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K⊆O) (hOU : O∩V⊆U) :
    ∃ i : DiskBasisIndex,K⊆⋃ s∈i,(s.1:Set ℂ)∧
      (⋃ s∈i,(s.1:Set ℂ))∩V⊆U := by
  let B := {s : {s : Set ℂ // s∈countableBasis ℂ} | s.1⊆O}
  have hcover : K⊆⋃ s:B,s.1.1 := by
    intro z hz
    obtain ⟨s,hs,hzs,hsO⟩:=(isBasis_countableBasis ℂ).exists_subset_of_mem_open (hKO hz) hO
    exact mem_iUnion.2 ⟨⟨⟨s,hs⟩,hsO⟩,hzs⟩
  obtain ⟨g,hg⟩:=hK.elim_finite_subcover (fun s:B=>s.1.1)
    (fun s=>(isBasis_countableBasis ℂ).isOpen s.1.2) hcover
  let i : DiskBasisIndex:=g.image Subtype.val
  refine ⟨i,?_,?_⟩
  · intro z hz
    obtain ⟨s,hs,hzs⟩:=mem_iUnion₂.1 (hg hz)
    exact mem_iUnion₂.2 ⟨s.1,Finset.mem_image.2 ⟨s,hs,rfl⟩,hzs⟩
  · intro z hz
    obtain ⟨s,hs,hzs⟩:=mem_iUnion₂.1 hz.1
    obtain ⟨v,_,rfl⟩:=Finset.mem_image.1 hs
    exact hOU ⟨v.2 hzs,hz.2⟩

/-- For a fixed past, select one admissible tube for each eligible
finite basis union. Any compact crossing which has a relative
neighborhood in some admissible tube is contained in one of these
countably many selected tubes. Selection depends only on the fixed
domain and its admissible tube family. -/
theorem countable_relative_tubes {X : Type*} {V : Set ℂ} (domain : X→Set ℂ)
    (eligible : X→Prop) :
    ∃ T : DiskBasisIndex→Option X,
      (∀ i x,T i=some x→eligible x∧(⋃ s∈i,(s.1:Set ℂ))∩V⊆domain x)∧
      ∀ K : Set ℂ,IsCompact K→
        (∃ x O,eligible x∧IsOpen O∧K⊆O∧O∩V⊆domain x)→
        ∃ i x,T i=some x∧K∩V⊆domain x := by
  classical
  let E (i : DiskBasisIndex) (x : X) :=
    eligible x∧(⋃ s∈i,(s.1:Set ℂ))∩V⊆domain x
  let T (i : DiskBasisIndex) : Option X :=
    if h : ∃ x,E i x then some (Classical.choose h) else none
  have hT : ∀ i x,T i=some x→E i x := by
    intro i x hx
    unfold T at hx
    split at hx
    · rename_i h
      have he:=Option.some.inj hx
      exact he ▸ Classical.choose_spec h
    · simp at hx
  refine ⟨T,hT,?_⟩
  intro K hK hEx
  obtain ⟨x,O,hx,hO,hKO,hOU⟩:=hEx
  obtain ⟨i,hKi,hi⟩:=exists_relative_basis_cover hK hO hKO hOU
  have hiEx : ∃ x,E i x:=⟨x,hx,hi⟩
  let y:=Classical.choose hiEx
  have hy : T i=some y:=dif_pos hiEx
  exact ⟨i,y,hy,fun z hz=>(hT i y hy).2 ⟨hKi hz.1,hz.2⟩⟩

end IGBlueprint.Lib.N25_6
