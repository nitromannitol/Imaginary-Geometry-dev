import IGBlueprint.Geometry

set_option autoImplicit false
noncomputable section
open Set Topology Function
namespace IGBlueprint.Lib.N59_2

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [Nonempty X]

private theorem continuousOn_compact_inverse {F : X → Y} {K : Set X}
    (hK : IsCompact K) (hF : ContinuousOn F K) (hi : InjOn F K) :
    ContinuousOn (invFunOn F K) (F '' K) := by
  refine continuousOn_iff_isClosed.2 fun s hs => ⟨F '' (K∩s),
    ((hK.inter_right hs).image_of_continuousOn (hF.mono inter_subset_left)).isClosed,?_⟩
  ext y
  simp only [mem_inter_iff,mem_preimage]
  constructor
  · rintro ⟨hys,x,hx,rfl⟩
    rw [hi.leftInvOn_invFunOn hx] at hys
    exact ⟨⟨x,⟨hx,hys⟩,rfl⟩,x,hx,rfl⟩
  · rintro ⟨⟨x,⟨hx,hxs⟩,rfl⟩,-⟩
    exact ⟨by rw [hi.leftInvOn_invFunOn hx]; exact hxs,x,hx,rfl⟩

/-- A continuous injection on a compact chart identifies the connected components of each subregion. -/
theorem chart_image_component {F : X → Y} {K E : Set X}
    (hK : IsCompact K) (hF : ContinuousOn F K) (hi : InjOn F K) (hE : E⊆K)
    {x : X} (hx : x∈E) :
    F '' connectedComponentIn E x=connectedComponentIn (F '' E) (F x) := by
  refine Subset.antisymm ((hF.mono hE).image_connectedComponentIn_subset hx) ?_
  let G := invFunOn F K
  let B := connectedComponentIn (F '' E) (F x)
  have hBK : B⊆F '' K := (connectedComponentIn_subset _ _).trans (image_mono hE)
  have hGB : G '' B⊆E := by
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨y,hy,rfl⟩ := connectedComponentIn_subset (F '' E) (F x) hz
    change invFunOn F K (F y)∈E
    rwa [hi.leftInvOn_invFunOn (hE hy)]
  have hGc := continuousOn_compact_inverse hK hF hi
  have hpre : IsPreconnected (G '' B) := isPreconnected_connectedComponentIn.image _ (hGc.mono hBK)
  have hxG : x∈G '' B := by
    refine ⟨F x,mem_connectedComponentIn (mem_image_of_mem F hx),?_⟩
    exact hi.leftInvOn_invFunOn (hE hx)
  have hsub := hpre.subset_connectedComponentIn hxG hGB
  intro z hz
  exact ⟨G z,hsub (mem_image_of_mem G hz),(surjOn_image F K).rightInvOn_invFunOn (hBK hz)⟩

/-- Compact injective chart transport also identifies the ambient closures. -/
theorem chart_image_closure [T2Space X] {F : X → Y} {K E : Set X}
    (hK : IsCompact K) (hF : ContinuousOn F K) (hE : E⊆K) :
    F '' closure E=closure (F '' E) := by
  have hsub : closure E⊆K := closure_minimal hE hK.isClosed
  have hclosed := ((hK.of_isClosed_subset isClosed_closure hsub).image_of_continuousOn (hF.mono hsub)).isClosed
  exact Subset.antisymm ((hF.mono hsub).image_closure) (closure_minimal (image_mono subset_closure) hclosed)

/-- A component in the image of a compact chart has a unique preimage component,
including the corresponding closure. -/
theorem chart_pull_component [T2Space X] {F : X → Y} {K E : Set X}
    (hK : IsCompact K) (hF : ContinuousOn F K) (hi : InjOn F K) (hE : E⊆K)
    {U : Set Y} (hU : IsComp (F '' E) U) :
    ∃ V : Set X, IsComp E V ∧ F '' V=U ∧ F '' closure V=closure U := by
  obtain ⟨y,⟨x,hx,rfl⟩,rfl⟩ := hU
  let V := connectedComponentIn E x
  have hV : V⊆E := connectedComponentIn_subset _ _
  have h := chart_image_component hK hF hi hE hx
  exact ⟨V,⟨x,hx,rfl⟩,h,(chart_image_closure hK hF (hV.trans hE)).trans (congrArg closure h)⟩

end IGBlueprint.Lib.N59_2
