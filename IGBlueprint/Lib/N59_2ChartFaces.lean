import IGBlueprint.Lib.N59_2ChartComponents

set_option autoImplicit false
noncomputable section
open Set Topology
namespace IGBlueprint.Lib.N59_2

/-- Pull the two closed faces of a disk crosscut back to the original
compact chart, including connected continuations along its boundary. -/
theorem chart_pull_closed_faces {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [T2Space X] [T2Space Y] {F : X→Y} {K E C : Set X}
    (hK : IsCompact K) (hF : ContinuousOn F K) (hi : InjOn F K)
    (hE : E⊆K) (hC : C⊆K) {U V : Set Y}
    (hU : IsComp (F '' E) U) (hV : IsComp (F '' E) V)
    (hcl : closure U∪closure V=F '' K) (hI : closure U∩closure V⊆F '' C)
    (hcomp : ∀ A, IsComp (F '' E) A → A=U ∨ A=V) :
    ∃ P Q : Set X, IsComp E P ∧ IsComp E Q ∧
      F '' closure P=closure U ∧ F '' closure Q=closure V ∧
      closure P∪closure Q=K ∧ closure P∩closure Q⊆C ∧
      (∀ A, IsComp E A → A=P ∨ A=Q) ∧
      ∀ S : Set X, IsPreconnected S → S⊆K\C → S⊆closure P ∨ S⊆closure Q := by
  obtain ⟨P,hP,hPE,hPC⟩ := chart_pull_component hK hF hi hE hU
  obtain ⟨Q,hQ,hQE,hQC⟩ := chart_pull_component hK hF hi hE hV
  have hPK : P⊆K := by obtain ⟨x,hx,rfl⟩ := hP; exact (connectedComponentIn_subset _ _).trans hE
  have hQK : Q⊆K := by obtain ⟨x,hx,rfl⟩ := hQ; exact (connectedComponentIn_subset _ _).trans hE
  have hPk : closure P⊆K := closure_minimal hPK hK.isClosed
  have hQk : closure Q⊆K := closure_minimal hQK hK.isClosed
  have hPQ : closure P∪closure Q=K := by
    refine Subset.antisymm (union_subset hPk hQk) ?_
    intro x hx
    have h : F x∈closure U∪closure V := hcl ▸ mem_image_of_mem F hx
    rcases h with h|h
    · obtain ⟨y,hy,he⟩ := hPC.symm ▸ h
      exact Or.inl ((hi (hPk hy) hx he) ▸ hy)
    · obtain ⟨y,hy,he⟩ := hQC.symm ▸ h
      exact Or.inr ((hi (hQk hy) hx he) ▸ hy)
  have hPQI : closure P∩closure Q⊆C := by
    intro x hx
    have hh : F x∈F '' C := hI ⟨hPC ▸ mem_image_of_mem F hx.1,hQC ▸ mem_image_of_mem F hx.2⟩
    obtain ⟨y,hy,he⟩ := hh
    exact (hi (hC hy) (hPk hx.1) he) ▸ hy
  refine ⟨P,Q,hP,hQ,hPC,hQC,hPQ,hPQI,?_,?_⟩
  · intro A hA
    have hAK : A⊆K := by obtain ⟨x,hx,rfl⟩ := hA; exact (connectedComponentIn_subset _ _).trans hE
    have hFA : IsComp (F '' E) (F '' A) := by
      obtain ⟨x,hx,rfl⟩ := hA
      exact ⟨F x,mem_image_of_mem F hx,(chart_image_component hK hF hi hE hx)⟩
    rcases hcomp _ hFA with h|h
    · exact Or.inl ((hi.image_eq_image_iff hAK hPK).1 (h.trans hPE.symm))
    · exact Or.inr ((hi.image_eq_image_iff hAK hQK).1 (h.trans hQE.symm))
  · intro S hS hsub
    by_cases hsP : S⊆closure P
    · exact Or.inl hsP
    right
    by_contra hnQ
    obtain ⟨s,hs,hsP⟩ := not_subset.1 hsP
    obtain ⟨t,ht,htQ⟩ := not_subset.1 hnQ
    have hcovS : S⊆closure P∪closure Q := by rw [hPQ]; exact hsub.trans diff_subset
    obtain ⟨p,hp,hpp,hpq⟩ := isPreconnected_closed_iff.1 hS (closure P) (closure Q) isClosed_closure isClosed_closure hcovS
      ⟨t,ht,(hcovS ht).resolve_right htQ⟩ ⟨s,hs,(hcovS hs).resolve_left hsP⟩
    exact (hsub hp).2 (hPQI ⟨hpp,hpq⟩)

end IGBlueprint.Lib.N59_2
