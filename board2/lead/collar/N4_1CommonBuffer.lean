import IGBlueprint.Lib.N4_1AnchorClearance

/-! Choose common physical buffer endpoints and the passive target,
all distinct from the force marks of either launch. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology
namespace IGBlueprint.Lib.N4_1

theorem exists_unmarked_in_interval {N : Nest} {A B : Launch} {q l r : ℝ}
    (hA : A.valid N) (hAB : A.matchesOn N q B) (hlr : l<r)
    (hI : Ioo l r ⊆ Ioo N.outer.l N.outer.r) :
    ∃ x ∈ Ioo l r, A.wall x ∉ A.word.marks ∧ B.wall x ∉ B.word.marks := by
  let F := {x | x ∈ Ioo l r ∧ A.wall x ∈ A.word.marks}
  have hF : F.Finite := by
    refine Set.Finite.of_finite_image (f := A.wall) ((marks_finite A.word).subset ?_) ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    · intro x hx y hy he
      exact hA.2.2.2.2.2.2.2.2.1.injOn (Ioo_subset_Icc_self (hI hx.1))
        (Ioo_subset_Icc_self (hI hy.1)) he
  have hex : ∃ x ∈ Ioo l r, x ∉ F := by
    by_contra! h
    exact (Ioo_infinite hlr) (hF.subset h)
  obtain ⟨x,hx,hn⟩ := hex
  have hA' : A.wall x ∉ A.word.marks := fun h => hn ⟨hx,h⟩
  exact ⟨x,hx,hA',fun h => hA' ((hAB x (hI hx)).1.mpr h)⟩

theorem exists_common_buffer {N : Nest} {A B : Launch} {q : ℝ}
    (hN : N.valid) (hA : A.valid N) (hAB : A.matchesOn N q B) :
    ∃ L R x : ℝ, L∈Ioo N.middle.l N.inner.l ∧ N.inner.r<R ∧ R<x ∧ x<N.middle.r ∧
      (∀ y∈({L,R,x}:Set ℝ), A.wall y∉A.word.marks ∧ B.wall y∉B.word.marks) := by
  have hmid : Ioo N.middle.l N.middle.r ⊆ Ioo N.outer.l N.outer.r := by
    intro y hy
    exact ⟨hN.2.2.2.2.1.trans hy.1,hy.2.trans hN.2.2.2.2.2.1⟩
  have hleft : Ioo N.middle.l N.inner.l ⊆ Ioo N.middle.l N.middle.r := by
    intro y hy
    exact ⟨hy.1,hy.2.trans (hN.1.1.trans hN.2.1.2.1)⟩
  have hright : Ioo N.inner.r N.middle.r ⊆ Ioo N.middle.l N.middle.r := by
    intro y hy
    exact ⟨hN.2.1.1.trans (hN.1.2.1.trans hy.1),hy.2⟩
  obtain ⟨L,hL,hLA,hLB⟩ := exists_unmarked_in_interval hA hAB hN.2.2.2.1.1 (hleft.trans hmid)
  obtain ⟨x,hx,hxA,hxB⟩ := exists_unmarked_in_interval hA hAB hN.2.2.2.1.2.1 (hright.trans hmid)
  obtain ⟨R,hR,hRA,hRB⟩ := exists_unmarked_in_interval hA hAB hx.1
    (fun y hy => hmid (hright ⟨hy.1,hy.2.trans hx.2⟩))
  refine ⟨L,R,x,hL,hR.1,hR.2,hx.2,?_⟩
  intro y hy
  simp only [mem_insert_iff,mem_singleton_iff] at hy
  rcases hy with rfl|rfl|rfl
  · exact ⟨hLA,hLB⟩
  · exact ⟨hRA,hRB⟩
  · exact ⟨hxA,hxB⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.exists_common_buffer
