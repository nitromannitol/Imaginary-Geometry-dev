import IGBlueprint.Lib.N30_1TimeBlocks

/-! Split the closure of the open visit-time set at all exceptional
times, without losing any visits or leaving degenerate pieces. The
resulting intervals meet one another only at endpoints. -/

set_option autoImplicit false
noncomputable section

open Set Topology Metric

namespace IGBlueprint.Lib.N30_1VisitSubdivision

/-- The closure of an open visit-time set with finite exceptional
frontier consists of finitely many nondegenerate gaps of the
separator set. The open gaps contain no exceptional times. -/
theorem exists_visit_blocks {U E : Set ℝ} (hU : IsOpen U) (hUI : U ⊆ Icc 0 1)
    (hE : E.Finite) (hfr : frontier (closure U) ⊆ E) :
    ∃ T : Set (ℝ × ℝ), T.Finite ∧
      (∀ q ∈ T, 0 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 ≤ 1 ∧ Icc q.1 q.2 ⊆ closure U ∧
        Disjoint (Ioo q.1 q.2) E) ∧
      (∀ q ∈ T, ∀ r ∈ T, q ≠ r → (Icc q.1 q.2 ∩ Icc r.1 r.2).Finite) ∧
      closure U = ⋃ q ∈ T, Icc q.1 q.2 := by
  let E' := insert (0 : ℝ) (insert 1 (E ∩ Icc 0 1))
  have hE' : E'.Finite := (hE.subset inter_subset_left).insert 1 |>.insert 0
  have hcl : closure U ⊆ Icc 0 1 := closure_minimal hUI isClosed_Icc
  obtain ⟨Q,hQ,hq,hcover⟩ := N30_1TimeBlocks.exists_gap_blocks isClosed_closure hcl hE hfr
  let T := {q ∈ Q | q.1 < q.2}
  have hT : T.Finite := hQ.subset fun q h => h.1
  let C := ⋃ q ∈ T, Icc q.1 q.2
  have hC : IsClosed C := hT.isClosed_biUnion fun _ _ => isClosed_Icc
  have hCS : C ⊆ closure U := iUnion₂_subset fun q h => (hq q h.1).2.2.2.2.2.1
  have hOutside : closure U \ C ⊆ E' := by
    intro x hx
    obtain ⟨q,hq',hxq⟩ := mem_iUnion₂.1 (hcover ▸ hx.1)
    have hnon : ¬ q.1 < q.2 := fun h => hx.2 (mem_iUnion₂.2 ⟨q,⟨hq',h⟩,hxq⟩)
    have he : q.1 = q.2 := le_antisymm (hq q hq').2.2.2.1 (le_of_not_gt hnon)
    have hx' : x = q.1 := le_antisymm (he.symm ▸ hxq.2) hxq.1
    exact hx'.symm ▸ (hq q hq').1
  have hUC : U ⊆ C := by
    intro x hx
    by_contra hn
    obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.1 (hU.sdiff hC) x ⟨hx,hn⟩
    have hgap : Ioo (x-r) (x+r) ⊆ ball x r := by
      intro y hy
      rw [mem_ball,Real.dist_eq,abs_lt]
      constructor <;> linarith [hy.1,hy.2]
    have hsub : Ioo (x-r) (x+r) ⊆ E' := fun y hy =>
      hOutside ⟨subset_closure (hball (hgap hy)).1,(hball (hgap hy)).2⟩
    exact (Ioo_infinite (by linarith : x-r < x+r)).not_finite (hE'.subset hsub)
  refine ⟨T,hT,?_,?_,(closure_minimal hUC hC).antisymm hCS⟩
  · intro q h
    obtain ⟨qa,qb,h0,-,h1,hsub,hdis⟩ := hq q h.1
    refine ⟨h0,h.2,h1,hsub,disjoint_left.2 fun x hx hxE => disjoint_left.1 hdis hx ?_⟩
    exact Or.inr (Or.inr ⟨hxE,⟨h0.trans hx.1.le,hx.2.le.trans h1⟩⟩)
  · intro q hq' r hr hne
    obtain ⟨qa,qb,-,-,-,-,qd⟩ := hq q hq'.1
    obtain ⟨ra,rb,-,-,-,-,rd⟩ := hq r hr.1
    have hB : ({q.1,q.2} ∪ {r.1,r.2} : Set ℝ).Finite :=
      (finite_insert.mpr (finite_singleton _)).union (finite_insert.mpr (finite_singleton _))
    refine hB.subset ?_
    rintro x ⟨hxq,hxr⟩
    by_contra hx
    have hxq' : x ∈ Ioo q.1 q.2 :=
      ⟨lt_of_le_of_ne hxq.1 (fun he => hx (Or.inl (Or.inl he.symm))),
       lt_of_le_of_ne hxq.2 (fun he => hx (Or.inl (Or.inr he)))⟩
    have hxr' : x ∈ Ioo r.1 r.2 :=
      ⟨lt_of_le_of_ne hxr.1 (fun he => hx (Or.inr (Or.inl he.symm))),
       lt_of_le_of_ne hxr.2 (fun he => hx (Or.inr (Or.inr he)))⟩
    have hleft : q.1 = r.1 := by
      apply le_antisymm
      · by_contra! h
        exact disjoint_left.1 rd ⟨h,hxq'.1.trans hxr'.2⟩ qa
      · by_contra! h
        exact disjoint_left.1 qd ⟨h,hxr'.1.trans hxq'.2⟩ ra
    have hright : q.2 = r.2 := by
      apply le_antisymm
      · by_contra! h
        exact disjoint_left.1 qd ⟨hxq'.1.trans hxr'.2,h⟩ rb
      · by_contra! h
        exact disjoint_left.1 rd ⟨hxr'.1.trans hxq'.2,h⟩ qb
    exact hne (Prod.ext hleft hright)

end IGBlueprint.Lib.N30_1VisitSubdivision
