import IGBlueprint.Arrivals

/-! First contact after two actual cuts. The early prefix is retained as a
closed set, so the first contact test includes the entire histories and
is valid for negative log-capacity clocks. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N27_5FirstCut

/-- The entire stopped history is the old closed prefix together with the
compact continuous continuation. -/
theorem earlier_eq_union {a : Passage} {u T : ℝ} (hI : Icc u T ⊆ a.I)
    (hc : ContinuousOn a.pos (Icc u T)) (huT : u ≤ T) :
    a.earlier T = a.earlier u ∪ a.pos '' Icc u T := by
  have he : a.I ∩ Iic T = (a.I ∩ Iic u) ∪ Icc u T := by
    ext r
    constructor
    · rintro ⟨hrI,hrT⟩
      rcases le_total r u with hru|hur
      · exact Or.inl ⟨hrI,hru⟩
      · exact Or.inr ⟨hur,hrT⟩
    · rintro (⟨hrI,hru⟩|hr)
      · exact ⟨hrI,hru.trans huT⟩
      · exact ⟨hI hr,hr.2⟩
  unfold Passage.earlier
  rw [he,image_union,closure_union,(isCompact_Icc.image_of_continuousOn hc).isClosed.closure_eq]

/-- A fresh local visit on the compact receiver segment is isolated in the
whole stopped receiver, provided that it avoids the old closed prefix. -/
theorem isolatedIn_of_cut {a : Passage} {u s T : ℝ}
    (hs : s ∈ Ioo u T) (hI : Icc u T ⊆ a.I)
    (hc : ContinuousOn a.pos (Icc u T)) (hi : InjOn a.pos (Icc u T))
    (ha : a.localArc s) (hprev : a.pos s ∉ a.earlier u) :
    a.isolatedIn (a.I ∩ Iic T) s := by
  have hs' : s ∈ Icc u T := ⟨hs.1.le,hs.2.le⟩
  refine ⟨ha,⟨hI hs',hs.2.le⟩,fun N hN=>?_⟩
  obtain ⟨V,hVN,hVo,hsV⟩ := mem_nhds_iff.1 hN
  let K := Icc u T \ V
  have hK : IsCompact K := isCompact_Icc.inter_right hVo.isClosed_compl
  have hclosed : IsClosed (a.earlier u ∪ a.pos '' K) :=
    isClosed_closure.union (hK.image_of_continuousOn (hc.mono diff_subset)).isClosed
  have hsub : a.pos '' ((a.I ∩ Iic T) \ N) ⊆ a.earlier u ∪ a.pos '' K := by
    rintro _ ⟨r,hr,rfl⟩
    rcases le_total r u with hru|hur
    · exact Or.inl (subset_closure (mem_image_of_mem _ ⟨hr.1.1,hru⟩))
    · exact Or.inr (mem_image_of_mem _ ⟨⟨hur,hr.1.2⟩,fun hrV=>hr.2 (hVN hrV)⟩)
  intro hhit
  rcases closure_minimal hsub hclosed hhit with hh|hh
  · exact hprev hh
  · obtain ⟨r,hr,he⟩ := hh
    have hrs : r=s := hi hr.1 hs' he
    exact hr.2 (hrs.symm ▸ hsV)

/-- The first hit of the actual, complete stopped receiver after the
incoming cut is literally `Passage.firstAt`, if neither old history nor
the chosen receiver endpoint can be hit. The cut times themselves need
not be nonnegative or first entrance times. -/
theorem firstAt_of_cut {a b : Passage} {u T v w : ℝ}
    (huT : u<T) (hvw : v<w)
    (haI : Icc u T ⊆ a.I) (hbI : Icc v w ⊆ b.I)
    (hac : ContinuousOn a.pos (Icc u T)) (hbc : ContinuousOn b.pos (Icc v w))
    (hai : InjOn a.pos (Icc u T))
    (hal : ∀ r∈Ioo u T,a.localArc r) (hbf : ∀ r∈Icc v w,b.fresh r)
    (hbefore : Disjoint (b.earlier v) (a.earlier T))
    (hgate : Disjoint (b.pos '' Icc v w) (a.earlier u))
    (hend : a.pos T ∉ b.pos '' Icc v w)
    (hhit : ∃ r∈Icc v w, b.pos r∈a.earlier T) :
    ∃ s∈Ioo u T,∃ t∈Ioc v w,a.firstAt b T s t := by
  let D := {r∈Icc v w | b.pos r∈a.earlier T}
  have hDc : IsClosed D := hbc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure
  have hDk : IsCompact D := isCompact_Icc.of_isClosed_subset hDc fun r hr=>hr.1
  obtain ⟨t,ht,htmin⟩ := hDk.exists_isLeast hhit
  have htv : v<t := by
    apply lt_of_le_of_ne ht.1.1
    intro he
    subst t
    exact Set.disjoint_left.1 hbefore (subset_closure (mem_image_of_mem _ ⟨hbI ⟨le_rfl,hvw.le⟩,le_rfl⟩)) ht.2
  have hnot : b.pos t∉a.earlier u := fun h=>Set.disjoint_left.1 hgate (mem_image_of_mem _ ht.1) h
  have htA : b.pos t∈a.pos '' Icc u T := by
    have h := ht.2
    rw [earlier_eq_union haI hac huT.le] at h
    exact h.resolve_left hnot
  obtain ⟨s,hs,he⟩ := htA
  have hsu : u<s := by
    apply lt_of_le_of_ne hs.1
    intro h
    subst s
    apply hnot
    rw [←he]
    exact subset_closure (mem_image_of_mem _ ⟨haI ⟨le_rfl,huT.le⟩,le_rfl⟩)
  have hsT : s<T := by
    apply lt_of_le_of_ne hs.2
    intro h
    subst s
    exact hend ⟨t,ht.1,he.symm⟩
  have hsiso := isolatedIn_of_cut ⟨hsu,hsT⟩ haI hac hai (hal s ⟨hsu,hsT⟩)
    (fun hh=>hnot (he ▸ hh))
  refine ⟨s,⟨hsu,hsT⟩,t,⟨htv,ht.1.2⟩,haI ⟨huT.le,le_rfl⟩,hsT,hsiso,
    hbf t ht.1,he,?_⟩
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨r,hr,rfl⟩ hy
  have hy' : b.pos r∈a.earlier T := subset_closure hy
  by_cases hrv : r≤v
  · exact Set.disjoint_left.1 hbefore (subset_closure (mem_image_of_mem _ ⟨hr.1,hrv⟩)) hy'
  · have hrD : r∈D := ⟨⟨le_of_lt (lt_of_not_ge hrv),hr.2.le.trans ht.1.2⟩,hy'⟩
    exact (not_le_of_gt hr.2) (htmin hrD)

end IGBlueprint.Lib.N27_5FirstCut

#print axioms IGBlueprint.Lib.N27_5FirstCut.earlier_eq_union
#print axioms IGBlueprint.Lib.N27_5FirstCut.isolatedIn_of_cut
#print axioms IGBlueprint.Lib.N27_5FirstCut.firstAt_of_cut
