import IGBlueprint.Lib.N27_5PieceClock
import IGBlueprint.Lib.N27_5ExitList
import IGBlueprint.Arrivals

/-! Deterministic last entries of the genuine fresh compact pieces.
They are selected after the individual countable carriers are fixed,
so no illicit stopping request at a joint contact is used. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric Function
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5LastEntry
open N27_5PieceClock N27_5ExitList

/-- The last entrance of a continuous compact piece into an open set
is the last time in the closed exterior, and is a boundary visit. -/
theorem exists_last_entry {f : ℝ→ℂ} {r s : ℝ} {O : Set ℂ}
    (hrs : r<s) (hc : ContinuousOn f (Icc r s)) (hO : IsOpen O)
    (hr : f r∉O) (hs : f s∈O) :
    ∃ t∈Ico r s,f t∈frontier O ∧ ∀ u∈Ioc t s,f u∈O := by
  let K := {u∈Icc r s | f u∉O}
  have hKc : IsClosed K := hc.preimage_isClosed_of_isClosed isClosed_Icc hO.isClosed_compl
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset hKc (fun _ hu=>hu.1)
  obtain ⟨t,ht,htMax⟩ := hK.exists_isGreatest ⟨r,⟨le_rfl,hrs.le⟩,hr⟩
  have hts : t<s := lt_of_le_of_ne ht.1.2 (fun he=>ht.2 (he.symm ▸ hs))
  have hAfter (u : ℝ) (hu : u∈Ioc t s) : f u∈O := by
    by_contra hn
    exact hu.1.not_ge (htMax ⟨⟨ht.1.1.trans hu.1.le,hu.2⟩,hn⟩)
  have hcl : f t∈closure O := by
    have hT : Tendsto f (𝓝[>] t) (𝓝 (f t)) :=
      (hc t ht.1).mono_of_mem_nhdsWithin
        (mem_of_superset (Ioc_mem_nhdsGT hts) (fun u hu=>⟨ht.1.1.trans hu.1.le,hu.2⟩))
    apply isClosed_closure.mem_of_tendsto hT
    filter_upwards [Ioc_mem_nhdsGT hts] with u hu
    exact subset_closure (hAfter u hu)
  have hfront : f t∈frontier O := ⟨hcl,by rwa [hO.interior_eq]⟩
  exact ⟨t,⟨ht.1.1,hts⟩,hfront,hAfter⟩

/-- Continuity of the inverse of any continuous injective map on a
compact interval, with its actual image as domain. -/
theorem continuousOn_time_inverse {X : Type*} [TopologicalSpace X] [T2Space X]
    {f : ℝ→X} {J : Set ℝ} (hJ : IsCompact J)
    (hc : ContinuousOn f J) (hi : InjOn f J) :
    ContinuousOn (invFunOn f J) (f '' J) := by
  refine continuousOn_iff_isClosed.2 fun S hS=>⟨f '' (J∩S),
    ((hJ.inter_right hS).image_of_continuousOn (hc.mono inter_subset_left)).isClosed,?_⟩
  ext z
  simp only [mem_inter_iff,mem_preimage]
  constructor
  · rintro ⟨hZS,u,hu,rfl⟩
    rw [hi.leftInvOn_invFunOn hu] at hZS
    exact ⟨⟨u,⟨hu,hZS⟩,rfl⟩,u,hu,rfl⟩
  · rintro ⟨⟨u,⟨hu,huS⟩,rfl⟩,-⟩
    exact ⟨by rw [hi.leftInvOn_invFunOn hu];exact huS,u,hu,rfl⟩

/-- Containment of an entire terminal incoming arc in the other
incoming compact arc forces a common directed incoming subarc. The
orientation is forced by their actual common endpoint. -/
theorem sameIn_of_tail_subset {a b : Passage} {r s v t : ℝ}
    (hrs : r<s) (hvt : v<t)
    (haI : Icc r s⊆a.I) (hbI : Icc v t⊆b.I)
    (hac : ContinuousOn a.pos (Icc r s)) (hbc : ContinuousOn b.pos (Icc v t))
    (hai : InjOn a.pos (Icc r s)) (hbi : InjOn b.pos (Icc v t))
    (hEnd : a.pos s=b.pos t)
    (hSub : a.pos '' Icc r s⊆b.pos '' Icc v t) :
    a.sameIn b s t := by
  let R := invFunOn b.pos (Icc v t)∘a.pos
  have hMem (x : ℝ) (hx : x∈Icc r s) : a.pos x∈b.pos '' Icc v t :=
    hSub (mem_image_of_mem _ hx)
  have hMap (x : ℝ) (hx : x∈Icc r s) : R x∈Icc v t := invFunOn_mem (hMem x hx)
  have hEq (x : ℝ) (hx : x∈Icc r s) : a.pos x=b.pos (R x) :=
    (invFunOn_eq (hMem x hx)).symm
  have hRc : ContinuousOn R (Icc r s) :=
    (continuousOn_time_inverse isCompact_Icc hbc hbi).comp hac hMem
  have hRi : InjOn R (Icc r s) := by
    intro a ha b hb he
    apply hai ha hb
    rw [hEq _ ha,hEq _ hb,he]
  have hRt : R s=t := by
    unfold R Function.comp_def
    rw [hEnd,hbi.leftInvOn_invFunOn ⟨hvt.le,le_rfl⟩]
  have hRm : StrictMonoOn R (Icc r s) :=
    ContinuousOn.strictMonoOn_of_injOn_Icc hrs.le (by rw [hRt];exact (hMap r ⟨le_rfl,hrs.le⟩).2) hRc hRi
  have hRrs : R r<R s := hRm ⟨le_rfl,hrs.le⟩ ⟨hrs.le,le_rfl⟩ hrs
  have hPiece := piece_eq_of_clock hrs hac hbc hRc hRm hMap hEq hrs (subset_rfl)
  rw [hRt] at hRrs hPiece
  exact ⟨r,haI ⟨le_rfl,hrs.le⟩,R r,hbI (hMap r ⟨le_rfl,hrs.le⟩),hrs,hRrs,hPiece⟩

/-- Without a common incoming piece every such terminal interval has
a point outside the opposite compact incoming trace, arbitrarily
close to the given common visit by shrinking r. -/
theorem exists_off_other_incoming {a b : Passage} {r s v t : ℝ}
    (hrs : r<s) (hvt : v<t)
    (haI : Icc r s⊆a.I) (hbI : Icc v t⊆b.I)
    (hac : ContinuousOn a.pos (Icc r s)) (hbc : ContinuousOn b.pos (Icc v t))
    (hai : InjOn a.pos (Icc r s)) (hbi : InjOn b.pos (Icc v t))
    (hEnd : a.pos s=b.pos t) (h : ¬a.sameIn b s t) :
    ∃ x∈Ico r s,a.pos x∉b.pos '' Icc v t := by
  by_contra! hn
  apply h
  apply sameIn_of_tail_subset hrs hvt haI hbI hac hbc hai hbi hEnd
  rintro _ ⟨x,hx,rfl⟩
  rcases hx.2.lt_or_eq with hlt|he
  · exact hn x ⟨hx.1,hlt⟩
  · rw [he,hEnd]
    exact mem_image_of_mem _ ⟨hvt.le,le_rfl⟩

end IGBlueprint.Lib.N27_5LastEntry

#print axioms IGBlueprint.Lib.N27_5LastEntry.exists_last_entry
#print axioms IGBlueprint.Lib.N27_5LastEntry.continuousOn_time_inverse
#print axioms IGBlueprint.Lib.N27_5LastEntry.sameIn_of_tail_subset
#print axioms IGBlueprint.Lib.N27_5LastEntry.exists_off_other_incoming
