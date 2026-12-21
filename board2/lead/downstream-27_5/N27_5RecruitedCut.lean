import IGBlueprint.Lib.N27_5ConfinedCover
import IGBlueprint.Lib.N27_5LocalMatch

/-! Rational cuts of the newly recruited ordinary helpers. A helper's
whole previous history stays in the entry neighborhood, and that history
actually contains the represented exterior entry point. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Classical

namespace IGBlueprint.Lib.N27_5RecruitedCut
open N27_5FreshCover N27_5PieceClock N27_5FirstCut N27_5FreshDisks N27_5LocalMatch

/-- A rational cut just after the represented last entry, with the full
original closed helper history and the directed matching clock. -/
structure Cut (a b : Passage) (k e u v : ℝ) (D N : Set ℂ) where
  q : ℚ
  stop : ℝ
  clock : ℝ → ℝ
  entry_lt_cut : clock e < (q : ℝ)
  cut_lt_work : (q : ℝ) < clock u
  fresh : b.freshInterval (q : ℝ) stop
  old_near : b.earlier q ⊆ N
  entry_old : a.pos e ∈ b.earlier q
  old_exterior : (b.earlier q ∩ Dᶜ).Nonempty
  continuation : b.pos '' Icc (q : ℝ) stop ⊆ a.pos '' Ioc e v
  interior : b.pos '' Icc (q : ℝ) stop ⊆ D
  avoids_old : ∀ x ∈ Ioc (q : ℝ) stop, b.pos x ∉ b.earlier q
  clock_continuous : ContinuousOn clock (Icc u v)
  clock_increasing : StrictMonoOn clock (Icc u v)
  clock_range : MapsTo clock (Icc u v) (Ioc (q : ℝ) stop)
  clock_stop : clock v = stop
  point_eq : ∀ x ∈ Icc u v, a.pos x = b.pos (clock x)
  local_match : ∀ x ∈ Ioo u v, localMatch a b k x (clock x)

/-- Recruitment before an entry with a positive neighborhood buffer
permits a rational helper clock after that entry. All the postcut
positions, through the chosen future endpoint, are inside the domain. -/
theorem exists_cut {a b : Passage} {k r e u v : ℝ} {D N : Set ℂ}
    (heu : e < u) (huv : u < v) (ha : a.freshInterval r v)
    (h : a.confinedHelper b k r e v N)
    (hNear : a.pos '' Icc r u ⊆ N)
    (hEntry : a.pos e ∉ D) (hAfter : a.pos '' Ioc e v ⊆ D) :
    Nonempty (Cut a b k e u v D N) := by
  obtain ⟨s,hs,t,_,w,_,htw,hOld,hMatch,hb,_⟩ := h
  have hsv : s < v := hs.2.trans (heu.trans huv)
  have hSub : Icc s v ⊆ Icc r v := Icc_subset_Icc_left hs.1.le
  obtain ⟨haC,haI⟩ := freshInterval_geometry ha
  obtain ⟨hbC,hbI⟩ := freshInterval_geometry hb
  obtain ⟨R,hRc,hRm,hMap,hRt,hRw,hEq⟩ :=
    exists_piece_clock hsv htw (haC.mono hSub) hbC (haI.mono hSub) hbI hMatch.1
  have he : e ∈ Icc s v := ⟨hs.2.le,(heu.trans huv).le⟩
  have hu : u ∈ Icc s v := ⟨(hs.2.trans heu).le,huv.le⟩
  obtain ⟨q,hEqQ,hQu⟩ := exists_rat_btwn (hRm he hu heu)
  have htq : t ≤ (q : ℝ) := (hMap he).1.trans hEqQ.le
  have hqw : (q : ℝ) < w := hQu.trans_le (hMap hu).2
  have hPre : Icc t (q : ℝ) ⊆ Icc t w := Icc_subset_Icc_right hqw.le
  have hPost : Icc (q : ℝ) w ⊆ Icc t w := Icc_subset_Icc_left htq
  have hWork : Icc u v ⊆ Icc s v := Icc_subset_Icc_left hu.1
  have hContinuation : b.pos '' Icc (q : ℝ) w ⊆ a.pos '' Ioc e v := by
    rintro _ ⟨x,hx,rfl⟩
    have hx' : x ∈ Icc (R e) (R v) := ⟨hEqQ.le.trans hx.1,by simpa [hRw] using hx.2⟩
    obtain ⟨y,hy,hey⟩ := intermediate_value_Icc (heu.trans huv).le
      (hRc.mono (Icc_subset_Icc_left he.1)) hx'
    have hy' : e < y := lt_of_le_of_ne hy.1 (fun hye=>
      hEqQ.not_ge (by rw [hye,hey];exact hx.1))
    exact ⟨y,⟨hy',hy.2⟩,by rw [hEq y ⟨he.1.trans hy.1,hy.2⟩,hey]⟩
  have hEntryOld : a.pos e ∈ b.earlier q := by
    rw [hEq e he]
    exact subset_closure (mem_image_of_mem _ ⟨hb.2.1 (hMap he),hEqQ.le⟩)
  refine ⟨⟨q,w,R,hEqQ,hQu,⟨hqw,hPost.trans hb.2.1,fun x hx=>hb.2.2 x (hPost hx)⟩,
    ?_,hEntryOld,⟨a.pos e,hEntryOld,hEntry⟩,hContinuation,hContinuation.trans hAfter,?_,hRc.mono hWork,hRm.mono hWork,
    ?_,hRw,fun x hx=>hEq x (hWork hx),?_⟩⟩
  · rw [earlier_eq_union (hPre.trans hb.2.1) (hbC.mono hPre) htq]
    refine union_subset hOld ?_
    rintro _ ⟨x,hx,rfl⟩
    have hx' : x ∈ Icc (R s) (R u) := ⟨by simpa [hRt] using hx.1,hx.2.trans hQu.le⟩
    obtain ⟨y,hy,hey⟩ := intermediate_value_Icc hu.1
      (hRc.mono (Icc_subset_Icc_right huv.le)) hx'
    rw [←hey,←hEq y ⟨hy.1,hy.2.trans huv.le⟩]
    exact hNear (mem_image_of_mem _ ⟨hs.1.le.trans hy.1,hy.2⟩)
  · intro x hx
    exact notMem_earlier (hb.2.2 x (hPost ⟨hx.1.le,hx.2⟩)) hx.1
  · intro x hx
    exact ⟨hQu.trans_le (hRm.monotoneOn hu (hWork hx) hx.1),(hMap (hWork hx)).2⟩
  · intro x hx
    have hx' : x ∈ Ioo s v := ⟨hu.1.trans_lt hx.1,hx.2⟩
    obtain ⟨y,hy,hyMatch⟩ := localMatch_of_agreesOn hsv htw
      (hSub.trans ha.2.1) hb.2.1 (haC.mono hSub) hbC (haI.mono hSub) hbI hMatch hx'
    have hLocal := hyMatch
    obtain ⟨J,hJ,_,T,hTy,_,_,_,hPos,_⟩ := hLocal
    have hxy : a.pos x = b.pos y := by
      simpa [hTy] using hPos x (mem_of_mem_nhds hJ)
    have hY : y = R x := hbI ⟨hy.1.le,hy.2.le⟩ (hMap (Ioo_subset_Icc_self hx'))
      (hxy.symm.trans (hEq x (Ioo_subset_Icc_self hx')))
    exact hY ▸ hyMatch

/-- The clearance of the two entry neighborhoods against the opposite
postentry pieces yields the required three disjointness relations for
the complete old helper histories and both continuations. -/
theorem separated_cuts {a b A B : Passage} {k e f u U v V : ℝ} {D N M : Set ℂ}
    (c : Cut a A k e u v D N) (d : Cut b B k f U V D M)
    (hNM : Disjoint N M) (hNB : Disjoint N (b.pos '' Ioc f V))
    (hMA : Disjoint M (a.pos '' Ioc e v)) :
    Disjoint (A.earlier c.q) (B.earlier d.q) ∧
      Disjoint (A.earlier c.q) (B.pos '' Icc (d.q : ℝ) d.stop) ∧
      Disjoint (B.earlier d.q) (A.pos '' Icc (c.q : ℝ) c.stop) :=
  ⟨hNM.mono c.old_near d.old_near,hNB.mono c.old_near d.continuation,
    hMA.mono d.old_near c.continuation⟩

/-- The two open continuations lie in one actual residual component.
The common working visit is strictly after both rational cuts. -/
theorem common_component {a b A B : Passage} {k e f u U v V : ℝ} {D N M : Set ℂ}
    (c : Cut a A k e u v D N) (d : Cut b B k f U V D M)
    (hNM : Disjoint N M) (hNB : Disjoint N (b.pos '' Ioc f V))
    (hMA : Disjoint M (a.pos '' Ioc e v))
    {s t : ℝ} (hs : s ∈ Icc u v) (ht : t ∈ Icc U V) (hMeet : a.pos s = b.pos t) :
    let S := connectedComponentIn (D \ (A.earlier c.q ∪ B.earlier d.q)) (a.pos s)
    A.pos '' Ioc (c.q : ℝ) c.stop ⊆ S ∧
      B.pos '' Ioc (d.q : ℝ) d.stop ⊆ S := by
  let E := D \ (A.earlier c.q ∪ B.earlier d.q)
  obtain ⟨_,hAB,hBA⟩ := separated_cuts c d hNM hNB hMA
  have hA : A.pos '' Ioc (c.q : ℝ) c.stop ⊆ E := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨c.interior (mem_image_of_mem _ (Ioc_subset_Icc_self hx)),?_⟩
    rintro (hOld|hOther)
    · exact c.avoids_old x hx hOld
    · exact Set.disjoint_left.1 hBA hOther (mem_image_of_mem _ (Ioc_subset_Icc_self hx))
  have hB : B.pos '' Ioc (d.q : ℝ) d.stop ⊆ E := by
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨d.interior (mem_image_of_mem _ (Ioc_subset_Icc_self hx)),?_⟩
    rintro (hOther|hOld)
    · exact Set.disjoint_left.1 hAB hOther (mem_image_of_mem _ (Ioc_subset_Icc_self hx))
    · exact d.avoids_old x hx hOld
  have hAc : IsPreconnected (A.pos '' Ioc (c.q : ℝ) c.stop) :=
    isPreconnected_Ioc.image _ ((freshInterval_geometry c.fresh).1.mono Ioc_subset_Icc_self)
  have hBc : IsPreconnected (B.pos '' Ioc (d.q : ℝ) d.stop) :=
    isPreconnected_Ioc.image _ ((freshInterval_geometry d.fresh).1.mono Ioc_subset_Icc_self)
  have hAx : a.pos s ∈ A.pos '' Ioc (c.q : ℝ) c.stop :=
    ⟨c.clock s,c.clock_range hs,(c.point_eq s hs).symm⟩
  have hBx : a.pos s ∈ B.pos '' Ioc (d.q : ℝ) d.stop :=
    ⟨d.clock t,d.clock_range ht,(d.point_eq t ht).symm.trans hMeet.symm⟩
  exact ⟨hAc.subset_connectedComponentIn hAx hA,hBc.subset_connectedComponentIn hBx hB⟩

end IGBlueprint.Lib.N27_5RecruitedCut

#print axioms IGBlueprint.Lib.N27_5RecruitedCut.exists_cut
#print axioms IGBlueprint.Lib.N27_5RecruitedCut.separated_cuts

#print axioms IGBlueprint.Lib.N27_5RecruitedCut.common_component
