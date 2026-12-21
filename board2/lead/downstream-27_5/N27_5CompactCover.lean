import IGBlueprint.Lib.N27_5FreshCover
import IGBlueprint.Lib.N27_5LivePath
import IGBlueprint.Lib.N22_1StopPull

/-! A successful fresh subarc whose entire original marked history
lies inside a compact exit window is visible in that very compact
exit. This connects the original helper's live clock to the
conditional geometric kernel of Ray.stop. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5CompactCover
open N27_5CoverEvent N27_5FreshCover N27_5LivePath N27_5LiveHistory N27_5SampleLiveLog
open N27_5MarkedLogLaw N22_1

/-- The actual chosen exhaustion contains every compact subset. -/
theorem exists_inside_exhaustion {U V : Window} (hEx : Exhausts U (exhauster U))
    (hV : insideCompactly V U) : ∃ n,insideCompactly V (exhauster U n) := by
  have hm : Monotone (fun n=>points (exhauster U n)) :=
    monotone_nat_of_le_succ fun n=>subset_closure.trans (hEx.1 n).2.2
  obtain ⟨S,hS⟩ := hV.1.elim_finite_subcover (fun n=>points (exhauster U n))
    (fun n=>(exhauster U n).isOpen) (by rwa [hEx.2])
  refine ⟨S.sup id,hV.1,?_⟩
  intro z hz
  obtain ⟨n,hn⟩ := mem_iUnion.1 (hS hz)
  obtain ⟨hs,hz'⟩ := mem_iUnion.1 hn
  exact hm (Finset.le_sup (f:=id) hs) hz'

/-- The first compact-exit record is the literal live clipping of the
original ray, at its original absolute first-exit capacity. -/
theorem stop_is_live_record {U V : Window} {γ : Ray}
    (hEx : Exhausts U (exhauster U)) (hCons : Ray.consistent (exhauster U) γ)
    (hG : ∀ n,PrefixLogGood (γ n) (Ray.endTime U γ n)) (hV : exitWindow V U) :
    let e := Ray.stop U V γ
    let T := e.exitTime V
    Ray.live U γ T ∧ Ray.atClock U γ T=e ∧ e.stoppedAt V := by
  let n := sInf {n | insideCompactly V (exhauster U n)}
  have hn : insideCompactly V (exhauster U n) := Nat.sInf_mem (exists_inside_exhaustion hEx hV.2.2)
  have hc (i : ℕ) := (hG i).1
  have h0 (i : ℕ) := (hG i).2.1
  let e := (γ n).exitRay V
  have hsub : points V⊆points (exhauster U n) := subset_closure.trans hn.2
  obtain ⟨hT,hEq,hstop⟩ := stoppedAt_restrict hV.1 hsub (hCons n).1 (hc n) (h0 n)
  have htime : e.exitTime V≤Ray.endTime U γ n := hEq.trans_le hT
  refine ⟨⟨n,htime⟩,?_,hstop⟩
  change Ray.atClock U γ (e.exitTime V)=e
  rw [atClock_eq_prefix hEx hCons hc h0 htime,hEq] <;> rfl

/-- Success before a compact exit depends on the whole history through
the matched portion, and not on any arbitrary terminal continuation. -/
theorem covers_stop_of_prefix {U V : Window} {z : ℂ} {γ : Ray}
    (hEx : Exhausts (around U z) (exhauster (around U z)))
    (hCons : Ray.consistent (exhauster (around U z)) γ)
    (hG : ∀ n,PrefixLogGood (γ n) (Ray.endTime (around U z) γ n))
    (hV : exitWindow V (around U z))
    (p : Seed) (θ : ℝ) (j : ℤ) {s t : ℝ} (hst : s<t)
    (hFresh : (Passage.fromRay U z γ p θ j).freshInterval s t)
    (hRoom : (Passage.fromRay U z γ p θ j).earlier t⊆(fun w : ℂ=>w+z) '' points V) :
    Covers (((Ray.stop (around U z) V γ).exitPath V).map (translate z),
      (Passage.fromRay U z γ p θ j).piece s t) := by
  let W := around U z
  let A := Passage.fromRay U z γ p θ j
  let e := Ray.stop W V γ
  let T := e.exitTime V
  have hL := liveLogGood_of_prefixes hEx hCons hG
  have hH := liveHistoryGood_of_prefixes hEx hCons hG
  obtain ⟨hTI,hEq,hStop⟩ := stop_is_live_record hEx hCons hG hV
  have hPosT : A.pos T=e.η T+z := by
    change (Passage.fromRay U z γ p θ j).pos T=e.η T+z
    rw [pos_eq_atPoint hL p θ j hTI]
    unfold Ray.atPoint
    rw [hEq]
  have hOut : A.pos T∉(fun w : ℂ=>w+z) '' points V := by
    rw [hPosT]
    rintro ⟨w,hw,he⟩
    exact hStop.1 ((add_right_cancel he) ▸ hw)
  have hTI' : t<T := by
    by_contra! ht
    exact hOut (hRoom (subset_closure (mem_image_of_mem _ ⟨hTI,ht⟩)))
  have htIn : A.pos t∈(fun w : ℂ=>w+z) '' points V :=
    hRoom (subset_closure (mem_image_of_mem _ ⟨hFresh.2.1 ⟨hst.le,le_rfl⟩,le_rfl⟩))
  have hLast : A.pos T≠A.pos t := fun he=>hOut (he.symm ▸ htIn)
  have h := covers_actual_prefix hL hH p θ j hst hTI' hTI hFresh hLast
  change Covers (((Ray.atClock W γ T).prefixTo T).map (translate z),A.piece s t) at h
  rw [hEq] at h
  exact h

end IGBlueprint.Lib.N27_5CompactCover

#print axioms IGBlueprint.Lib.N27_5CompactCover.exists_inside_exhaustion
#print axioms IGBlueprint.Lib.N27_5CompactCover.stop_is_live_record
#print axioms IGBlueprint.Lib.N27_5CompactCover.covers_stop_of_prefix
