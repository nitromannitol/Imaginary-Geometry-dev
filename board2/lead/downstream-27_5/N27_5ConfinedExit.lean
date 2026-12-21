import IGBlueprint.Lib.N27_5ProperFieldMove
import IGBlueprint.Lib.N27_5ConfinedCover
import IGBlueprint.Lib.N27_5CompactCover
import IGBlueprint.Lib.N27_5ExitList
import IGBlueprint.Lib.N21_3Chart

/-! ShortHelpers' actual confined merger is a success for one fixed
centered compact-exit/buffer pair in the area-integrated recruitment
test. The selected pair contains the entire original stopped history. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N27_5ConfinedExit
open N27_5CoverEvent N27_5ConfinedCover N27_5CompactCover N27_5ExitList N27_5LiveHistory
open N27_5SampleLiveLog N27_5MarkedLogLaw

/-- The closed full marked history of an actual helper is fitted inside
a centered rational window pair, which records its matched original
directed subarc before compact exit. -/
theorem exists_covering_exit_of_confinedHelper {U D : Window} (hDU : D≤U) (hU : U≠⊤)
    {z : ℂ} {γ : Ray} {a : Passage} {r u v s t : ℝ}
    (hEx : Exhausts (around U z) (exhauster (around U z)))
    (hCons : Ray.consistent (exhauster (around U z)) γ)
    (hG : ∀ n,PrefixLogGood (γ n) (Ray.endTime (around U z) γ n))
    (p : Seed) (θ : ℝ) (j : ℤ) {O : Set ℂ}
    (hru : r<u) (hus : u≤s) (hst : s<t) (htv : t≤v)
    (ha : a.freshInterval r v)
    (hConf : a.confinedHelper (Passage.fromRay U z γ p θ j) p.q r u v O)
    (hOD : O⊆points D) (haD : a.pos '' Icc r v⊆points D) :
    ∃ i : PairIndex,exitWindow (inner i) (around U z) ∧
      (fun w : ℂ=>w+z) '' closure (points (outer i))⊆points D ∧
      Covers (((Ray.stop (around U z) (inner i) γ).exitPath (inner i)).map (translate z),a.piece s t) := by
  let W := around U z
  let b := Passage.fromRay U z γ p θ j
  obtain ⟨x,y,hFr,hEq,hRoom⟩ := confinedHelper_subarc hru hus hst htv ha hConf hOD haD
  have hL := liveLogGood_of_prefixes hEx hCons hG
  have hH := liveHistoryGood_of_prefixes hEx hCons hG
  have hy : Ray.live W γ y := hFr.2.1 ⟨hFr.1.le,le_rfl⟩
  let e := Ray.atClock W γ y
  have hTrace : b.earlier y=(fun w : ℂ=>w+z) '' e.trace y :=
    earlier_eq_marked_trace hL hH p θ j hy
  obtain ⟨hc,h0,_⟩ := hH y hy
  have hCl : IsClosed (e.trace y) := N21_3.isClosed_trace e y h0 hc.continuousOn
  have hK : IsCompact (e.trace y) := by
    have h := N21_3.isCompact_closure_trace (e:=e) ⟨hc,h0⟩ y
    rwa [hCl.closure_eq] at h
  have hConnected : IsConnected (e.trace y) := isConnected_history hc.continuousOn h0
  let O₀ : Window := ⟨(fun w : ℂ=>w+z) ⁻¹' points D,D.isOpen.preimage (continuous_id.add continuous_const)⟩
  have hKO : e.trace y⊆points O₀ := by
    intro w hw
    change w+z∈points D
    apply hRoom
    rw [hTrace]
    exact ⟨w,hw,rfl⟩
  obtain ⟨i,hi,hInside⟩ := exists_exit_pair hK hConnected (mem_insert _ _) hKO
  have hOW : points O₀⊆points W := by
    unfold W
    rw [N27_5ProperFieldMove.points_around_eq hU z]
    exact fun w hw=>hDU hw
  have hV : exitWindow (inner i) W := by
    refine ⟨i.2.1.1,i.2.1.2.1,i.2.1.2.2.1,?_⟩
    exact i.2.1.2.2.2.trans (subset_closure.trans (hInside.2.trans hOW))
  have hClear : (fun w : ℂ=>w+z) '' closure (points (outer i))⊆points D := by
    rintro _ ⟨w,hw,rfl⟩
    exact hInside.2 hw
  have hInner : b.earlier y⊆(fun w : ℂ=>w+z) '' points (inner i) := by
    rw [hTrace]
    exact image_mono hi
  have hCover := covers_stop_of_prefix hEx hCons hG hV p θ j hFr.1 hFr hInner
  refine ⟨i,hV,hClear,?_⟩
  rwa [hEq]

end IGBlueprint.Lib.N27_5ConfinedExit

#print axioms IGBlueprint.Lib.N27_5ConfinedExit.exists_covering_exit_of_confinedHelper
