import IGBlueprint.Lib.N28_2MaximalStopLaw
import IGBlueprint.Lib.N28_2ExitClockCore
import IGBlueprint.Lib.N22_1Nested

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The stop defined using the first exhaustion index can equally
be read from any later index whose exit region covers the window. -/
theorem stop_eq_later_exit {U V : Window} {a : Ray}
    (hE : Exhausts U (exhauster U)) (hc : Ray.consistent (exhauster U) a)
    (hg : ∀ n,(a n).geometricTo (Ray.endTime U a n))
    (hCont : ∀ n,Continuous (a n).η) (hV : exitWindow V U)
    {n : ℕ} (hn : insideCompactly V (exhauster U n)) :
    Ray.stop U V a=(a n).exitRay V := by
  let j := sInf {i | insideCompactly V (exhauster U i)}
  have hj : insideCompactly V (exhauster U j) := Nat.sInf_mem ⟨n,hn⟩
  have hjn : j≤n := Nat.sInf_le hn
  have hMono : Monotone (fun i=>points (exhauster U i)) :=
    monotone_nat_of_le_succ fun i=>subset_closure.trans (hE.1 i).2.2
  have he := (absolute_exit_prefix (fun i=>hMono (Nat.le_succ i)) hc hjn).2
  have htime : (a n).exitTime (exhauster U j)=Ray.endTime U a j := by
    have hz := (hc j).1.1
    rw [he] at hz
    have hh : (a n).η (Ray.endTime U a j)∉points (exhauster U j) := by
      simpa [PlaneRay.absolute] using hz
    have hp (s : ℝ) (hs : s<Ray.endTime U a j) : (a n).η s∈points (exhauster U j) := by
      have h := (hc j).1.2.1 s hs
      rw [he] at h
      simpa [PlaneRay.absolute,min_eq_right hs.le] using h
    have h := N22_1.exitTime_absolute_of_first (absolute_exit_prefix (fun i=>hMono (Nat.le_succ i)) hc hjn).1 hh hp
    change ((a n).absolute (Ray.endTime U a n)).exitTime (exhauster U j)=_ at h
    rw [show (a n).absolute (Ray.endTime U a n)=a n from (hc n).1.2.2] at h
    exact h
  change (a j).exitRay V=(a n).exitRay V
  rw [he,←htime,←PlaneRay.exitRay]
  exact N22_1.exitRay_nested hV.1 (hE.1 j).1.1 (subset_closure.trans hj.2)
    (hMono hjn) (hc n).1 (hCont n) (hg n).1

/-- A confined reference ray determines each of its absolute prefixes
inside any other ambient maximal ray with the same compact local stops.
The second ray may continue past the boundary of the reference domain. -/
theorem confined_local_prefixes {U W C : Window} {a b : Ray}
    (hU : Exhausts U (exhauster U)) (hW : Exhausts W (exhauster W))
    (hC : Exhausts C (exhauster C)) (hCU : C≤U) (hCW : C≤W)
    (ha : Ray.consistent (exhauster U) a) (hb : Ray.consistent (exhauster W) b)
    (hga : ∀ n,(a n).geometricTo (Ray.endTime U a n))
    (hgb : ∀ n,(b n).geometricTo (Ray.endTime W b n))
    (hca : ∀ n,Continuous (a n).η) (hcb : ∀ n,Continuous (b n).η)
    (hCover : ∀ i,∃ j,(a i).trace (Ray.endTime U a i)⊆points (exhauster C j))
    (hEq : ∀ j,Ray.stop U (exhauster C j) a=Ray.stop W (exhauster C j) b) :
    ∀ i,∃ m,Ray.endTime U a i≤Ray.endTime W b m ∧
      a i=(b m).absolute (Ray.endTime U a i) := by
  intro i
  have hMono : Monotone (fun i=>points (exhauster U i)) :=
    monotone_nat_of_le_succ fun i=>subset_closure.trans (hU.1 i).2.2
  obtain ⟨j,hj⟩ := hCover i
  let V := exhauster C j
  have hVU : exitWindow V U := ⟨(hC.1 j).1.1,(hC.1 j).1.2.1,
    (hC.1 j).1.2.2.1,(hC.1 j).1.2.2.2.trans hCU⟩
  have hVW : exitWindow V W := ⟨(hC.1 j).1.1,(hC.1 j).1.2.1,
    (hC.1 j).1.2.2.1,(hC.1 j).1.2.2.2.trans hCW⟩
  obtain ⟨n₀,hn₀⟩ := exhaustion_contains_exit hU hVU
  obtain ⟨m,hm⟩ := exhaustion_contains_exit hW hVW
  let n := max i n₀
  have hin : i≤n := le_max_left _ _
  have hn : insideCompactly V (exhauster U n) :=
    ⟨hn₀.1,hn₀.2.trans (hMono (le_max_right _ _))⟩
  have hEq' : (a n).exitRay V=(b m).exitRay V :=
    (stop_eq_later_exit hU ha hga hca hVU hn).symm.trans
      ((hEq j).trans (stop_eq_later_exit hW hb hgb hcb hVW hm))
  obtain ⟨hle,hea⟩ := absolute_exit_prefix (fun i=>hMono (Nat.le_succ i)) ha hin
  obtain ⟨hTa,hτa,hSa⟩ := N22_1.stoppedAt_restrict hVU.1
    (subset_closure.trans hn.2) (ha n).1 (hca n) (hga n).1
  obtain ⟨hTb,hτb,hSb⟩ := N22_1.stoppedAt_restrict hVW.1
    (subset_closure.trans hm.2) (hb m).1 (hcb m) (hgb m).1
  have hτ : (a n).exitTime V=(b m).exitTime V := by
    rw [←hτa,←hτb,hEq']
  let T := Ray.endTime U a i
  have hT : T≤(a n).exitTime V := by
    by_contra! h
    have hhit := hSa.1
    rw [hτa] at hhit
    change (a n).η (min ((a n).exitTime V) ((a n).exitTime V))∉points V at hhit
    rw [min_self] at hhit
    have hh := hj (show (a i).η ((a n).exitTime V)∈(a i).trace T from
      Or.inr ⟨_,h.le,rfl⟩)
    rw [hea] at hh
    exact hhit (by simpa [PlaneRay.absolute,min_eq_right h.le] using hh)
  have hTb' : T≤(b m).exitTime V := hτ ▸ hT
  refine ⟨m,hTb'.trans hTb,?_⟩
  calc
    a i = (a n).absolute T := hea
    _ = ((a n).exitRay V).absolute T := by
      change _ = ((a n).absolute ((a n).exitTime V)).absolute T
      rw [N22_1.absolute_absolute,min_eq_right hT]
    _ = ((b m).exitRay V).absolute T := congrArg (fun e : PlaneRay=>e.absolute T) hEq'
    _ = (b m).absolute T := by
      change ((b m).absolute ((b m).exitTime V)).absolute T = _
      rw [N22_1.absolute_absolute,min_eq_right hTb']

/-- Equality of all compact local stopped codes determines the
entire maximal ray whenever the first ray is confined to the local
window through every one of its compact exit records. This includes
its carried argument, so landing, confinement and terminal gap
predicates can be read from the same local exit sequence. -/
theorem confined_local_stops_determine {U C : Window} {a b : Ray}
    (hU : Exhausts U (exhauster U)) (hC : Exhausts C (exhauster C)) (hCU : C≤U)
    (ha : Ray.consistent (exhauster U) a) (hb : Ray.consistent (exhauster U) b)
    (hga : ∀ n,(a n).geometricTo (Ray.endTime U a n))
    (hgb : ∀ n,(b n).geometricTo (Ray.endTime U b n))
    (hca : ∀ n,Continuous (a n).η) (hcb : ∀ n,Continuous (b n).η)
    (hCover : ∀ i,∃ j,(a i).trace (Ray.endTime U a i)⊆points (exhauster C j))
    (hEq : ∀ j,Ray.stop U (exhauster C j) a=Ray.stop U (exhauster C j) b) : a=b := by
  have hMono : Monotone (fun i=>points (exhauster U i)) :=
    monotone_nat_of_le_succ fun i=>subset_closure.trans (hU.1 i).2.2
  have hMon := fun i=>hMono (Nat.le_succ i)
  funext i
  obtain ⟨j,hj⟩ := hCover i
  let V := exhauster C j
  have hVU : exitWindow V U := ⟨(hC.1 j).1.1,(hC.1 j).1.2.1,
    (hC.1 j).1.2.2.1,(hC.1 j).1.2.2.2.trans hCU⟩
  obtain ⟨n₀,hn₀⟩ := exhaustion_contains_exit hU hVU
  let n := max i n₀
  have hin : i≤n := le_max_left _ _
  have hn : insideCompactly V (exhauster U n) := ⟨hn₀.1,hn₀.2.trans (hMono (le_max_right _ _))⟩
  have hca' := stop_eq_later_exit hU ha hga hca hVU hn
  have hcb' := stop_eq_later_exit hU hb hgb hcb hVU hn
  have hEq' : (a n).exitRay V=(b n).exitRay V := hca'.symm.trans ((hEq j).trans hcb')
  obtain ⟨hle,hea⟩ := absolute_exit_prefix hMon ha hin
  obtain ⟨_,heb⟩ := absolute_exit_prefix hMon hb hin
  obtain ⟨hTa,hτa,hSa⟩ := N22_1.stoppedAt_restrict hVU.1 (subset_closure.trans hn.2) (ha n).1 (hca n) (hga n).1
  obtain ⟨hTb,hτb,hSb⟩ := N22_1.stoppedAt_restrict hVU.1 (subset_closure.trans hn.2) (hb n).1 (hcb n) (hgb n).1
  have hτ : (a n).exitTime V=(b n).exitTime V := by
    rw [←hτa,←hτb,hEq']
  let T := Ray.endTime U a i
  have hT : T≤(a n).exitTime V := by
    by_contra! h
    have hhit := hSa.1
    rw [hτa] at hhit
    change (a n).η (min ((a n).exitTime V) ((a n).exitTime V))∉points V at hhit
    rw [min_self] at hhit
    have hh := hj (show (a i).η ((a n).exitTime V)∈(a i).trace T from Or.inr ⟨_,h.le,rfl⟩)
    rw [hea] at hh
    exact hhit (by simpa [PlaneRay.absolute,min_eq_right h.le] using hh)
  have hTb' : T≤(b n).exitTime V := hτ ▸ hT
  have hprefix : a i=(b n).absolute T := by
    calc
      a i = (a n).absolute T := hea
      _ = ((a n).exitRay V).absolute T := by
        change _ = ((a n).absolute ((a n).exitTime V)).absolute T
        rw [N22_1.absolute_absolute,min_eq_right hT]
      _ = ((b n).exitRay V).absolute T := congrArg (fun e : PlaneRay=>e.absolute T) hEq'
      _ = (b n).absolute T := by
        change ((b n).absolute ((b n).exitTime V)).absolute T = _
        rw [N22_1.absolute_absolute,min_eq_right hTb']
  have hhit : (b n).η T∉points (exhauster U i) := by
    have h := (ha i).1.1
    rw [hprefix] at h
    simpa [PlaneRay.absolute,T] using h
  have hprev (s : ℝ) (hs : s<T) : (b n).η s∈points (exhauster U i) := by
    have h := (ha i).1.2.1 s hs
    rw [hprefix] at h
    simpa [PlaneRay.absolute,min_eq_right hs.le] using h
  have hbTime : (b n).exitTime (exhauster U i)=T := by
    have h := N22_1.exitTime_absolute_of_first (hTb'.trans hTb) hhit hprev
    change ((b n).absolute (Ray.endTime U b n)).exitTime (exhauster U i)=T at h
    rwa [show (b n).absolute (Ray.endTime U b n)=b n from (hb n).1.2.2] at h
  have hiTime : (b n).exitTime (exhauster U i)=Ray.endTime U b i := by
    have hhit' := (hb i).1.1
    have hprev' := (hb i).1.2.1
    rw [heb] at hhit' hprev'
    have hh : (b n).η (Ray.endTime U b i)∉points (exhauster U i) := by simpa [PlaneRay.absolute] using hhit'
    have hp (s : ℝ) (hs : s<Ray.endTime U b i) : (b n).η s∈points (exhauster U i) := by
      simpa [PlaneRay.absolute,min_eq_right hs.le] using hprev' s hs
    have h := N22_1.exitTime_absolute_of_first (absolute_exit_prefix hMon hb hin).1 hh hp
    change ((b n).absolute (Ray.endTime U b n)).exitTime (exhauster U i)=_ at h
    rwa [show (b n).absolute (Ray.endTime U b n)=b n from (hb n).1.2.2] at h
  rw [hprefix,←hbTime,hiTime,←heb]

end IGBlueprint.Lib.N28_2
