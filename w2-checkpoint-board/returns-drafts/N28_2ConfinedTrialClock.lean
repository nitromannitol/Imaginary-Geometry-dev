import IGBlueprint.Lib.N28_2LocalCodeConsistency
import IGBlueprint.Lib.N28_2LiveClock

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N21_2 N20_0

/-- A confined reference maximal ray has the same whole live clock
when read by the compact exits of a smaller trial cap. The two
exhaustions recover the exact same marked prefix at each live
clock; the cap need not contain the eventual landing point. -/
theorem confined_trial_clock {U C : Window} {a : Ray}
    (hU : Exhausts U (exhauster U)) (hC : Exhausts C (exhauster C)) (hCU : C≤U)
    (ha : Ray.consistent (exhauster U) a)
    (hg : ∀ n,(a n).geometricTo (Ray.endTime U a n)) (hc : ∀ n,a n∈planeCont)
    (hCover : ∀ i,∃ j,(a i).trace (Ray.endTime U a i)⊆points (exhauster C j)) :
    let b := fun n=>Ray.stop U (exhauster C n) a
    Ray.consistent (exhauster C) b ∧
      (∀ n,(b n).geometricTo (Ray.endTime C b n)) ∧ (∀ n,b n∈planeCont) ∧
      (∀ i,∃ j,Ray.endTime U a i≤Ray.endTime C b j) ∧
      (∀ t,Ray.live U a t ↔ Ray.live C b t) ∧
      ∀ t,Ray.live U a t → Ray.atClock U a t=Ray.atClock C b t := by
  intro b
  have hV (n : ℕ) : exitWindow (exhauster C n) U :=
    ⟨(hC.1 n).1.1,(hC.1 n).1.2.1,(hC.1 n).1.2.2.1,(hC.1 n).1.2.2.2.trans hCU⟩
  have hUSub (n : ℕ) := exhaustion_contains_exit hU (hV n)
  have hR (n : ℕ) {m : ℕ} (hm : insideCompactly (exhauster C n) (exhauster U m)) :
      Ray.endTime C b n≤Ray.endTime U a m ∧
      b n=(a m).absolute (Ray.endTime C b n) ∧
      (b n).stoppedAt (exhauster C n) := by
    have h := stop_eq_later_exit hU ha hg (fun n=>(hc n).1.2) (hV n) hm
    change b n=(a m).exitRay (exhauster C n) at h
    obtain ⟨hle,he,hStop⟩ := N22_1.stoppedAt_restrict (hV n).1
      (subset_closure.trans hm.2) (ha m).1 (hc m).1.2 (hg m).1
    have hTime : Ray.endTime C b n=(a m).exitTime (exhauster C n) := by
      change (b n).exitTime (exhauster C n)=_
      rwa [h]
    exact ⟨hTime.symm ▸ hle,by rw [hTime];exact h,h.symm ▸ hStop⟩
  have hbCont (n : ℕ) : b n∈planeCont := by
    obtain ⟨m,hm⟩ := hUSub n
    rw [(hR n hm).2.1]
    exact ⟨⟨(hc m).1.1.comp (continuous_const.min continuous_id),
      (hc m).1.2.comp (continuous_const.min continuous_id)⟩,(hc m).2.comp (continuous_const.min continuous_id)⟩
  have hbGeo (n : ℕ) : (b n).geometricTo (Ray.endTime C b n) := by
    obtain ⟨m,hm⟩ := hUSub n
    rw [(hR n hm).2.1]
    exact N30_1PastGeometry.geometricTo_absolute (hg m) (hR n hm).1
  have hb (n : ℕ) : (b n).stoppedAt (exhauster C n) ∧
      (b (n+1)).exitRay (exhauster C n)=b n := by
    obtain ⟨m,hm⟩ := hUSub n
    have hStop := (hR n hm).2.2
    have he := localTrialCode_consistent hU hC hCU ha hg hc (Nat.le_succ n)
    have hCode : encodePlane (b n)=encodePlane ((b (n+1)).exitRay (exhauster C n)) := by
      rw [localTrialCode_eq hc] at he
      change encodePlane (b n)=encodePlane ((planeContinuous (decodePlane (encodePlane (b (n+1))))).exitRay (exhauster C n)) at he
      simpa [decodePlane_encode (hbCont (n+1)),planeContinuous,hbCont (n+1)] using he
    have hCont : (b (n+1)).exitRay (exhauster C n)∈planeCont := by
      exact ⟨⟨(hbCont (n+1)).1.1.comp (continuous_const.min continuous_id),
        (hbCont (n+1)).1.2.comp (continuous_const.min continuous_id)⟩,
        (hbCont (n+1)).2.comp (continuous_const.min continuous_id)⟩
    have hEq := congrArg decodePlane hCode
    rw [decodePlane_encode (hbCont n),decodePlane_encode hCont] at hEq
    exact ⟨hStop,hEq.symm⟩
  have hCons : Ray.consistent (exhauster C) b := hb
  have hMonU : Monotone (fun n=>points (exhauster U n)) :=
    monotone_nat_of_le_succ fun n=>subset_closure.trans (hU.1 n).2.2
  have hMonC (n : ℕ) : points (exhauster C n)⊆points (exhauster C (n+1)) :=
    subset_closure.trans (hC.1 n).2.2
  have hTimeCover (i : ℕ) : ∃ j,Ray.endTime U a i≤Ray.endTime C b j := by
    obtain ⟨j,hj⟩ := hCover i
    obtain ⟨m₀,hm₀⟩ := hUSub j
    let m := max i m₀
    have hm : insideCompactly (exhauster C j) (exhauster U m) :=
      ⟨hm₀.1,hm₀.2.trans (hMonU (le_max_right _ _))⟩
    have hEq := (absolute_exit_prefix (fun n=>hMonU (Nat.le_succ n)) ha (le_max_left i m₀)).2
    obtain ⟨_,he,hStop⟩ := hR j hm
    refine ⟨j,?_⟩
    by_contra! h
    have hOut : (b j).η (Ray.endTime C b j)∉points (exhauster C j) := hStop.1
    have hAt := congrArg (fun e : PlaneRay=>e.η (Ray.endTime C b j)) he
    change (b j).η (Ray.endTime C b j)=(a m).η (min (Ray.endTime C b j) (Ray.endTime C b j)) at hAt
    rw [min_self] at hAt
    rw [hAt] at hOut
    have hIn := hj (show (a i).η (Ray.endTime C b j)∈(a i).trace (Ray.endTime U a i) from
      Or.inr ⟨_,h.le,rfl⟩)
    rw [hEq] at hIn
    exact hOut (by simpa [PlaneRay.absolute,min_eq_right h.le] using hIn)
  have hLive (t : ℝ) : Ray.live U a t ↔ Ray.live C b t := by
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨j,hj⟩ := hTimeCover i
      exact ⟨j,hi.trans hj⟩
    · rintro ⟨j,hj⟩
      obtain ⟨m,hm⟩ := hUSub j
      exact ⟨m,hj.trans (hR j hm).1⟩
  refine ⟨hCons,hbGeo,hbCont,hTimeCover,hLive,?_⟩
  intro t ht
  obtain ⟨n,hn⟩ := (hLive t).1 ht
  obtain ⟨m,hm⟩ := hUSub n
  obtain ⟨hTime,hEq,_⟩ := hR n hm
  rw [selected_absolute_exit (fun n=>hMonU (Nat.le_succ n)) ha (hn.trans hTime),
    selected_absolute_exit hMonC hCons hn,hEq,N22_1.absolute_absolute,min_eq_right hn]

/-- The reference landing predicate passes through the confined
cap exhaustion with the same live points. -/
theorem confined_trial_lands {V W : Window} {z : ℂ} {a b : Ray} {w : Sph}
    (hCover : ∀ i,∃ j,Ray.endTime (around V z) a i≤Ray.endTime (around W z) b j)
    (hLive : ∀ t,Ray.live (around V z) a t ↔ Ray.live (around W z) b t)
    (hRead : ∀ t,Ray.live (around V z) a t →
      Ray.atClock (around V z) a t=Ray.atClock (around W z) b t)
    (hLand : Ray.lands V z a w) : Ray.lands W z b w := by
  intro ε hε
  obtain ⟨i,hi⟩ := hLand ε hε
  obtain ⟨j,hj⟩ := hCover i
  refine ⟨j,fun t ht hlt=>?_⟩
  have ht' := (hLive t).2 ht
  have h := hi t ht' (hj.trans_lt hlt)
  rwa [Ray.atPoint,hRead t ht'] at h


end IGBlueprint.Lib.N28_2
