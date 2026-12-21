import IGBlueprint.Lib.N28_2LocalStopCode
import IGBlueprint.Lib.N28_2LiveClock
import Mathlib.Topology.Order.MonotoneConvergence

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A reference helper confined through its landing in a compact
physical region has all prelanding prefixes in one fixed compact exit
record of the actual helper in the larger domain. The later record
can continue through the landing because it lies in its interior. -/
theorem compact_prefix_continuation {C U : Window} {a b : Ray} {K : Set ℂ}
    (hC : Exhausts C (exhauster C)) (hU : Exhausts U (exhauster U))
    (ha : Ray.consistent (exhauster C) a) (hb : Ray.consistent (exhauster U) b)
    (hga : ∀ n,(a n).geometricTo (Ray.endTime C a n))
    (hcb : ∀ n,Continuous (b n).η)
    (hK : IsCompact K) (hKU : K⊆points U)
    (hConf : ∀ n,(a n).trace (Ray.endTime C a n)⊆K)
    (hEq : ∀ n,∃ m,Ray.endTime C a n≤Ray.endTime U b m ∧
      a n=(b m).absolute (Ray.endTime C a n)) :
    ∃ j : ℕ,∃ T : ℝ,T<Ray.endTime U b j ∧
      (∀ n,Ray.endTime C a n<T ∧ a n=(b j).absolute (Ray.endTime C a n)) ∧
      Tendsto (Ray.endTime C a) atTop (𝓝 T) ∧
      (b j).η T∈K ∧
      (∀ t<T,Ray.live C a t ∧ Ray.atClock C a t=(b j).absolute t) := by
  have hMono : Monotone (fun i=>points (exhauster U i)) :=
    monotone_nat_of_le_succ fun i=>subset_closure.trans (hU.1 i).2.2
  have hMon := fun i=>hMono (Nat.le_succ i)
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover (fun i=>points (exhauster U i))
    (fun i=>(exhauster U i).isOpen) (hU.2.symm ▸ hKU)
  let j := s.sup id
  have hj : K⊆points (exhauster U j) := by
    intro x hx
    obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.1 (hs hx)
    exact hMono (Finset.le_sup (f:=id) hi) hxi
  have hPrefix (n : ℕ) : Ray.endTime C a n<Ray.endTime U b j ∧
      a n=(b j).absolute (Ray.endTime C a n) := by
    obtain ⟨m₀,ht₀,he₀⟩ := hEq n
    let m := max j m₀
    have hjm : j≤m := le_max_left _ _
    obtain ⟨_,he₁⟩ := absolute_exit_prefix hMon hb (show m₀≤m from le_max_right _ _)
    have he' : a n=(b m).absolute (Ray.endTime C a n) := by
      rw [he₀,he₁,N22_1.absolute_absolute,min_eq_right ht₀]
    obtain ⟨_,hbj⟩ := absolute_exit_prefix hMon hb hjm
    have hlt : Ray.endTime C a n<Ray.endTime U b j := by
      by_contra! h
      have hmK := hConf n (show (a n).η (Ray.endTime U b j)∈(a n).trace (Ray.endTime C a n) from
        Or.inr ⟨_,h,rfl⟩)
      rw [he'] at hmK
      have hnK : (b m).η (Ray.endTime U b j)∈K := by simpa [PlaneRay.absolute,min_eq_right h] using hmK
      have htip : (b j).η (Ray.endTime U b j)∈points (exhauster U j) := by
        rw [hbj];simpa [PlaneRay.absolute] using hj hnK
      exact (hb j).1.1 htip
    refine ⟨hlt,?_⟩
    rw [hbj,N22_1.absolute_absolute,min_eq_right hlt.le]
    exact he'
  let T := ⨆ n,Ray.endTime C a n
  have hB : BddAbove (range (Ray.endTime C a)) := ⟨Ray.endTime U b j,by
    rintro _ ⟨n,rfl⟩;exact (hPrefix n).1.le⟩
  have hInc : StrictMono (Ray.endTime C a) := strictMono_nat_of_lt_succ
    (exitTime_strict_next hC ha hga)
  have hT : ∀ n,Ray.endTime C a n<T := fun n=>
    (hInc (Nat.lt_succ_self n)).trans_le (le_ciSup hB (n+1))
  have hLim : Tendsto (Ray.endTime C a) atTop (𝓝 T) := tendsto_atTop_ciSup hInc.monotone hB
  have hKtip : (b j).η T∈K := by
    have h := (hcb j).continuousAt.tendsto.comp hLim
    apply hK.isClosed.mem_of_tendsto h
    exact Filter.Eventually.of_forall fun n=>by
      have hh := hConf n (show (a n).η (Ray.endTime C a n)∈(a n).trace (Ray.endTime C a n) from
        Or.inr ⟨_,le_rfl,rfl⟩)
      rw [(hPrefix n).2] at hh
      simpa [PlaneRay.absolute] using hh
  have hTj : T<Ray.endTime U b j := by
    have hle : T≤Ray.endTime U b j := ciSup_le fun n=>(hPrefix n).1.le
    exact lt_of_le_of_ne hle fun he=>(hb j).1.1 (he ▸ hj hKtip)
  refine ⟨j,T,hTj,fun n=>⟨hT n,(hPrefix n).2⟩,hLim,hKtip,?_⟩
  intro t ht
  have hbelow : ∃ n,t≤Ray.endTime C a n := by
    by_contra! h
    exact (not_lt_of_ge (ciSup_le fun n=>(h n).le)) ht
  obtain ⟨n,hn⟩ := hbelow
  refine ⟨⟨n,hn⟩,?_⟩
  have hMonC : ∀ i,points (exhauster C i)⊆points (exhauster C (i+1)) :=
    fun i=>subset_closure.trans (hC.1 i).2.2
  rw [selected_absolute_exit hMonC ha hn,(hPrefix n).2,N22_1.absolute_absolute,min_eq_right hn]

/-- The same continuation from compact local stops of the larger-domain ray. -/
theorem component_continuation {C U : Window} {a b : Ray} {K : Set ℂ}
    (hC : Exhausts C (exhauster C)) (hU : Exhausts U (exhauster U)) (hCU : C≤U)
    (ha : Ray.consistent (exhauster C) a) (hb : Ray.consistent (exhauster U) b)
    (hga : ∀ n,(a n).geometricTo (Ray.endTime C a n))
    (hgb : ∀ n,(b n).geometricTo (Ray.endTime U b n))
    (hcb : ∀ n,Continuous (b n).η)
    (hK : IsCompact K) (hKU : K⊆points U)
    (hConf : ∀ n,(a n).trace (Ray.endTime C a n)⊆K)
    (hEq : ∀ n,a n=Ray.stop U (exhauster C n) b) :
    ∃ j : ℕ,∃ T : ℝ,T<Ray.endTime U b j ∧
      (∀ n,Ray.endTime C a n<T ∧ a n=(b j).absolute (Ray.endTime C a n)) ∧
      Tendsto (Ray.endTime C a) atTop (𝓝 T) ∧
      (b j).η T∈K ∧
      (∀ t<T,Ray.live C a t ∧ Ray.atClock C a t=(b j).absolute t) := by
  apply compact_prefix_continuation hC hU ha hb hga hcb hK hKU hConf
  intro n
  let V := exhauster C n
  have hVU : exitWindow V U := ⟨(hC.1 n).1.1,(hC.1 n).1.2.1,
    (hC.1 n).1.2.2.1,(hC.1 n).1.2.2.2.trans hCU⟩
  obtain ⟨m,hm⟩ := exhaustion_contains_exit hU hVU
  have he : a n=(b m).exitRay V :=
    (hEq n).trans (stop_eq_later_exit hU hb hgb hcb hVU hm)
  obtain ⟨hT,_,_⟩ := N22_1.stoppedAt_restrict hVU.1 (subset_closure.trans hm.2)
    (hb m).1 (hcb m) (hgb m).1
  have htime : Ray.endTime C a n=(b m).exitTime V := by
    change (a n).exitTime V = _
    rwa [he]
  exact ⟨m,htime.symm ▸ hT,by rw [htime];exact he⟩

end IGBlueprint.Lib.N28_2
