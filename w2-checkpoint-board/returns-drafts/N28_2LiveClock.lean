import IGBlueprint.Lib.N28_2ExitClockCore
import IGBlueprint.Lib.N29_1Deck

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The compact exhaustion gives strictly later recorded exit times.
In particular every live time has a genuine open time neighborhood. -/
theorem exitTime_strict_next {U : Window} {γ : Ray}
    (hE : Exhausts U (exhauster U)) (hc : Ray.consistent (exhauster U) γ)
    (hg : ∀ n, (γ n).geometricTo (Ray.endTime U γ n)) (n : ℕ) :
    Ray.endTime U γ n < Ray.endTime U γ (n+1) := by
  have hV (i : ℕ) : points (exhauster U i) ⊆ points (exhauster U (i+1)) :=
    subset_closure.trans (hE.1 i).2.2
  obtain ⟨hle,he⟩ := adjacent_absolute_exit hV hc n
  refine lt_of_le_of_ne hle fun h => ?_
  have hClosure : (γ n).η (Ray.endTime U γ n)∈closure (points (exhauster U n)) := by
    apply mem_closure_of_tendsto (((hg n).2.2.1 _ (mem_Iic.2 le_rfl)).mono Iio_subset_Iic_self)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hc n).1.2.1 t ht
  have htip := (hE.1 n).2.2 hClosure
  have hpos := congrArg (fun a : PlaneRay => a.η (Ray.endTime U γ n)) he
  change (γ n).η (Ray.endTime U γ n)=(γ (n+1)).η (min (Ray.endTime U γ n) (Ray.endTime U γ n)) at hpos
  rw [min_self] at hpos
  rw [hpos,h] at htip
  exact (hc (n+1)).1.1 htip

theorem isOpen_live_clock {U : Window} {γ : Ray}
    (hE : Exhausts U (exhauster U)) (hc : Ray.consistent (exhauster U) γ)
    (hg : ∀ n, (γ n).geometricTo (Ray.endTime U γ n)) : IsOpen {t | Ray.live U γ t} := by
  have he : {t | Ray.live U γ t} = ⋃ n, Iio (Ray.endTime U γ n) := by
    ext t
    constructor
    · rintro ⟨n,hn⟩
      exact mem_iUnion.2 ⟨n+1,hn.trans_lt (exitTime_strict_next hE hc hg n)⟩
    · intro ht
      obtain ⟨n,hn⟩ := mem_iUnion.1 ht
      exact ⟨n,hn.le⟩
  rw [he]
  exact isOpen_iUnion fun _ => isOpen_Iio

theorem ordConnected_live_clock (U : Window) (γ : Ray) : OrdConnected {t | Ray.live U γ t} := by
  refine ⟨fun x hx y hy t ht => ?_⟩
  obtain ⟨n,hn⟩ := hy
  exact ⟨n,ht.2.trans hn⟩

/-- The physical projected passage always reads the actual live
cursor, including arbitrary deck indices. -/
theorem passage_pos_live {U : Window} {z : ℂ} {γ : Ray} {p : Seed} {θ t : ℝ} (j : ℤ)
    (hg : ∀ n, (γ n).geometricTo (Ray.endTime (around U z) γ n))
    (hl : ∀ n, (γ n).simpleLiftTo (Ray.endTime (around U z) γ n))
    (ht : Ray.live (around U z) γ t) :
    (Passage.fromRay U z γ p θ j).pos t = Ray.atPoint U z γ t := by
  obtain ⟨hgeo,f,_,_,hf⟩ := selected_live_geometry ht hg hl
  have hne : (Ray.atClock (around U z) γ t).η t ≠ 0 := by
    rw [← hf t le_rfl]
    exact Complex.exp_ne_zero _
  change Complex.exp (deck j (Ray.logPath (around U z) γ t)) + z = _
  rw [N29_1.exp_deck]
  exact congrArg (· + z) (N29_1.exp_tipLog (hgeo.2.2.2 t le_rfl).2.1 hne)

/-- The projected passage is continuous on the full live interval.
The proof uses the actual later compact exit to control a whole
neighborhood of each live time. -/
theorem continuousOn_passage_live {U : Window} {z : ℂ} {γ : Ray} {p : Seed} {θ : ℝ} (j : ℤ)
    (hE : Exhausts (around U z) (exhauster (around U z)))
    (hc : Ray.consistent (exhauster (around U z)) γ)
    (hg : ∀ n, (γ n).geometricTo (Ray.endTime (around U z) γ n))
    (hl : ∀ n, (γ n).simpleLiftTo (Ray.endTime (around U z) γ n)) :
    ContinuousOn (Passage.fromRay U z γ p θ j).pos (Passage.fromRay U z γ p θ j).I := by
  intro t ht
  have hV (i : ℕ) : points (exhauster (around U z) i) ⊆ points (exhauster (around U z) (i+1)) :=
    subset_closure.trans (hE.1 i).2.2
  obtain ⟨n,hn⟩ := ht
  let T := Ray.endTime (around U z) γ (n+1)
  have htT : t < T := hn.trans_lt (exitTime_strict_next hE hc hg n)
  have hlive : Ray.live (around U z) γ T := ⟨n+1,le_rfl⟩
  have hcont : ContinuousWithinAt (fun u => (Ray.atClock (around U z) γ T).η u + z) (Iic T) t :=
    ((selected_live_geometry hlive hg hl).1.2.2.1.add continuousOn_const) t htT.le
  have he : EqOn (Passage.fromRay U z γ p θ j).pos
      (fun u => (Ray.atClock (around U z) γ T).η u + z) (Iic T) := by
    intro u hu
    rw [passage_pos_live j hg hl ⟨n+1,hu⟩,Ray.atPoint,
      selected_physical_past hV hc hu hlive]
  exact ((hcont.congr he (he htT.le)).continuousAt (Iic_mem_nhds htT)).continuousWithinAt

end IGBlueprint.Lib.N28_2
