import IGBlueprint.Lib.N28_2ComponentContinuation
import IGBlueprint.Lib.N15_1Screen

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- A bounded prelanding sequence with a live continuation has the
reference landing as its actual terminal point in the larger record.
Every earlier point is the literal absolutely marked reference read. -/
theorem compact_prefix_landing {V W : Window} {z : ℂ} {a b : Ray} {K : Set ℂ} {w : Sph}
    (hV : Exhausts (around V z) (exhauster (around V z)))
    (hW : Exhausts W (exhauster W))
    (ha : Ray.consistent (exhauster (around V z)) a)
    (hb : Ray.consistent (exhauster W) b)
    (hga : ∀ n,(a n).geometricTo (Ray.endTime (around V z) a n))
    (hcb : ∀ n,Continuous (b n).η)
    (hK : IsCompact K) (hKW : K⊆points W)
    (hConf : ∀ n,(a n).trace (Ray.endTime (around V z) a n)⊆K)
    (hEq : ∀ n,∃ m,Ray.endTime (around V z) a n≤Ray.endTime W b m ∧
      a n=(b m).absolute (Ray.endTime (around V z) a n))
    (hLand : Ray.lands V z a w) :
    ∃ j : ℕ,∃ T : ℝ,T<Ray.endTime W b j ∧
      pt ((b j).η T+z)=w ∧
      (∀ t<T,Ray.live (around V z) a t ∧
        Ray.atClock (around V z) a t=(b j).absolute t) := by
  obtain ⟨j,T,hT,hPrefix,hLim,hKT,hLive⟩ :=
    compact_prefix_continuation hV hW ha hb hga hcb hK hKW hConf hEq
  refine ⟨j,T,hT,?_,hLive⟩
  let d := sdist (pt ((b j).η T+z)) w
  by_contra hne
  have hd : 0<d := N15_1.sdist_pos hne
  obtain ⟨i,hi⟩ := hLand (d/2) (half_pos hd)
  have hdist : Tendsto (fun n=>sdist (pt ((b j).η (Ray.endTime (around V z) a n)+z)) w)
      atTop (𝓝 d) := by
    apply (CurveRepMeasurable.continuous_sdist.tendsto (pt ((b j).η T+z),w)).comp
    exact (OnePoint.continuous_coe.continuousAt.tendsto.comp
      (((hcb j).continuousAt.tendsto.comp hLim).add tendsto_const_nhds)).prodMk_nhds tendsto_const_nhds
  have hAbove := hdist.eventually (gt_mem_nhds (half_lt_self hd))
  have hInc : StrictMono (Ray.endTime (around V z) a) :=
    strictMono_nat_of_lt_succ (exitTime_strict_next hV ha hga)
  have hBelow : ∀ᶠ n in atTop,
      sdist (pt ((b j).η (Ray.endTime (around V z) a n)+z)) w<d/2 := by
    filter_upwards [eventually_gt_atTop i] with n hn
    have h := hi (Ray.endTime (around V z) a n) ⟨n,le_rfl⟩ (hInc hn)
    rw [Ray.atPoint,(hLive _ (hPrefix n).1).2] at h
    simpa [PlaneRay.absolute] using h
  exact (hAbove.and hBelow).exists.elim fun _ hn=> (not_lt_of_ge hn.1.le) hn.2

end IGBlueprint.Lib.N28_2
