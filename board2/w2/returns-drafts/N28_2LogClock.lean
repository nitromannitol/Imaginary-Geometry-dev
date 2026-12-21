import IGBlueprint.Lib.N28_2LiveClock
import IGBlueprint.Lib.N28_2LogTipContinuous
import IGBlueprint.Lib.N29_1

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The same tip logarithm is read at an earlier cursor and on any
later recorded exit, with its actual absolute deck. -/
theorem logPath_eq_later_exit {U : Window} {γ : Ray}
    (hV : ∀ i, points (exhauster U i) ⊆ points (exhauster U (i+1)))
    (hc : Ray.consistent (exhauster U) γ) {n : ℕ} {t : ℝ}
    (ht : t ≤ Ray.endTime U γ n) : Ray.logPath U γ t = (γ n).tipLog t := by
  unfold Ray.logPath
  rw [selected_absolute_exit hV hc ht,N29_1.tipLog_absolute le_rfl]

/-- At an arbitrary live time the logarithm of the actual compact
exit code is continuous, using a strictly later recorded exit and
the finite-prefix boundary-log estimate. -/
theorem continuousOn_logPath_live {U : Window} {γ : Ray}
    (hE : Exhausts U (exhauster U)) (hc : Ray.consistent (exhauster U) γ)
    (hg : ∀ n, (γ n).geometricTo (Ray.endTime U γ n))
    (hl : ∀ n, (γ n).simpleLiftTo (Ray.endTime U γ n)) :
    ContinuousOn (Ray.logPath U γ) {t | Ray.live U γ t} := by
  have hV (i : ℕ) : points (exhauster U i) ⊆ points (exhauster U (i+1)) :=
    subset_closure.trans (hE.1 i).2.2
  intro t ht
  obtain ⟨n,hn⟩ := ht
  let T := Ray.endTime U γ (n+1)
  let e := γ (n+1)
  have htT : t<T := hn.trans_lt (exitTime_strict_next hE hc hg n)
  obtain ⟨f,_,_,hf⟩ := hl (n+1)
  have hne (u : ℝ) (hu : u≤T) : e.η u≠0 := by
    rw [← hf u hu]
    exact Complex.exp_ne_zero _
  obtain ⟨hU,hη,hne'⟩ := stopped_continuous_nonzero (hc (n+1)).1 (hg (n+1)) hne
  have hc₀ : ContinuousAt e.tipLog t := continuousAt_tipLog_prefix (hg (n+1)) hU hη hne' htT
  have he : EqOn (Ray.logPath U γ) e.tipLog (Iic T) := fun u hu => logPath_eq_later_exit hV hc hu
  exact ((hc₀.continuousWithinAt.congr he (he htT.le)).continuousAt
    (Iic_mem_nhds htT)).continuousWithinAt

end IGBlueprint.Lib.N28_2
