import IGBlueprint.Lib.N28_2LateProjectSecants
import IGBlueprint.Lib.N28_2ActualLocalArc

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- The carried secants of a genuine maximal ray landing away from
its initial seed are continuous and represent every secant of a
whole final live interval, including arbitrary deck indices. -/
theorem actual_late_projected_secants {V : Window} {z x : ℂ} {γ : Ray}
    {p : Seed} {θ : ℝ} (j : ℤ) (hx : x≠z) (hLand : Ray.lands V z γ (pt x))
    (hE : Exhausts (around V z) (exhauster (around V z)))
    (hc : Ray.consistent (exhauster (around V z)) γ)
    (hg : ∀ n,(γ n).geometricTo (Ray.endTime (around V z) γ n))
    (hl : ∀ n,(γ n).simpleLiftTo (Ray.endTime (around V z) γ n)) :
    let b := Passage.fromRay V z γ p θ j
    ∃ s∈b.I,let J := b.I∩Ioi s
      ContinuousOn b.pos J ∧ InjOn b.pos J ∧ liftedSecants J b.pos b.arg := by
  let U := around V z
  let a := Passage.logLine U γ p θ j
  have hI : IsOpen a.I := isOpen_live_clock hE hc hg
  have hIn : a.I.Nonempty := ⟨Ray.endTime U γ 0,⟨0,le_rfl⟩⟩
  have haC : ContinuousOn a.pos a.I :=
    (by unfold deck; fun_prop : Continuous (deck j)).comp_continuousOn
      (continuousOn_logPath_live hE hc hg hl)
  have haI : InjOn a.pos a.I := by
    intro s hs t ht he
    apply injOn_logPath_live hE hc hg hl hs ht
    exact add_right_cancel he
  have hdown : ∀ s∈a.I,Iic s⊆a.I := by
    intro s hs t ht
    obtain ⟨n,hn⟩ := hs
    exact ⟨n,ht.trans hn⟩
  have hNext : ∀ s∈a.I,∃ t∈a.I,s<t := by
    rintro s ⟨n,hn⟩
    exact ⟨Ray.endTime U γ (n+1),⟨n+1,le_rfl⟩,hn.trans_lt (exitTime_strict_next hE hc hg n)⟩
  have haL : Tendsto (Complex.re ∘ a.pos) atBot atBot := by
    have he : Complex.re ∘ a.pos = Complex.re ∘ Ray.logPath U γ := by
      funext t
      simp [a,Passage.logLine,deck]
    rw [he]
    exact logPath_re_atBot hE hc hg hl
  have hS := (logSecants_spec_on_initial hI hdown hIn haC haI haL).1
  have hExp : Tendsto (fun t=>Complex.exp (a.pos t)) (late a.I) (𝓝 (x-z)) := by
    apply ((landed_live_tendsto hLand).sub_const z).congr'
    obtain ⟨s,hs⟩ := hIn
    apply (eventually_late_iff hIn).2
    refine ⟨s,hs,fun t ht _=>?_⟩
    have h := passage_pos_live (p:=p) (θ:=θ) j hg hl ht
    change Complex.exp (a.pos t)+z=Ray.atPoint V z γ t at h
    rw [←h,add_sub_cancel_right]
  obtain ⟨w,hw,_⟩ := late_log_lift_limit hIn (ordConnected_live_clock U γ)
    hNext haC (sub_ne_zero.2 hx) hExp
  exact project_secants_on_late_tail hIn haC haI hS z w hw

end IGBlueprint.Lib.N28_2
