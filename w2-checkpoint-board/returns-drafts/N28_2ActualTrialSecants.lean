import IGBlueprint.Lib.N28_2ActualLateSecants
import IGBlueprint.Lib.N28_2LateChartSecants

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Real secant covariance on the actual maximal normalized
wall trial and the actual larger physical helper. Their capacity
clocks need only agree through the glued compact chart prefixes. -/
theorem actual_trial_secants {V W : Window} {x y w : ℂ} {γ d : Ray}
    {p : Seed} {θ₁ θ₂ : ℝ} (j : ℤ) (hw : w≠x)
    (hLand : Ray.lands V x γ (pt w))
    (hE : Exhausts (around V x) (exhauster (around V x)))
    (hC : Ray.consistent (exhauster (around V x)) γ)
    (hG : ∀ n,(γ n).geometricTo (Ray.endTime (around V x) γ n))
    (hL : ∀ n,(γ n).simpleLiftTo (Ray.endTime (around V x) γ n))
    (hE' : Exhausts (around W y) (exhauster (around W y)))
    (hC' : Ray.consistent (exhauster (around W y)) d)
    (hG' : ∀ n,(d n).geometricTo (Ray.endTime (around W y) d n))
    (hL' : ∀ n,(d n).simpleLiftTo (Ray.endTime (around W y) d n))
    {R : ℝ→ℝ} {T : ℝ} (hT : Ray.live (around W y) d T)
    (hR : ContinuousOn R {t|Ray.live (around V x) γ t})
    (hRm : StrictMonoOn R {t|Ray.live (around V x) γ t})
    (hRJ : MapsTo R {t|Ray.live (around V x) γ t} {t|Ray.live (around W y) d t})
    (hR0 : Tendsto R atBot atBot)
    (hRT : Tendsto R (late {t|Ray.live (around V x) γ t}) (𝓝[<] T))
    {U : Set ℂ} (hU : IsOpen U) (hUC : IsSimplyConnected U) (hx : x∈U)
    {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F U) (hFi : InjOn F U) (hy : F x=y)
    (hPos : ∀ t,Ray.live (around V x) γ t→Ray.atPoint W y d (R t)=F (Ray.atPoint V x γ t))
    (hP : ∀ t,Ray.live (around V x) γ t→Ray.atPoint V x γ t∈U)
    {K : ℂ→ℂ} {α : ℂ→ℝ} (hK : ContinuousOn K U) (hα : Lift U F α)
    (hKe : ∀ z∈U,Complex.exp (K z)=N4_2.dd F z x) (hKx : (K x).im=α x)
    {u : ℝ} (hu : Ray.live (around V x) γ u)
    (hMark : (Ray.logPath (around W y) d (R u)).im-(Ray.logPath (around V x) γ u).im=
      (K (Ray.atPoint V x γ u)).im)
    {M : ℂ×ℂ→ℝ} (hMc : ContinuousOn M (U×ˢU))
    (hM : ∀ z∈U×ˢU,ArgOf (M z) (N4_2.dd F z.1 z.2))
    (hMDiag : ∀ z∈U,M (z,z)=α z) :
    let a := Passage.fromRay V x γ p θ₁ j
    let b := Passage.fromRay W y d p θ₂ j
    ∀ᶠ s in late a.I,∀ᶠ t in late a.I,
      b.arg (R s) (R t)=a.arg s t+M (a.pos s,a.pos t) := by
  let I := {t|Ray.live (around V x) γ t}
  let J := {t|Ray.live (around W y) d t}
  let a := Passage.logLine (around V x) γ p θ₁ j
  let b := Passage.logLine (around W y) d p θ₂ j
  have hIc := isOpen_live_clock hE hC hG
  have hJc := isOpen_live_clock hE' hC' hG'
  have hIn : I.Nonempty := ⟨Ray.endTime (around V x) γ 0,⟨0,le_rfl⟩⟩
  have hId : ∀ t∈I,Iic t⊆I := by rintro t ⟨n,hn⟩ s hs;exact ⟨n,hs.trans hn⟩
  have hJd : ∀ t∈J,Iic t⊆J := by rintro t ⟨n,hn⟩ s hs;exact ⟨n,hs.trans hn⟩
  have ha : ContinuousOn a.pos I := (by unfold deck;fun_prop : Continuous (deck j)).comp_continuousOn
    (continuousOn_logPath_live hE hC hG hL)
  have hb : ContinuousOn b.pos J := (by unfold deck;fun_prop : Continuous (deck j)).comp_continuousOn
    (continuousOn_logPath_live hE' hC' hG' hL')
  have hai : InjOn a.pos I := fun s hs t ht he=>
    injOn_logPath_live hE hC hG hL hs ht (add_right_cancel he)
  have hbi : InjOn b.pos J := fun s hs t ht he=>
    injOn_logPath_live hE' hC' hG' hL' hs ht (add_right_cancel he)
  have ha0 : Tendsto (Complex.re∘a.pos) atBot atBot := by
    simpa [a,Passage.logLine,deck,Function.comp_def] using logPath_re_atBot hE hC hG hL
  have hb0 : Tendsto (Complex.re∘b.pos) atBot atBot := by
    simpa [b,Passage.logLine,deck,Function.comp_def] using logPath_re_atBot hE' hC' hG' hL'
  have haP (t : ℝ) (ht : t∈I) : Complex.exp (a.pos t)+x=Ray.atPoint V x γ t :=
    passage_pos_live (p:=p) (θ:=θ₁) j hG hL ht
  have hbP (t : ℝ) (ht : t∈J) : Complex.exp (b.pos t)+y=Ray.atPoint W y d t :=
    passage_pos_live (p:=p) (θ:=θ₂) j hG' hL' ht
  have hPos' (t : ℝ) (ht : t∈I) : Complex.exp (b.pos (R t))=F (Complex.exp (a.pos t)+x)-F x := by
    rw [haP t ht,hy,←hPos t ht,←hbP (R t) (hRJ ht),add_sub_cancel_right]
  have hNext : ∀ t∈I,∃ s∈I,t<s := by
    rintro t ⟨n,hn⟩
    exact ⟨Ray.endTime (around V x) γ (n+1),⟨n+1,le_rfl⟩,hn.trans_lt (exitTime_strict_next hE hC hG n)⟩
  have hExp : Tendsto (fun t=>Complex.exp (a.pos t)) (late I) (𝓝 (w-x)) := by
    apply ((landed_live_tendsto hLand).sub_const x).congr'
    apply (eventually_late_iff hIn).2
    obtain ⟨s,hs⟩ := hIn
    exact ⟨s,hs,fun t ht _=>by rw [←haP t ht,add_sub_cancel_right]⟩
  obtain ⟨v,hLimA,_⟩ := late_log_lift_limit hIn (ordConnected_live_clock _ _) hNext ha (sub_ne_zero.2 hw) hExp
  have hLimB : Tendsto (b.pos∘R) (late I) (𝓝 (b.pos T)) :=
    ((hb T hT).continuousAt (hJc.mem_nhds hT)).tendsto.comp (hRT.mono_right nhdsWithin_le_nhds)
  have hMark' : (b.pos (R u)).im-(a.pos u).im=(K (Complex.exp (a.pos u)+x)).im := by
    rw [haP u hu]
    simpa [a,b,Passage.logLine,deck,Complex.add_im,Complex.mul_im] using hMark
  obtain ⟨m,hm,hTail⟩ := late_chart_secants hIc hJc hIn hId hJd ha hb hai hbi ha0 hb0 hR hRm hRJ hR0
    hU hUC hx hF hFi (fun t ht=>by rw [haP t ht];exact hP t ht) hPos' hK hα hKe hKx hu hMark'
    hMc hM hMDiag hLimA hLimB
  apply (eventually_late_iff hIn).2
  refine ⟨m,hm,fun s hs hms=>?_⟩
  apply (eventually_late_iff hIn).2
  refine ⟨s,hs,fun t ht hst=>?_⟩
  exact hTail s ⟨hs,hms⟩ t ⟨ht,hms.trans hst⟩ hst

end IGBlueprint.Lib.N28_2
