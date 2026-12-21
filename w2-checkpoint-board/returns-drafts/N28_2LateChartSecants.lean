import IGBlueprint.Lib.N28_2ProjectedChartRead
import IGBlueprint.Lib.N28_2CalibratedRelativePath

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1

/-- Once the one actual marked cut is calibrated, the normalized
and physical projected secants have exactly the specified common
chart argument on an entire final live interval. -/
theorem late_chart_secants {I J : Set ℝ} {U : Set ℂ}
    (hI : IsOpen I) (hJ : IsOpen J) (hIn : I.Nonempty)
    (hId : ∀ t∈I,Iic t⊆I) (hJd : ∀ t∈J,Iic t⊆J)
    {a b : ℝ→ℂ} {R : ℝ→ℝ}
    (ha : ContinuousOn a I) (hb : ContinuousOn b J)
    (hai : InjOn a I) (hbi : InjOn b J)
    (ha0 : Tendsto (Complex.re∘a) atBot atBot) (hb0 : Tendsto (Complex.re∘b) atBot atBot)
    (hR : ContinuousOn R I) (hRm : StrictMonoOn R I) (hRJ : MapsTo R I J) (hR0 : Tendsto R atBot atBot)
    (hU : IsOpen U) (hUC : IsSimplyConnected U) {x : ℂ} (hx : x∈U)
    {F : ℂ→ℂ} (hF : DifferentiableOn ℂ F U) (hFi : InjOn F U)
    (haU : MapsTo (fun t=>Complex.exp (a t)+x) I U)
    (hPos : ∀ t∈I,Complex.exp (b (R t))=F (Complex.exp (a t)+x)-F x)
    {K : ℂ→ℂ} {α : ℂ→ℝ} (hK : ContinuousOn K U) (hα : Lift U F α)
    (hKe : ∀ z∈U,Complex.exp (K z)=N4_2.dd F z x) (hKx : (K x).im=α x)
    {u : ℝ} (hu : u∈I) (hMark : (b (R u)).im-(a u).im=(K (Complex.exp (a u)+x)).im)
    {M : ℂ×ℂ→ℝ} (hMc : ContinuousOn M (U×ˢU))
    (hM : ∀ p∈U×ˢU,ArgOf (M p) (N4_2.dd F p.1 p.2))
    (hMDiag : ∀ z∈U,M (z,z)=α z)
    {v w : ℂ} (hLimA : Tendsto a (late I) (𝓝 v))
    (hLimB : Tendsto (b∘R) (late I) (𝓝 w)) :
    ∃ m∈I,∀ s∈I∩Ioi m,∀ t∈I∩Ioi m,s<t→
      logSecants J b (R s) (R t)+expTurn (b (R s)) (b (R t))=
      logSecants I a s t+expTurn (a s) (a t)+M (Complex.exp (a s)+x,Complex.exp (a t)+x) := by
  have hIconv : Convex ℝ I := convex_iff_ordConnected.2 ⟨fun s hs t ht z hz=>hId t ht hz.2⟩
  obtain ⟨Φ,hΦ,hΦi,hΦe,hRead,L,hL,hArg,hSec,hPast⟩ :=
    chart_log_secants hI hJ hIn hId hJd ha hb hai hbi ha0 hb0 hR hRm hRJ hR0 hU hUC hx hF hFi haU hPos
  have hCal := calibrated_relative_path hIconv.isPreconnected hIn ha (hb.comp hR hRJ)
    hK haU hKe hPos hu hMark
  have hMark0 := calibrated_mark_eventually hIn hId ha0 hU hx hK hα.1 hKx hCal
  obtain ⟨s₀,hs₀⟩ := hIn
  have hΦMark : ∀ᶠ s in atBot,|(Φ (a s)).im-(a s).im-α (Complex.exp (a s)+x)|<Real.pi/2 := by
    filter_upwards [hMark0,eventually_le_atBot s₀] with s hs hs'
    rwa [←hRead s (hId s₀ hs₀ hs')] at hs
  have hDiag := chart_diagonal_bank hIconv.isPreconnected hIn hId hU hF hΦ hΦe ha haU hα
    hL (fun s hs=>by simpa [N4_2.dd] using hArg s hs s hs) (hPast.mono (fun _ h=>h.2)) hΦMark
  obtain ⟨ε,hε,hTurn,_,hTArg⟩ := expTurn_small_diagonal
  let d := min 1 (ε/3)
  have hd : 0<d := lt_min one_pos (by positivity)
  have hBallA := hLimA.eventually (Metric.ball_mem_nhds _ hd)
  have hBallB := hLimB.eventually (Metric.ball_mem_nhds _ hd)
  obtain ⟨m,hm,hMtail⟩ := (eventually_late_iff hIn).1 (hBallA.and hBallB)
  let Q := I∩Ioi m
  have hQ : Convex ℝ Q := hIconv.inter (convex_Ioi _)
  have hQn : Q.Nonempty := by
    have hmN := hI.mem_nhds hm
    obtain ⟨e,he,hb⟩ := Metric.mem_nhds_iff.1 hmN
    refine ⟨m+e/2,hb (by rw [Metric.mem_ball,Real.dist_eq];simp only [add_sub_cancel_left];rw [abs_of_pos (by positivity)];linarith),by linarith⟩
  have haQ : MapsTo a Q (Metric.ball v 1) := fun s hs=>
    (hMtail s hs.1 hs.2).1.trans_le (min_le_left _ _)
  have hExpAi : InjOn (fun s=>Complex.exp (a s)) Q := fun s hs t ht he=>
    hai hs.1 ht.1 (exp_injOn_ball _ (haQ hs) (haQ ht) he)
  have hClose (f : ℝ→ℂ) (z : ℂ) (hBall : MapsTo f Q (Metric.ball z d)) :
      ∀ s∈Q,∀ t∈Q,‖f t-f s‖<ε := by
    intro s hs t ht
    have h₁ := Metric.mem_ball.1 (hBall s hs)
    have h₂ := Metric.mem_ball.1 (hBall t ht)
    have h := dist_triangle (f t) z (f s)
    rw [dist_comm z (f s)] at h
    rw [←dist_eq_norm]
    linarith [min_le_right 1 (ε/3)]
  have hLA (s : ℝ) (hs : s∈Q) (t : ℝ) (ht : t∈Q) (hst : s≠t) :
      ArgOf (L s t) ((b (R t)-b (R s))/(a t-a s)) := by
    have h := hArg s hs.1 t ht.1
    rw [N4_2.dd,if_neg (hai.ne hs.1 ht.1 hst),←hRead s hs.1,←hRead t ht.1,
      ←neg_div_neg_eq,neg_sub,neg_sub] at h
    exact h
  have hDiag' (s : ℝ) (hs : s∈Q) : L s s+(b (R s)).im-(a s).im=
      M (Complex.exp (a s)+x,Complex.exp (a s)+x) := by
    rw [hMDiag _ (haU hs.1),hRead s hs.1]
    exact hDiag s hs.1
  have hTurnEq := projected_chart_turn hQ hQn (ha.mono inter_subset_left)
    ((hb.comp hR hRJ).mono inter_subset_left) (hai.mono inter_subset_left)
    ((hbi.comp hRm.injOn hRJ).mono inter_subset_left) hExpAi
    (fun s hs=>haU hs.1) (fun s hs=>by rw [hPos s hs.1,sub_add_cancel])
    (hL.mono (fun p hp=>⟨hp.1.1,hp.2.1⟩)) hLA hMc hM hDiag' hTurn hTArg
    (hClose a v (fun s hs=>(hMtail s hs.1 hs.2).1))
    (hClose (b∘R) w (fun s hs=>(hMtail s hs.1 hs.2).2))
  refine ⟨m,hm,fun s hs t ht hst=>?_⟩
  rw [hSec s hs.1 t ht.1 hst]
  linarith [hTurnEq s hs t ht]

end IGBlueprint.Lib.N28_2
