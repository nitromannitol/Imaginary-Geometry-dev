import IGBlueprint.Lib.N28_2WeightedIntervalAnchors

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric

namespace IGBlueprint.Lib.N28_2
open IGBlueprint

/-- Actual local matched outgoing pieces at interior cuts give
arbitrarily close weighted anchors throughout a closed matched
interval, including a nonfresh endpoint. -/
theorem local_anchors_of_matched_out {a b : Passage} {k r t : ℝ} {R : ℝ→ℝ}
    (hrt : r<t) (hR : ContinuousOn R (Icc r t)) (hRm : StrictMonoOn R (Icc r t))
    (hPos : ∀ x∈Icc r t,b.pos (R x)=a.pos x)
    (hOut : ∀ x∈Ioo r t,a.matchedOut b k x (R x)) :
    ∀ x∈Icc r t,∀ δ>0,∃ z∈Icc r t,∃ w∈Icc r t,z∈ball x δ ∧ w∈ball x δ ∧ z<w ∧
      a.offset+chi k*a.arg z w=b.offset+chi k*b.arg (R z) (R w) := by
  intro x hx δ hδ
  have hxC : x∈closure (Ioo r t) := by rw [closure_Ioo hrt.ne];exact hx
  obtain ⟨y,hyBall,hy⟩ := mem_closure_iff_nhds.1 hxC (ball x δ) (ball_mem_nhds _ hδ)
  have hyI := Ioo_subset_Icc_self hy
  obtain ⟨t',ht',v',hv',hyt',hyv',hMatch⟩ := hOut y hy
  have hPosY := (hPos y hyI).symm
  have hBank := hMatch.2 y ⟨le_rfl,hyt'.le⟩ (R y) ⟨le_rfl,hyv'.le⟩ hPosY
  have hPair : Tendsto (fun z : ℝ×ℝ=>((z.1,R z.1),(z.2,R z.2)))
      (𝓝[(Icc r t)×ˢ(Icc r t)] (y,y)) (𝓝 ((y,R y),(y,R y))) := by
    have hF : ContinuousWithinAt (fun z : ℝ×ℝ=>R z.1) (Icc r t×ˢIcc r t) (y,y) :=
      (hR y hyI).comp continuous_fst.continuousWithinAt (fun _ hz=>hz.1)
    have hS : ContinuousWithinAt (fun z : ℝ×ℝ=>R z.2) (Icc r t×ˢIcc r t) (y,y) :=
      (hR y hyI).comp continuous_snd.continuousWithinAt (fun _ hz=>hz.2)
    exact ((continuous_fst.continuousWithinAt.prodMk hF).prodMk
      (continuous_snd.continuousWithinAt.prodMk hS)).tendsto
  have hN : (Icc r t)×ˢ(Icc r t)∈𝓝 (y,y) :=
    (Icc_mem_nhds hy.1 hy.2).prod (Icc_mem_nhds hy.1 hy.2)
  have hP : Tendsto (fun z : ℝ×ℝ=>((z.1,R z.1),(z.2,R z.2))) (𝓝 (y,y)) (𝓝 ((y,R y),(y,R y))) := by
    rwa [nhdsWithin_eq_nhds.2 hN] at hPair
  have hLocal := hP.eventually hBank
  have hRc := (hR y hyI).continuousAt (Icc_mem_nhds hy.1 hy.2)
  have hRbound : {z | R z<v'}∈𝓝 y := hRc.eventually (Iio_mem_nhds hyv')
  have hBase : {z : ℝ|z∈ball x δ ∧ z<t ∧ z<t' ∧ R z<v'}∈𝓝 y :=
    (isOpen_ball.mem_nhds hyBall).inter ((Iio_mem_nhds hy.2).inter ((Iio_mem_nhds hyt').inter hRbound))
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhds_iff.1 hBase
  obtain ⟨ε',hε',hεP⟩ := Metric.mem_nhds_iff.1 hLocal
  let d := min ε ε'/4
  have hd : 0<d := by dsimp [d];positivity
  let z := y+d
  let w := y+2*d
  have hzd : dist z y<ε := by rw [Real.dist_eq,show z-y=d by dsimp [z];ring,abs_of_pos hd];dsimp [d];linarith [min_le_left ε ε']
  have hwd : dist w y<ε := by rw [Real.dist_eq,show w-y=2*d by dsimp [w];ring,abs_of_pos (by positivity)];dsimp [d];linarith [min_le_left ε ε']
  have hzB := hεB hzd
  have hwB := hεB hwd
  have hzI : z∈Icc r t := ⟨by dsimp [z];linarith [hy.1],hzB.2.1.le⟩
  have hwI : w∈Icc r t := ⟨by dsimp [w];linarith [hy.1],hwB.2.1.le⟩
  have hyz : y<z := by dsimp [z];linarith
  have hyw : y<w := by dsimp [w];linarith
  have hzw : z<w := by dsimp [z,w];linarith
  have hPairBall : (z,w)∈ball (y,y) ε' := by
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    constructor
    · rw [Real.dist_eq,show z-y=d by dsimp [z];ring,abs_of_pos hd];dsimp [d];linarith [min_le_right ε ε']
    · rw [Real.dist_eq,show w-y=2*d by dsimp [w];ring,abs_of_pos (by positivity)];dsimp [d];linarith [min_le_right ε ε']
  have h := hεP hPairBall
  refine ⟨z,hzI,w,hwI,hzB.1,hwB.1,hzw,?_⟩
  exact h ⟨hyz.le,hzB.2.2.1.le⟩ ⟨(hRm hyI hzI hyz).le,hzB.2.2.2.le⟩
    ⟨hyw.le,hwB.2.2.1.le⟩ ⟨(hRm hyI hwI hyw).le,hwB.2.2.2.le⟩
    hzw (hRm hzI hwI hzw) (hPos z hzI).symm (hPos w hwI).symm

end IGBlueprint.Lib.N28_2
