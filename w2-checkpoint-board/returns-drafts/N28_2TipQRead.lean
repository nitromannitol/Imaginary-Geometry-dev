import IGBlueprint.Lib.N29_1T
import IGBlueprint.Lib.N21_3Coef

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex

namespace IGBlueprint.Lib.N28_2
open IGBlueprint N29_1 N21_3

/-- The normalized logarithm used in the actual frozen tipLog is
exactly the exterior Q logarithm used by the marked chart change. -/
theorem tipQ_log_eq {e : PlaneRay} {t : ℝ}
    (he : reciprocalDisk (e.trace t) t (e.inv t)) :
    EqOn (extQ e t) (logAt D (diskB t (e.inv t)) 0 0) D := by
  obtain ⟨hL,hL0,hLe⟩ := logAt_diskB he (zero_mem_trace e t)
  have hQ := differentiableOn_extDisc he (extLog_Q_spec he).1 (extLog_Q_spec he).2.1
  have hQ0 : extQ e t 0=0 := extDisc_zero _
  have hE (z : ℂ) (hz : z∈D) : Complex.exp (extQ e t z)=Complex.exp (logAt D (diskB t (e.inv t)) 0 0 z) := by
    rw [hLe z hz]
    by_cases hz0 : z=0
    · subst z; simp [hQ0,diskB]
    · rw [extQ,extDisc_of_ne _ hz0,(extLog_Q_spec he).2.2 _ (chart_mem_exterior he ⟨hz,hz0⟩),
        jCoord_chart he ⟨hz,hz0⟩,diskB,if_neg hz0]
      change chart (e.inv t) z*z/(Real.exp t:ℂ)=(Real.exp (-t):ℂ)*z*chart (e.inv t) z
      rw [Real.exp_neg,Complex.ofReal_inv]
      ring
  letI : PreconnectedSpace D := Subtype.preconnectedSpace (convex_ball (0:ℂ) 1).isPreconnected
  have h := Complex.isCoveringMap_exp.eq_of_comp_eq
    (continuousOn_iff_continuous_restrict.1 hQ.continuousOn)
    (continuousOn_iff_continuous_restrict.1 hL.continuousOn)
    (funext fun z=>Subtype.ext (hE z z.2)) ⟨0,zero_mem_D⟩ (hQ0.trans hL0.symm)
  exact fun z hz=>congrFun h ⟨z,hz⟩

/-- The actual normalized exterior logarithm at the driver reads
exactly the imaginary tipLog less the full real driver mark. -/
theorem tipQ_argument_limit {e : PlaneRay} {t : ℝ} (he : e.atTip t) (hne : e.η t≠0) :
    Tendsto (fun z=>(extQ e t z).im) (𝓝[D] (cis (-e.U t)))
      (𝓝 ((e.tipLog t).im-e.U t)) := by
  let q := cis (-e.U t)
  have hq : q∈closure D := by
    rw [closure_ball 0 one_ne_zero]
    exact mem_closedBall_zero_iff.2 (by rw [q,norm_cis])
  have hqTip : e.inv t (pt q)=pt (e.η t) := by
    have h := he.2
    rw [cpt,PlaneRay.w,cis_neg_fracTurn] at h
    exact h
  obtain ⟨_,_,hLim⟩ := bdLog_props he.1 (zero_mem_trace e t) hq hne hqTip
  have hQ : Tendsto (extQ e t) (𝓝[D] q) (𝓝 (bdLog t (e.inv t) q)) := by
    apply hLim.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (tipQ_log_eq he.1 hz).symm
  have h := Complex.continuous_im.continuousAt.tendsto.comp hQ
  have heq : (bdLog t (e.inv t) q).im=(e.tipLog t).im-e.U t := by
    rw [tipLog_eq]
    simp [bdLog,q,Complex.add_im,Complex.mul_im]
  rwa [heq] at h

/-- Approaching the genuine reciprocal driver gives the actual
finite physical tip in the same disk filter. -/
theorem actual_tip_chart_limit {e : PlaneRay} {t : ℝ} (he : e.atTip t) :
    Tendsto (chart (e.inv t)) (𝓝[D] (cis (-e.U t))) (𝓝 (e.η t)) := by
  let q := cis (-e.U t)
  have hq : q∈closure D := by
    rw [closure_ball 0 one_ne_zero]
    exact mem_closedBall_zero_iff.2 (by rw [q,norm_cis])
  have hpt : pt q∈closure disc := image_closure_subset_closure_image OnePoint.continuous_coe ⟨q,hq,rfl⟩
  have hqTip : e.inv t (pt q)=pt (e.η t) := by
    have h := he.2
    rw [cpt,PlaneRay.w,cis_neg_fracTurn] at h
    exact h
  have hcoe : Tendsto pt (𝓝[D] q) (𝓝[closure disc] (pt q)) :=
    OnePoint.continuous_coe.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (fun z hz=>subset_closure (pt_mem_disc hz))
  have h := (he.1.1.2 _ hpt).tendsto.comp hcoe
  rw [hqTip] at h
  exact (tendsto_value_pt (e.η t)).comp h

end IGBlueprint.Lib.N28_2
