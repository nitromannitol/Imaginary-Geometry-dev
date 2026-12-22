import IGBlueprint.Lib.N29_1OldImage
import IGBlueprint.Lib.N21_3Meas
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N24_3
open IGBlueprint IGBlueprint.Lib

/-- Taking the derivative of a real continuous argument lift
locally, by using the principal logarithm of a ratio near one. -/
theorem continuous_angle_derivative {J : Set ℝ} {t : ℝ} (ht : t∈J)
    {θ : ℝ→ℝ} (hc : ContinuousWithinAt θ J t) {a : ℂ}
    (hd : HasDerivWithinAt (fun s=>cis (θ s)) a J t) :
    HasDerivWithinAt θ (a/cis (θ t)).im J t := by
  have hn : cis (θ t)≠0 := Complex.exp_ne_zero _
  have hd' := hd.div_const (cis (θ t))
  have hslit : cis (θ t)/cis (θ t)∈Complex.slitPlane := by
    rw [div_self hn]
    exact Complex.one_mem_slitPlane
  have hlog := hd'.clog_real hslit
  rw [div_self hn,div_one] at hlog
  have him := Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt t hlog
  have hbase : HasDerivWithinAt (fun s=>θ t+(Complex.log (cis (θ s)/cis (θ t))).im)
      (a/cis (θ t)).im J t := by
    simpa only [Function.comp_def,Complex.imCLM_apply] using him.const_add (θ t)
  have hnear : ∀ᶠ s in 𝓝[J] t,θ s-θ t∈Ioo (-Real.pi) Real.pi := by
    have he : Tendsto (fun s=>θ s-θ t) (𝓝[J] t) (𝓝 0) := by
      simpa only [sub_self] using hc.tendsto.sub (tendsto_const_nhds (x:=θ t))
    exact he.eventually (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr Real.pi_pos,Real.pi_pos⟩)
  apply hbase.congr_of_eventuallyEq_of_mem _ ht
  filter_upwards [hnear] with s hs
  rw [Complex.log_im,N21_3.cis_div,N21_3.arg_cis_of_mem hs]
  ring

/-- A circle-valued boundary path inherits the radial angular ODE
when it is the limit of interior radial solutions with a bounded,
convergent vector field. The actual argument lift solves the
boundary ODE on the complete time interval. -/
theorem old_circle_ode_of_interior_limits {W : Angle} {T : ℝ≥0}
    {θ : ℝ→ℝ} (hθ : ContinuousOn θ (Icc 0 (T:ℝ)))
    (hsin : ∀ t∈Icc 0 (T:ℝ),Real.sin ((θ t-W t.toNNReal)/2)≠0)
    {z : ℕ→ℂ} {y : ℕ→ℝ→ℂ}
    (hsol : ∀ n,DiskSol W T (z n) (y n))
    (hW : ContinuousOn (fun t : ℝ=>W t.toNNReal) (Icc 0 (T:ℝ)))
    (hlim : ∀ t∈Icc 0 (T:ℝ),Tendsto (fun n=>y n t) atTop (𝓝 (cis (θ t))))
    (hbound : ∃ M : ℝ,∀ n t,t∈Icc 0 (T:ℝ)→‖radField W t (y n t)‖≤M) :
    ∀ t∈Icc 0 (T:ℝ),HasDerivWithinAt θ
      (-Real.cot ((W t.toNNReal-θ t)/2)) (Icc 0 (T:ℝ)) t := by
  let b := fun t=>cis (θ t)
  let F := fun t=>radField W t (b t)
  let Fn := fun n t=>radField W t (y n t)
  have hWneg : ContinuousOn (fun t : ℝ=>cis (-W t.toNNReal)) (Icc 0 (T:ℝ)) :=
    N21_3.continuous_cis.comp_continuousOn hW.neg
  have hbc : ContinuousOn b (Icc 0 (T:ℝ)) := N21_3.continuous_cis.comp_continuousOn hθ
  have hbne (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) :
      1-b t*cis (-W t.toNNReal)≠0 := by
    dsimp [b]
    rw [cis_mul_cis,←sub_eq_add_neg]
    exact one_sub_cis_ne (hsin t ht)
  have hFc : ContinuousOn F (Icc 0 (T:ℝ)) := by
    unfold F radField radQ
    exact hbc.mul ((continuousOn_const.add (hbc.mul hWneg)).div
      (continuousOn_const.sub (hbc.mul hWneg)) hbne)
  have hFnc (n : ℕ) : ContinuousOn (Fn n) (Icc 0 (T:ℝ)) := by
    have hyc := diskSol_continuousOn (hsol n)
    have hyne (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : 1-y n t*cis (-W t.toNNReal)≠0 := by
      intro h
      have he := congrArg norm (sub_eq_zero.mp h)
      rw [norm_one,norm_mul,norm_cis,mul_one] at he
      have ht' := mem_ball_zero_iff.1 ((hsol n).2.1 ht)
      linarith
    unfold Fn radField radQ
    exact hyc.mul ((continuousOn_const.add (hyc.mul hWneg)).div
      (continuousOn_const.sub (hyc.mul hWneg)) hyne)
  have hFnlim (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) :
      Tendsto (fun n=>Fn n t) atTop (𝓝 (F t)) := by
    have h := hlim t ht
    change Tendsto (fun n=>y n t) atTop (𝓝 (b t)) at h
    have hm := h.mul (tendsto_const_nhds (x:=cis (-W t.toNNReal)))
    exact h.mul ((tendsto_const_nhds.add hm).div (tendsto_const_nhds.sub hm) (hbne t ht))
  obtain ⟨M,hM⟩ := hbound
  have he (t : ℝ) (ht : t∈Icc 0 (T:ℝ)) : b t=b 0+∫ u in (0:ℝ)..t,F u := by
    have hI := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (μ:=volume) (a:=0) (b:=t) (f:=F) (F:=Fn) (fun _=>M)
      (Eventually.of_forall fun n=>((hFnc n).mono
        (uIoc_subset_uIcc.trans (by rw [uIcc_of_le ht.1];exact Icc_subset_Icc_right ht.2))).aestronglyMeasurable
          measurableSet_uIoc)
      (Eventually.of_forall fun n=>ae_of_all _ fun u hu=>hM n u
        (Icc_subset_Icc_right ht.2 (by
          have hu' := uIoc_subset_uIcc hu
          rwa [uIcc_of_le ht.1] at hu')))
      intervalIntegrable_const
      (ae_of_all _ fun u hu=>hFnlim u (Icc_subset_Icc_right ht.2 (by
        have hu' := uIoc_subset_uIcc hu
        rwa [uIcc_of_le ht.1] at hu')))
    have hEq (n : ℕ) : y n t=y n 0+∫ u in (0:ℝ)..t,Fn n u := by
      have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
        ((diskSol_continuousOn (hsol n)).mono (Icc_subset_Icc_right ht.2))
        (fun u hu=>(((hsol n).2.2 u ⟨hu.1.le,hu.2.le.trans ht.2⟩).hasDerivAt
          (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2))).hasDerivWithinAt)
        (((hFnc n).mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ:=volume) ht.1)
      change y n t=y n 0+∫ u in (0:ℝ)..t,radField W u (y n u)
      have h' : (∫ u in (0:ℝ)..t,radField W u (y n u))=y n t-y n 0 := h
      rw [h']
      abel
    exact tendsto_nhds_unique (hlim t ht) (((hlim 0 (left_mem_Icc.2 T.coe_nonneg)).add hI).congr'
      (Eventually.of_forall fun n=>(hEq n).symm))
  intro t ht
  have hi := (hFc.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc (μ:=volume) ht.1
  letI : Fact (t∈Icc 0 (T:ℝ)) := ⟨ht⟩
  have hder := intervalIntegral.integral_hasDerivWithinAt_right
    (s:=Icc 0 (T:ℝ)) (t:=Icc 0 (T:ℝ)) hi
    (hFc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hFc t ht)
  have hbder : HasDerivWithinAt b (F t) (Icc 0 (T:ℝ)) t :=
    (hder.const_add (b 0)).congr (fun u hu=>he u hu) (he t ht)
  have h := continuous_angle_derivative ht (hθ t ht) hbder
  apply h.congr_deriv
  unfold F b radField
  rw [radQ_flow (hsin t ht)]
  have hn : cis (θ t)≠0 := Complex.exp_ne_zero _
  rw [mul_comm (cis (θ t)),mul_div_cancel_right₀ _ hn]
  simp [Complex.mul_im]
  rw [show (((W t.toNNReal:ℂ)-(θ t:ℂ))/2)=(((W t.toNNReal-θ t)/2 : ℝ):ℂ) by push_cast;ring,
    ←Complex.ofReal_cot,Complex.ofReal_re]

end IGBlueprint.Lib.N24_3
