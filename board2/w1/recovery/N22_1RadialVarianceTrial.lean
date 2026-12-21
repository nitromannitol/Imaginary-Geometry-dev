import SupercriticalConformalCovariance.GM24.Bridge
import IGBlueprint.Lib.N21_3VarFix
import IGBlueprint.Lib.N21_3Coef
import IGBlueprint.Lib.N22_1CapacityUpper
import IGBlueprint.Lib.N21_3Mart

noncomputable section
section

set_option autoImplicit false
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace Function
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.GM24 (isConformalBijection_invFunOn)
open QuantumZipper (H zeroGFFTestCov)
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3 InteractingSLE

/-- In reciprocal physical coordinates, variance differences of a
fixed radial test depend only on the two normalized conformal radii.
The comparison permits arbitrary open conformal domains. -/
theorem radial_covariance_offset {U V : Opens ℂ} (hVU : V≤U)
    {F G : ℂ→ℂ} (hF : IsConformalBijection F U (ball 0 1))
    (hG : IsConformalBijection G V (ball 0 1)) (hF0 : F 0=0)
    (hG0 : G 0=0) (hFd : deriv F 0≠0) (hGd : deriv G 0≠0)
    (ψ : Test V) (hψ0 : ∀ z,0≤ψ z) {δ : ℝ} (hδ : 0<δ)
    (hB : closedBall (0:ℂ) δ⊆points V) (hsupp : ∀ z,δ<‖z‖→ψ z=0)
    (hrad : ∀ (c : Circle) (z : ℂ),ψ (c*z)=ψ z) :
    greenCov (points U) ψ ψ-greenCov (points V) ψ ψ=
      (∫ z,ψ z)^2*(Real.log ‖deriv G 0‖-Real.log ‖deriv F 0‖) := by
  let A : Opens ℂ := ⟨F '' points V,QuantumZipper.CA.isOpen_image_of_injOn' V.isOpen
    (hF.1.mono hVU) (hF.2.injOn.mono hVU)⟩
  have hAD : points A⊆ball 0 1 := by
    rintro _ ⟨z,hz,rfl⟩
    exact hF.2.mapsTo (hVU hz)
  have hFV : IsConformalBijection F V A := confBij_restrict hF hVU rfl
  let D : Opens ℂ := ⟨ball 0 1,isOpen_ball⟩
  have hFD : IsConformalBijection F U D := hF
  let ψU : Test U := ⟨ψ,ψ.contDiff,ψ.hasCompactSupport,ψ.tsupport_subset.trans hVU⟩
  let a := confPushTest hFV ψ
  have hae : ⇑(confPushTest hFD ψU)=⇑a := (coe_confPushTest_restrict hFD hFV hVU ψU ψ rfl).symm
  have hU : greenCov (points U) ψ ψ=greenCov (ball 0 1) a a := by
    change zeroGFFTestCov (points U) ψU ψU=_
    rw [←hae]
    exact (SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal hFD ψU ψU).symm
  have hV : greenCov (points V) ψ ψ=greenCov (points A) a a :=
    (SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal hFV ψ ψ).symm
  let inv := invFunOn F (points V)
  have hi := isConformalBijection_invFunOn hFV
  let L := G∘inv
  have hL : IsConformalBijection L A (ball 0 1) := isConformalBijection_comp hG hi
  have h0V : (0:ℂ)∈points V := hB (mem_closedBall_self hδ.le)
  have h0A : (0:ℂ)∈points A := hF0 ▸ mem_image_of_mem F h0V
  have hLF (z : ℂ) (hz : z∈points V) : L (F z)=G z := by
    change G (invFunOn F (V:Set ℂ) (F z))=G z
    rw [hFV.2.injOn.leftInvOn_invFunOn hz]
  have hL0 : L 0=0 := by calc
    L 0=L (F 0) := congrArg L hF0.symm
    _=G 0 := hLF 0 h0V
    _=0 := hG0
  have hdL : DifferentiableAt ℂ L 0 := hL.1.differentiableAt (A.isOpen.mem_nhds h0A)
  have hdF : DifferentiableAt ℂ F 0 := hF.1.differentiableAt (U.isOpen.mem_nhds (hVU h0V))
  have hcomp : (L∘F)=ᶠ[𝓝 0] G := by
    filter_upwards [V.isOpen.mem_nhds h0V] with z hz
    exact hLF z hz
  have hdcomp : deriv G 0=deriv L 0*deriv F 0 := by
    rw [←hcomp.deriv_eq,deriv_comp 0 (by rw [hF0];exact hdL) hdF,hF0]
  have hLd : deriv L 0≠0 := fun h=>hGd (by rw [hdcomp,h,zero_mul])
  have hlog : Real.log ‖deriv L 0‖=Real.log ‖deriv G 0‖-Real.log ‖deriv F 0‖ := by
    rw [hdcomp,norm_mul,Real.log_mul (norm_ne_zero_iff.2 hLd) (norm_ne_zero_iff.2 hFd)]
    ring
  let c : ℂ := shiftH
  let U₁ : Opens ℂ := ⟨(fun z=>z-c)⁻¹' ball 0 1,isOpen_ball.preimage (continuous_sub_right c)⟩
  let U₂ : Opens ℂ := ⟨(fun z=>z-c)⁻¹' points A,A.isOpen.preimage (continuous_sub_right c)⟩
  let q : Test U₂ := ⟨fun z=>a (z-c),a.contDiff.comp (contDiff_id.sub contDiff_const),
    a.hasCompactSupport.comp_homeomorph (Homeomorph.subRight c),
    (tsupport_comp_subset_preimage a (continuous_sub_right c)).trans (preimage_mono a.tsupport_subset)⟩
  have hψ₁ : IsConformalBijection (fun z=>z-c) U₁ (ball 0 1) :=
    ⟨fun _ _=>(differentiableAt_id.sub_const c).differentiableWithinAt,bijOn_sub_preimage (ball 0 1) c⟩
  have hψ₂ : IsConformalBijection (L∘fun z=>z-c) U₂ (ball 0 1) :=
    isConformalBijection_comp hL
      ⟨fun _ _=>(differentiableAt_id.sub_const c).differentiableWithinAt,bijOn_sub_preimage (points A) c⟩
  have hΛa : ∀ z∈points V,AnalyticAt ℂ (fun z=>F z+c) z :=
    fun z hz=>((hF.1.analyticOnNhd U.isOpen) z (hVU hz)).add analyticAt_const
  have hΛm : MapsTo (fun z=>F z+c) (points V) U₂ := by
    intro z hz
    change F z+c-c∈points A
    rw [add_sub_cancel_right];exact mem_image_of_mem F hz
  have h1 : (fun z=>z-c) (F 0+c)=0 := by simp [hF0]
  have h2 : (L∘fun z=>z-c) (F 0+c)=0 := by simp [hF0,hL0]
  have hq : ∀ u : ℂ→ℝ,∫ y,u y*q y=∫ x,u (F x+c)*ψ x := by
    intro u
    have h := integral_add_right_eq_self (μ:=(volume:Measure ℂ)) (fun y=>u y*a (y-c)) c
    change ∫ y,u y*a (y-c)=_
    rw [←h]
    simp only [add_sub_cancel_right]
    exact SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest hFV ψ (fun x=>u (x+c))
  have key := zeroGFFTestCov_sub_radial (U₁:=U₁) (U₂:=U₂)
    (preimage_sub_shiftH_subset_H subset_rfl) (fun z hz=>hAD hz) hψ₁ hψ₂
    V.isOpen hΛa hΛm h1 h2 q
    (fun x=>confPushTest_nonneg hFV hψ0 (x-c)) hq ψ.continuous hδ.le hB hsupp hrad
  have hd1 : deriv (L∘fun z=>z-c) (F 0+c)=deriv L 0 := by
    rw [hF0,zero_add]
    change deriv (fun z=>L (z-c)) c=_
    rw [deriv_comp_sub_const,sub_self]
  have hd2 : deriv (fun z=>z-c) (F 0+c)=1 := by rw [deriv_sub_const,deriv_id'']
  rw [hd1,hd2,norm_one,Real.log_one,sub_zero,hlog] at key
  rw [hU,hV]
  change zeroGFFTestCov (ball 0 1) a a-zeroGFFTestCov (points A) a a=_
  rw [←zeroGFFTestCov_translate (ball 0 1) c a.continuous,
    ←zeroGFFTestCov_translate (points A) c a.continuous]
  exact key

end IGBlueprint.Lib.N22_1
end
section

set_option autoImplicit false
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace Function
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open QuantumZipper (H zeroGFFTestCov)
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3 InteractingSLE

/-- The ambient plane test is the reciprocal test on the full
reciprocal domain. The omitted reciprocal origin has zero capacity. -/
theorem plane_cov_eq_recip {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) (hK : IsClosed (e.trace s))
    (ψ : LQGMetric.TestOn puncPlane)
    (hψ : tsupport ψ⊆recipChart (e.inv s) '' ball 0 1) :
    greenCov (e.outside s) (planeTest ψ) (planeTest ψ)=
      greenCov (recipChart (e.inv s) '' ball 0 1) ψ ψ := by
  let P : Opens ℂ := ⟨recipChart (e.inv s) '' ball 0 1,isOpen_recipImage hf⟩
  let P' : Opens ℂ := ⟨points P\{0},P.isOpen.sdiff isClosed_singleton⟩
  let D : Opens ℂ := ⟨ball 0 1,isOpen_ball⟩
  let D' : Opens ℂ := ⟨ball 0 1\{0},isOpen_ball.sdiff isClosed_singleton⟩
  let ψ' : Test P' := ⟨ψ,ψ.contDiff,ψ.hasCompactSupport,fun z hz=>⟨hψ hz,ψ.tsupport_subset hz⟩⟩
  let ψP : Test P := ⟨ψ,ψ.contDiff,ψ.hasCompactSupport,hψ⟩
  have hPP : (P':Set ℂ)⊆puncPlane := fun z hz=>hz.2
  have hi : IsConformalBijection (fun z : ℂ=>z⁻¹) P'
      (planePart (unboundedComp (e.trace s)) hf.1.1.2.1.1) :=
    confBij_restrict invPlane hPP (image_inv_recip hf)
  have hc : IsConformalBijection (cInv e s) P D := isConformalBijection_cInv hf
  have hc' : IsConformalBijection (cInv e s) P' D' :=
    confBij_restrict hc diff_subset (image_cInv_diff hf subset_rfl)
  have hcoe : ⇑(planeTest ψ)=⇑(confPushTest hi ψ') :=
    (coe_confPushTest_restrict invPlane hi hPP ψ ψ' rfl).symm
  have hpush : ⇑(confPushTest hc' ψ')=⇑(confPushTest hc ψP) :=
    coe_confPushTest_restrict hc hc' diff_subset ψP ψ' rfl
  calc greenCov (e.outside s) (planeTest ψ) (planeTest ψ)
      = greenCov (e.outside s) (confPushTest hi ψ') (confPushTest hi ψ') := by rw [hcoe]
    _ = zeroGFFTestCov (planePart (unboundedComp (e.trace s)) hf.1.1.2.1.1)
          (confPushTest hi ψ') (confPushTest hi ψ') :=
        greenCov_outside_eq e s hK hf.1.1.2.1.1 (fun z hz=>(confPushTest hi ψ').zero_on_compl hz)
    _ = zeroGFFTestCov P' ψ' ψ' :=
        SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal hi ψ' ψ'
    _ = zeroGFFTestCov D' (confPushTest hc' ψ') (confPushTest hc' ψ') :=
        (SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal hc' ψ' ψ').symm
    _ = zeroGFFTestCov (ball 0 1) (confPushTest hc' ψ') (confPushTest hc' ψ') :=
        zeroGFFTestCov_disc_diff_zero isOpen_ball subset_rfl (confPushTest hc' ψ').contDiff
          (confPushTest hc' ψ').hasCompactSupport (confPushTest hc' ψ').tsupport_subset
    _ = zeroGFFTestCov (ball 0 1) (confPushTest hc ψP) (confPushTest hc ψP) := by rw [hpush]
    _ = zeroGFFTestCov P ψP ψP :=
        SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal hc ψP ψP
    _ = _ := rfl

/-- A fixed radial unit-mass test outside all possible compact exit
traces has exactly a deterministic variance minus capacity. The
deterministic constant can be computed in any sufficiently small
reference reciprocal disk. -/
theorem center_variance {e : PlaneRay} {s R r δ : ℝ}
    (hR : 0<R) (hr : 0<r) (hrR : r≤R⁻¹) (hδ : 0<δ) (hδr : δ<r)
    (hK : e.trace s⊆closedBall (0:ℂ) R) (hKc : IsClosed (e.trace s))
    (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (ψ : LQGMetric.TestOn puncPlane) (hψ0 : ∀ z,0≤ψ z)
    (hψ1 : ∫ z,ψ z=1) (hsupp : ∀ z,δ<‖z‖→ψ z=0)
    (hrad : ∀ (c : Circle) (z : ℂ),ψ (c*z)=ψ z) :
    greenCov (e.outside s) (planeTest ψ) (planeTest ψ)=
      greenCov (ball (0:ℂ) r) ψ ψ-Real.log r-s := by
  let U : Opens ℂ := ⟨recipChart (e.inv s) '' ball 0 1,isOpen_recipImage hf⟩
  let V : Opens ℂ := ⟨ball 0 r,isOpen_ball⟩
  have hVU : V≤U := (ball_subset_ball hrR).trans (recipBall_of_trace_subset hR hK hf)
  have hψB : tsupport ψ⊆closedBall (0:ℂ) δ :=
    tsupport_subset_closedBall (z:=0) (fun x hx=>hsupp x (by rwa [sub_zero] at hx))
  have hψV : tsupport ψ⊆points V := hψB.trans (closedBall_subset_ball hδr)
  let φ : Test V := ⟨ψ,ψ.contDiff,ψ.hasCompactSupport,hψV⟩
  let G (z : ℂ) := z/(r:ℂ)
  have hG : IsConformalBijection G V (ball 0 1) := by
    refine ⟨(differentiable_id.div_const _).differentiableOn,?_,?_,?_⟩
    · intro z hz
      change G z∈ball (0:ℂ) 1
      rw [mem_ball,dist_zero_right]
      change ‖z/(r:ℂ)‖<1
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hr.le,div_lt_iff₀ hr,one_mul]
      simpa [V,mem_ball,dist_zero_right] using hz
    · intro x hx y hy he
      exact (div_left_inj' (Complex.ofReal_ne_zero.2 hr.ne')).1 he
    · intro y hy
      refine ⟨y*(r:ℂ),?_,?_⟩
      · change y*(r:ℂ)∈ball (0:ℂ) r
        rw [mem_ball,dist_zero_right,norm_mul,Complex.norm_real,Real.norm_of_nonneg hr.le]
        exact (mul_lt_iff_lt_one_left hr).2 (by simpa [mem_ball,dist_zero_right] using hy)
      · exact mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.2 hr.ne')
  have hGd : deriv G 0=(r:ℂ)⁻¹ := by
    unfold G
    rw [deriv_div_const,deriv_id'',one_div]
  have h := radial_covariance_offset hVU (isConformalBijection_cInv hf) hG (cInv_zero hf)
    (zero_div _) (by rw [deriv_cInv_zero hf];exact Complex.ofReal_ne_zero.2 (Real.exp_ne_zero s))
    (by rw [hGd];exact inv_ne_zero (Complex.ofReal_ne_zero.2 hr.ne')) φ hψ0 hδ
    (closedBall_subset_ball hδr) hsupp hrad
  change greenCov (points U) ψ ψ-greenCov (points V) ψ ψ=
    (∫ z,ψ z)^2*(Real.log ‖deriv G 0‖-Real.log ‖deriv (cInv e s) 0‖) at h
  rw [hψ1,one_pow,one_mul,deriv_cInv_zero hf,hGd,norm_inv,Complex.norm_real,
    Real.norm_of_nonneg hr.le,Real.log_inv,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos s).le,
    Real.log_exp] at h
  rw [plane_cov_eq_recip hf hKc ψ (hψV.trans hVU)]
  change greenCov (recipChart (e.inv s) '' ball 0 1) ψ ψ-greenCov (ball (0:ℂ) r) ψ ψ=-Real.log r-s at h
  linarith

end IGBlueprint.Lib.N22_1
end
