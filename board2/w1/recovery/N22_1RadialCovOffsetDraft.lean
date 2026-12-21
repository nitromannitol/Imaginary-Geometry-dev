import SupercriticalConformalCovariance.GM24.Bridge
import IGBlueprint.Lib.N21_3VarFix
import IGBlueprint.Lib.N21_3Coef

set_option autoImplicit false
noncomputable section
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
