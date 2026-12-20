import IGBlueprint.Lib.N22_1RadialCovOffset
import IGBlueprint.Lib.N22_1CapacityUpper
import IGBlueprint.Lib.N21_3Mart

set_option autoImplicit false
noncomputable section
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
