import IGBlueprint.Lib.N21_3VarFix
import IGBlueprint.Lib.N21_3Mart

/-!
# Node 22.1, uniqueness: the variance of the centre test does not depend on the ray

For a radial test `ψ ≥ 0` in the reciprocal coordinate, supported in a disk of radius `ρ` inside the
reciprocal image at the time `s`, the variance of its plane push off the trace at the time `s` is
`G_ρ(ψ, ψ) - (s + log ρ) (∫ ψ)²`, where `G_ρ` is the variance in the punctured disk of radius `ρ`
(`green_fixed`). The proof compares the reciprocal image with the disk, as `greenCov_fixed_sub`
compares two reciprocal images.
-/

set_option autoImplicit false
noncomputable section

open Complex Set Metric MeasureTheory TopologicalSpace Function
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open QuantumZipper (H zeroGFFTestCov)

namespace IGBlueprint.Lib.N22_1Lev

open IGBlueprint IGBlueprint.Lib.N21_3 InteractingSLE

variable {e : PlaneRay} {s ρ : ℝ} (hs : reciprocalDisk (e.trace s) s (e.inv s)) (hρ : 0 < ρ)
  (hBρ : ball (0 : ℂ) ρ ⊆ recipChart (e.inv s) '' ball 0 1)
include hs hBρ

/-- the disk of radius `ρ` read in the chart of the time `s` -/
theorem image_ball_sub : cInv e s '' ball 0 ρ ⊆ ball 0 1 := by
  rintro _ ⟨z, hz, rfl⟩
  exact (isConformalBijection_cInv hs).2.mapsTo (hBρ hz)

theorem recip_cInv {z : ℂ} (hz : z ∈ ball (0 : ℂ) ρ) : recipChart (e.inv s) (cInv e s z) = z :=
  SmallGammaGeodesics.CC.apply_leftInv (cInv_spec hs) (hBρ hz)

theorem recip_image_ball : recipChart (e.inv s) '' (cInv e s '' ball 0 ρ) = ball 0 ρ := by
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    rwa [recip_cInv hs hBρ hw]
  · intro hz
    exact ⟨_, mem_image_of_mem _ hz, recip_cInv hs hBρ hz⟩

theorem isOpen_image_ball : IsOpen (cInv e s '' ball 0 ρ) := by
  have h := isConformalBijection_cInv hs
  exact SmallGammaGeodesics.CC.isOpen_image_conf isOpen_ball (h.1.mono hBρ) (h.2.injOn.mono hBρ)

include hρ

/-- The scaled reciprocal chart maps the disk of radius `ρ`, read in the chart, to the unit disk. -/
theorem conf_scaled : IsConformalBijection (fun w => recipChart (e.inv s) w / ρ)
    (cInv e s '' ball 0 ρ) (ball 0 1) := by
  have h0 := zero_mem_trace e s
  have hsub := image_ball_sub hs hBρ
  have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hn : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ.le]
  refine ⟨((differentiableOn_recipChart hs h0).mono hsub).div_const _, ?_, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    show recipChart (e.inv s) (cInv e s z) / ρ ∈ ball (0 : ℂ) 1
    rw [recip_cInv hs hBρ hz, mem_ball_zero_iff, norm_div, hn, div_lt_one hρ]
    exact mem_ball_zero_iff.1 hz
  · intro z hz w hw h
    exact injOn_recipChart hs h0 (hsub hz) (hsub hw) ((div_left_inj' hρc).1 h)
  · intro y hy
    have hy' : (ρ : ℂ) * y ∈ ball (0 : ℂ) ρ := by
      rw [mem_ball_zero_iff, norm_mul, hn]
      have := mem_ball_zero_iff.1 hy
      nlinarith
    refine ⟨_, mem_image_of_mem _ hy', ?_⟩
    show recipChart (e.inv s) (cInv e s (ρ * y)) / ρ = y
    rw [recip_cInv hs hBρ hy', mul_div_cancel_left₀ _ hρc]

/-- **The variance of the centre test off the trace.** -/
theorem green_fixed (hKs : IsClosed (e.trace s)) (ψ : LQGMetric.TestOn puncPlane)
    (hψ0 : ∀ x, 0 ≤ ψ x) {δ : ℝ} (hδ : 0 ≤ δ) (hδρ : δ < ρ) (hsupp : ∀ x, δ < ‖x‖ → ψ x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), ψ (c * y) = ψ y) :
    greenCov (e.outside s) (planeTest ψ) (planeTest ψ) =
      zeroGFFTestCov (ball (0 : ℂ) ρ \ {0}) ψ ψ - (s + Real.log ρ) * (∫ z, ψ z) ^ 2 := by
  have h0s := zero_mem_trace e s
  have hRo_s : IsOpen (recipChart (e.inv s) '' ball 0 1) := isOpen_recipImage hs
  have hB : closedBall (0 : ℂ) δ ⊆ ball 0 ρ := closedBall_subset_ball hδρ
  let Ps : Opens ℂ := ⟨recipChart (e.inv s) '' ball 0 1 \ {0}, hRo_s.sdiff isClosed_singleton⟩
  let Pt : Opens ℂ := ⟨ball 0 ρ \ {0}, isOpen_ball.sdiff isClosed_singleton⟩
  have hPts : (Pt : Set ℂ) ⊆ Ps := sdiff_subset_sdiff_left hBρ
  have hPsP : (Ps : Set ℂ) ⊆ puncPlane := fun z hz => hz.2
  set C : Set ℂ := cInv e s '' ball 0 ρ with hCdef
  have hCo : IsOpen C := isOpen_image_ball hs hBρ
  have hCD : C ⊆ ball 0 1 := image_ball_sub hs hBρ
  let Ds : Opens ℂ := ⟨ball 0 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩
  let Dt : Opens ℂ := ⟨C \ {0}, hCo.sdiff isClosed_singleton⟩
  have hcI := isConformalBijection_cInv hs
  have cIs : IsConformalBijection (cInv e s) Ps Ds :=
    confBij_restrict hcI sdiff_subset (image_cInv_diff hs subset_rfl)
  have cIt : IsConformalBijection (cInv e s) Pt Dt := by
    refine confBij_restrict hcI (sdiff_subset.trans hBρ) ?_
    show cInv e s '' (ball 0 ρ \ {0}) = C \ {0}
    have h := image_cInv_diff hs hCD
    rwa [hCdef, recip_image_ball hs hBρ] at h
  have iVs : IsConformalBijection (fun z : ℂ => z⁻¹) Ps
      (planePart (unboundedComp (e.trace s)) hs.1.1.2.1.1) :=
    confBij_restrict invPlane hPsP (image_inv_recip hs)
  have hψB : tsupport ψ ⊆ closedBall 0 δ :=
    tsupport_subset_closedBall (z := 0) (fun x hx => hsupp x (by rwa [sub_zero] at hx))
  have hψt : tsupport ψ ⊆ (Pt : Set ℂ) := fun x hx => ⟨hB (hψB hx), ψ.tsupport_subset hx⟩
  let ψt : LQGMetric.TestOn Pt := ⟨⇑ψ, ψ.contDiff, ψ.hasCompactSupport, hψt⟩
  let ψs : LQGMetric.TestOn Ps := ⟨⇑ψ, ψ.contDiff, ψ.hasCompactSupport, hψt.trans hPts⟩
  have pS : ⇑(planeTest ψ) = ⇑(confPushTest iVs ψs) :=
    (coe_confPushTest_restrict invPlane iVs hPsP ψ ψs rfl).symm
  set a : ℂ → ℝ := ⇑(confPushTest cIs ψs) with ha
  have hcoe : ⇑(confPushTest cIt ψt) = a :=
    coe_confPushTest_restrict cIs cIt hPts ψs ψt rfl
  have gS : greenCov (e.outside s) (planeTest ψ) (planeTest ψ) = zeroGFFTestCov (ball 0 1) a a :=
    calc greenCov (e.outside s) (planeTest ψ) (planeTest ψ)
        = greenCov (e.outside s) (confPushTest iVs ψs) (confPushTest iVs ψs) := by rw [pS]
      _ = zeroGFFTestCov (planePart (unboundedComp (e.trace s)) hs.1.1.2.1.1)
            (confPushTest iVs ψs) (confPushTest iVs ψs) :=
          greenCov_outside_eq e s hKs hs.1.1.2.1.1
            (fun z hz => (confPushTest iVs ψs).zero_on_compl hz)
      _ = zeroGFFTestCov Ps ψs ψs :=
          SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal iVs ψs ψs
      _ = zeroGFFTestCov Ds (confPushTest cIs ψs) (confPushTest cIs ψs) :=
          (SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal cIs ψs ψs).symm
      _ = zeroGFFTestCov (ball 0 1) a a :=
          zeroGFFTestCov_disc_diff_zero isOpen_ball subset_rfl (confPushTest cIs ψs).contDiff
            (confPushTest cIs ψs).hasCompactSupport (confPushTest cIs ψs).tsupport_subset
  have gT : zeroGFFTestCov (ball (0 : ℂ) ρ \ {0}) ψ ψ = zeroGFFTestCov C a a := by
    rw [← hcoe]
    calc zeroGFFTestCov (ball (0 : ℂ) ρ \ {0}) ψ ψ = zeroGFFTestCov Pt ψt ψt := rfl
      _ = zeroGFFTestCov Dt (confPushTest cIt ψt) (confPushTest cIt ψt) :=
          (SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal cIt ψt ψt).symm
      _ = zeroGFFTestCov C (confPushTest cIt ψt) (confPushTest cIt ψt) :=
          zeroGFFTestCov_disc_diff_zero hCo hCD (confPushTest cIt ψt).contDiff
            (confPushTest cIt ψt).hasCompactSupport (confPushTest cIt ψt).tsupport_subset
  -- translation into the upper half-plane
  set c : ℂ := shiftH with hc
  have hac : Continuous a := (confPushTest cIs ψs).continuous
  have tr1 := zeroGFFTestCov_translate (ball 0 1) c hac
  have tr2 := zeroGFFTestCov_translate C c hac
  let U₁ : Opens ℂ := ⟨(fun z => z - c) ⁻¹' ball 0 1, isOpen_ball.preimage (continuous_sub_right c)⟩
  let U₂ : Opens ℂ := ⟨(fun z => z - c) ⁻¹' C, hCo.preimage (continuous_sub_right c)⟩
  have haC : tsupport a ⊆ C := by
    rw [← hcoe]
    exact (confPushTest cIt ψt).tsupport_subset.trans sdiff_subset
  let q : LQGMetric.TestOn U₂ :=
    ⟨fun z => a (z - c), (confPushTest cIs ψs).contDiff.comp (contDiff_id.sub contDiff_const),
      (confPushTest cIs ψs).hasCompactSupport.comp_homeomorph (Homeomorph.subRight c),
      (tsupport_comp_subset_preimage a (continuous_sub_right c)).trans (preimage_mono haC)⟩
  have hψ₁ : IsConformalBijection (fun z => z - c) U₁ (ball 0 1) :=
    ⟨fun z _ => (differentiableAt_id.sub_const c).differentiableWithinAt,
      bijOn_sub_preimage (ball 0 1) c⟩
  have hψ₂ : IsConformalBijection ((fun w => recipChart (e.inv s) w / ρ) ∘ fun z => z - c) U₂
      (ball 0 1) :=
    isConformalBijection_comp (conf_scaled hs hρ hBρ)
      ⟨fun z _ => (differentiableAt_id.sub_const c).differentiableWithinAt,
        bijOn_sub_preimage C c⟩
  have hΛa : ∀ z ∈ ball (0 : ℂ) ρ, AnalyticAt ℂ (fun z => cInv e s z + c) z := fun z hz =>
    ((hcI.1.analyticOnNhd hRo_s) z (hBρ hz)).add analyticAt_const
  have hΛm : MapsTo (fun z => cInv e s z + c) (ball (0 : ℂ) ρ) U₂ := by
    intro z hz
    show cInv e s z + c - c ∈ C
    rw [add_sub_cancel_right]
    exact mem_image_of_mem _ hz
  have hc0 := cInv_zero hs
  have h1 : (fun z => z - c) (cInv e s 0 + c) = 0 := by simp [hc0]
  have h2 : ((fun w => recipChart (e.inv s) w / ρ) ∘ fun z => z - c) (cInv e s 0 + c) = 0 := by
    simp only [comp_apply, add_sub_cancel_right, hc0, recipChart_zero hs, zero_div]
  have hq : ∀ u : ℂ → ℝ, ∫ y, u y * q y = ∫ x, u (cInv e s x + c) * ψ x := by
    intro u
    have hh := integral_add_right_eq_self (μ := (volume : Measure ℂ)) (fun y => u y * a (y - c)) c
    show ∫ y, u y * a (y - c) = _
    rw [← hh]
    simp only [add_sub_cancel_right]
    exact SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest cIs ψs
      (fun x => u (x + c))
  have key := zeroGFFTestCov_sub_radial (U₁ := U₁) (U₂ := U₂)
    (preimage_sub_shiftH_subset_H subset_rfl) (fun z hz => hCD hz) hψ₁ hψ₂ isOpen_ball hΛa hΛm h1 h2
    q (fun x => confPushTest_nonneg cIs hψ0 (x - c)) hq ψ.continuous hδ hB hsupp hrad
  have hd1 : deriv ((fun w => recipChart (e.inv s) w / ρ) ∘ fun z => z - c) (cInv e s 0 + c) =
      (Real.exp (-s) : ℂ) / ρ := by
    rw [hc0, zero_add]
    have hh : deriv ((fun w => recipChart (e.inv s) w / ρ) ∘ fun z => z - c) c =
        deriv (fun w => recipChart (e.inv s) w / ρ) (c - c) :=
      deriv_comp_sub_const (f := fun w => recipChart (e.inv s) w / ρ) c c
    rw [hh, sub_self, deriv_div_const]
    have hd : deriv (recipChart (e.inv s)) 0 = (Real.exp (-s) : ℂ) := hs.2.2
    rw [hd]
  have hd2 : deriv (fun z : ℂ => z - c) (cInv e s 0 + c) = 1 := by
    rw [deriv_sub_const, deriv_id'']
  have hl : Real.log ‖(Real.exp (-s) : ℂ) / ρ‖ = -s - Real.log ρ := by
    rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Real.norm_of_nonneg hρ.le, Real.log_div (Real.exp_pos _).ne' hρ.ne', Real.log_exp]
  rw [hd1, hd2, hl, norm_one, Real.log_one, sub_zero] at key
  have key' : zeroGFFTestCov (ball (0 : ℂ) 1) a a - zeroGFFTestCov C a a =
      (∫ z, ψ z) ^ 2 * (-s - Real.log ρ) := by
    rw [← tr1, ← tr2]; exact key
  rw [gS, gT]
  linarith

end IGBlueprint.Lib.N22_1Lev
