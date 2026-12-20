import IGBlueprint.Lib.N21_3Kernel2
import IGBlueprint.Lib.N21_3Var
import LQGMetric.Field.ZeroBoundaryAffine

set_option autoImplicit false
noncomputable section

open Complex Set Metric MeasureTheory TopologicalSpace Function
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open QuantumZipper (H zeroGFFTestCov)

/-! # Node 21.3: the variance along the fixed test

IG.tex 9160-9171: the field is read with one fixed radial test `p` in the reciprocal coordinate
`z = 1/ζ`, and harmonic averaging gives `G_pp = G_0(p, p) − t`. Here, for the fixed plane test
`p̃ = planeTest ψ` (the push of a radial test `ψ ≥ 0` by `z ↦ 1/z`), base time `s ≤ t` and the
ball `B̄(0, δ) ⊇ supp ψ` inside the reciprocal image at time `t`:

  `greenCov (outside s) p̃ p̃ − greenCov (outside t) p̃ p̃ = (t − s) (∫ ψ)²`
  (`greenCov_fixed_sub`).

Route: the open-and-closed reduction to the plane part, conformal invariance under the inversion
and under the inverse `cInv` of the reciprocal chart of time `s`, the removal of the centre, a
translation into `ℍ`, and the kernel computation `zeroGFFTestCov_sub_radial` of `N21_3Kernel2`
(two mean values through `cInv`), with `log|Φ'(0)| = t − s` for the comparison map. -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint InteractingSLE

theorem confPushTest_nonneg {φ : ℂ → ℂ} {U V : Opens ℂ} (hφ : IsConformalBijection φ U V)
    {b : LQGMetric.TestOn U} (hb : ∀ x, 0 ≤ b x) (y : ℂ) : 0 ≤ confPushTest hφ b y := by
  show 0 ≤ (V : Set ℂ).indicator
    (fun y => ‖deriv (invFunOn φ (U : Set ℂ)) y‖ ^ 2 * b (invFunOn φ (U : Set ℂ) y)) y
  exact indicator_nonneg (fun y _ => mul_nonneg (sq_nonneg _) (hb _)) y

/-- Restricting a conformal bijection to an open part of its source. -/
theorem confBij_restrict {F : ℂ → ℂ} {P W P' W' : Set ℂ} (hF : IsConformalBijection F P W)
    (hPP : P' ⊆ P) (hW : F '' P' = W') : IsConformalBijection F P' W' := by
  refine ⟨hF.1.mono hPP, ?_⟩
  rw [← hW]
  exact (hF.2.injOn.mono hPP).bijOn_image

section Inv

variable {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
include hf

theorem isConformalBijection_cInv :
    IsConformalBijection (cInv e s) (recipChart (e.inv s) '' ball 0 1) (ball 0 1) := by
  have h0 := zero_mem_trace e s
  have hsp := cInv_spec hf
  refine ⟨SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball
    (differentiableOn_recipChart hf h0) (injOn_recipChart hf h0) hsp,
    fun z hz => SmallGammaGeodesics.CC.leftInv_mem hsp hz, fun z hz z' hz' h => ?_,
    fun w hw => ⟨recipChart (e.inv s) w, mem_image_of_mem _ hw, hsp w hw⟩⟩
  calc z = recipChart (e.inv s) (cInv e s z) := (SmallGammaGeodesics.CC.apply_leftInv hsp hz).symm
    _ = recipChart (e.inv s) (cInv e s z') := by rw [h]
    _ = z' := SmallGammaGeodesics.CC.apply_leftInv hsp hz'

theorem image_cInv_diff {A : Set ℂ} (hA : A ⊆ ball 0 1) :
    cInv e s '' (recipChart (e.inv s) '' A \ {0}) = A \ {0} := by
  have h0 := zero_mem_trace e s
  ext w
  constructor
  · rintro ⟨z, ⟨⟨v, hv, rfl⟩, hz0⟩, rfl⟩
    rw [cInv_spec hf v (hA hv)]
    refine ⟨hv, fun h => hz0 ?_⟩
    rw [mem_singleton_iff] at h
    simp [h, recipChart_zero hf]
  · rintro ⟨hw, hw0⟩
    refine ⟨recipChart (e.inv s) w, ⟨mem_image_of_mem _ hw, fun h => hw0 ?_⟩,
      cInv_spec hf w (hA hw)⟩
    rw [mem_singleton_iff] at h ⊢
    exact injOn_recipChart hf h0 (hA hw) (mem_ball_self one_pos)
      (h.trans (recipChart_zero hf).symm)

theorem image_inv_recip :
    (fun z : ℂ => z⁻¹) '' (recipChart (e.inv s) '' ball 0 1 \ {0}) =
      (planePart (unboundedComp (e.trace s)) hf.1.1.2.1.1 : Set ℂ) := by
  have h0 := zero_mem_trace e s
  ext y
  constructor
  · rintro ⟨z, ⟨⟨w, hw, rfl⟩, hz0⟩, rfl⟩
    have hw0 : w ≠ 0 := fun h => hz0 (by simp [h, recipChart_zero hf])
    have hpw : w ∈ (puncDisc : Set ℂ) := ⟨hw, hw0⟩
    show (recipChart (e.inv s) w)⁻¹ ∈ (planePart (unboundedComp (e.trace s)) _ : Set ℂ)
    rw [recipChart_eq hf hpw, inv_inv]
    exact (isConformalBijection_chart hf).2.mapsTo hpw
  · intro hy
    obtain ⟨w, hpw, rfl⟩ := (isConformalBijection_chart hf).2.surjOn hy
    refine ⟨recipChart (e.inv s) w, ⟨mem_image_of_mem _ hpw.1, fun h => ?_⟩, ?_⟩
    · rw [mem_singleton_iff, recipChart_eq hf hpw, inv_eq_zero] at h
      exact chart_ne_zero hf h0 hpw h
    · show (recipChart (e.inv s) w)⁻¹ = chart (e.inv s) w
      rw [recipChart_eq hf hpw, inv_inv]

end Inv

section Main

variable {e : PlaneRay} {s t : ℝ} (hs : reciprocalDisk (e.trace s) s (e.inv s))
  (ht : reciprocalDisk (e.trace t) t (e.inv t)) (hst : s ≤ t)
include hs ht hst

theorem recipImage_anti :
    recipChart (e.inv t) '' ball 0 1 ⊆ recipChart (e.inv s) '' ball 0 1 := by
  rw [image_recipChart hs (zero_mem_trace e s), image_recipChart ht (zero_mem_trace e t)]
  exact fun w hw => unboundedComp_anti (trace_mono e hst) hw

theorem image_recipChart_cmpDom :
    recipChart (e.inv s) '' cmpDom (e.inv s) (e.inv t) = recipChart (e.inv t) '' ball 0 1 := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact hw.2
  · intro hz
    obtain ⟨w, hw, rfl⟩ := recipImage_anti hs ht hst hz
    exact ⟨w, ⟨hw, hz⟩, rfl⟩

/-- **The variance along the fixed test** (IG.tex 9165-9170, `G_pp = G_0(p, p) − t`). -/
theorem greenCov_fixed_sub (hKs : IsClosed (e.trace s)) (hKt : IsClosed (e.trace t))
    (ψ : LQGMetric.TestOn puncPlane) (hψ0 : ∀ x, 0 ≤ ψ x) {δ : ℝ} (hδ : 0 ≤ δ)
    (hB : closedBall (0 : ℂ) δ ⊆ recipChart (e.inv t) '' ball 0 1)
    (hsupp : ∀ x, δ < ‖x‖ → ψ x = 0) (hrad : ∀ (c : Circle) (y : ℂ), ψ (c * y) = ψ y) :
    greenCov (e.outside s) (planeTest ψ) (planeTest ψ) -
      greenCov (e.outside t) (planeTest ψ) (planeTest ψ) = (t - s) * (∫ z, ψ z) ^ 2 := by
  have h0s := zero_mem_trace e s
  have hK := trace_mono e hst
  have hRo_s : IsOpen (recipChart (e.inv s) '' ball 0 1) := isOpen_recipImage hs
  have hRo_t : IsOpen (recipChart (e.inv t) '' ball 0 1) := isOpen_recipImage ht
  have hRts := recipImage_anti hs ht hst
  let Ps : Opens ℂ := ⟨recipChart (e.inv s) '' ball 0 1 \ {0}, hRo_s.sdiff isClosed_singleton⟩
  let Pt : Opens ℂ := ⟨recipChart (e.inv t) '' ball 0 1 \ {0}, hRo_t.sdiff isClosed_singleton⟩
  have hPts : (Pt : Set ℂ) ⊆ Ps := diff_subset_diff_left hRts
  have hPsP : (Ps : Set ℂ) ⊆ puncPlane := fun z hz => hz.2
  have hPtP : (Pt : Set ℂ) ⊆ puncPlane := fun z hz => hz.2
  have hCo : IsOpen (cmpDom (e.inv s) (e.inv t)) := isOpen_cmpDom hs ht hK h0s
  have hCD : cmpDom (e.inv s) (e.inv t) ⊆ ball 0 1 := fun w hw => hw.1
  let Ds : Opens ℂ := ⟨ball 0 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩
  let Dt : Opens ℂ := ⟨cmpDom (e.inv s) (e.inv t) \ {0}, hCo.sdiff isClosed_singleton⟩
  have hcI := isConformalBijection_cInv hs
  have cIs : IsConformalBijection (cInv e s) Ps Ds :=
    confBij_restrict hcI diff_subset (image_cInv_diff hs subset_rfl)
  have cIt : IsConformalBijection (cInv e s) Pt Dt := by
    refine confBij_restrict hcI (diff_subset.trans hRts) ?_
    show cInv e s '' (recipChart (e.inv t) '' ball 0 1 \ {0}) = cmpDom (e.inv s) (e.inv t) \ {0}
    rw [← image_recipChart_cmpDom hs ht hst]
    exact image_cInv_diff hs hCD
  have iVs : IsConformalBijection (fun z : ℂ => z⁻¹) Ps
      (planePart (unboundedComp (e.trace s)) hs.1.1.2.1.1) :=
    confBij_restrict invPlane hPsP (image_inv_recip hs)
  have iVt : IsConformalBijection (fun z : ℂ => z⁻¹) Pt
      (planePart (unboundedComp (e.trace t)) ht.1.1.2.1.1) :=
    confBij_restrict invPlane hPtP (image_inv_recip ht)
  have hψB : tsupport ψ ⊆ closedBall 0 δ :=
    tsupport_subset_closedBall (z := 0) (fun x hx => hsupp x (by rwa [sub_zero] at hx))
  have hψt : tsupport ψ ⊆ (Pt : Set ℂ) := fun x hx => ⟨hB (hψB hx), ψ.tsupport_subset hx⟩
  let ψt : LQGMetric.TestOn Pt := ⟨⇑ψ, ψ.contDiff, ψ.hasCompactSupport, hψt⟩
  let ψs : LQGMetric.TestOn Ps := ⟨⇑ψ, ψ.contDiff, ψ.hasCompactSupport, hψt.trans hPts⟩
  have pS : ⇑(planeTest ψ) = ⇑(confPushTest iVs ψs) :=
    (coe_confPushTest_restrict invPlane iVs hPsP ψ ψs rfl).symm
  have pT : ⇑(planeTest ψ) = ⇑(confPushTest iVt ψt) :=
    (coe_confPushTest_restrict invPlane iVt hPtP ψ ψt rfl).symm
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
  have gT : greenCov (e.outside t) (planeTest ψ) (planeTest ψ) =
      zeroGFFTestCov (cmpDom (e.inv s) (e.inv t)) a a := by
    rw [← hcoe]
    calc greenCov (e.outside t) (planeTest ψ) (planeTest ψ)
        = greenCov (e.outside t) (confPushTest iVt ψt) (confPushTest iVt ψt) := by rw [pT]
      _ = zeroGFFTestCov (planePart (unboundedComp (e.trace t)) ht.1.1.2.1.1)
            (confPushTest iVt ψt) (confPushTest iVt ψt) :=
          greenCov_outside_eq e t hKt ht.1.1.2.1.1
            (fun z hz => (confPushTest iVt ψt).zero_on_compl hz)
      _ = zeroGFFTestCov Pt ψt ψt :=
          SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal iVt ψt ψt
      _ = zeroGFFTestCov Dt (confPushTest cIt ψt) (confPushTest cIt ψt) :=
          (SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal cIt ψt ψt).symm
      _ = zeroGFFTestCov (cmpDom (e.inv s) (e.inv t)) (confPushTest cIt ψt)
            (confPushTest cIt ψt) :=
          zeroGFFTestCov_disc_diff_zero hCo hCD (confPushTest cIt ψt).contDiff
            (confPushTest cIt ψt).hasCompactSupport (confPushTest cIt ψt).tsupport_subset
  -- translation into the upper half-plane
  set c : ℂ := shiftH with hc
  have hac : Continuous a := (confPushTest cIs ψs).continuous
  have tr1 := zeroGFFTestCov_translate (ball 0 1) c hac
  have tr2 := zeroGFFTestCov_translate (cmpDom (e.inv s) (e.inv t)) c hac
  let U₁ : Opens ℂ := ⟨(fun z => z - c) ⁻¹' ball 0 1, isOpen_ball.preimage (continuous_sub_right c)⟩
  let U₂ : Opens ℂ := ⟨(fun z => z - c) ⁻¹' cmpDom (e.inv s) (e.inv t),
    hCo.preimage (continuous_sub_right c)⟩
  have haC : tsupport a ⊆ cmpDom (e.inv s) (e.inv t) := by
    rw [← hcoe]
    exact (confPushTest cIt ψt).tsupport_subset.trans diff_subset
  let q : LQGMetric.TestOn U₂ :=
    ⟨fun z => a (z - c), (confPushTest cIs ψs).contDiff.comp (contDiff_id.sub contDiff_const),
      (confPushTest cIs ψs).hasCompactSupport.comp_homeomorph (Homeomorph.subRight c),
      (tsupport_comp_subset_preimage a (continuous_sub_right c)).trans (preimage_mono haC)⟩
  have hψ₁ : IsConformalBijection (fun z => z - c) U₁ (ball 0 1) :=
    ⟨fun z _ => (differentiableAt_id.sub_const c).differentiableWithinAt,
      bijOn_sub_preimage (ball 0 1) c⟩
  have hψ₂ : IsConformalBijection (cmpMap (e.inv s) (e.inv t) ∘ fun z => z - c) U₂ (ball 0 1) :=
    isConformalBijection_comp (isConformalBijection_cmpMap hs ht hK h0s)
      ⟨fun z _ => (differentiableAt_id.sub_const c).differentiableWithinAt,
        bijOn_sub_preimage (cmpDom (e.inv s) (e.inv t)) c⟩
  have hΛa : ∀ z ∈ recipChart (e.inv t) '' ball 0 1,
      AnalyticAt ℂ (fun z => cInv e s z + c) z := fun z hz =>
    ((hcI.1.analyticOnNhd hRo_s) z (hRts hz)).add analyticAt_const
  have hΛm : MapsTo (fun z => cInv e s z + c) (recipChart (e.inv t) '' ball 0 1) U₂ := by
    intro z hz
    show cInv e s z + c - c ∈ cmpDom (e.inv s) (e.inv t)
    rw [add_sub_cancel_right]
    obtain ⟨w, hw, rfl⟩ := hRts hz
    rw [cInv_spec hs w hw]
    exact ⟨hw, hz⟩
  have hc0 := cInv_zero hs
  have h1 : (fun z => z - c) (cInv e s 0 + c) = 0 := by simp [hc0]
  have h2 : (cmpMap (e.inv s) (e.inv t) ∘ fun z => z - c) (cInv e s 0 + c) = 0 := by
    simp only [comp_apply, add_sub_cancel_right, hc0]
    exact cmpMap_zero hs ht hK h0s
  have hq : ∀ u : ℂ → ℝ, ∫ y, u y * q y = ∫ x, u (cInv e s x + c) * ψ x := by
    intro u
    have hh := integral_add_right_eq_self (μ := (volume : Measure ℂ)) (fun y => u y * a (y - c)) c
    show ∫ y, u y * a (y - c) = _
    rw [← hh]
    simp only [add_sub_cancel_right]
    exact SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest cIs ψs
      (fun x => u (x + c))
  have key := zeroGFFTestCov_sub_radial (U₁ := U₁) (U₂ := U₂)
    (preimage_sub_shiftH_subset_H subset_rfl) (fun z hz => hCD hz) hψ₁ hψ₂ hRo_t hΛa hΛm h1 h2 q
    (fun x => confPushTest_nonneg cIs hψ0 (x - c)) hq ψ.continuous hδ hB hsupp hrad
  have hd1 : deriv (cmpMap (e.inv s) (e.inv t) ∘ fun z => z - c) (cInv e s 0 + c) =
      deriv (cmpMap (e.inv s) (e.inv t)) 0 := by
    rw [hc0, zero_add]
    change deriv (fun z => cmpMap (e.inv s) (e.inv t) (z - c)) c = _
    rw [deriv_comp_sub_const, sub_self]
  have hd2 : deriv (fun z : ℂ => z - c) (cInv e s 0 + c) = 1 := by
    rw [deriv_sub_const, deriv_id'']
  rw [hd1, hd2, log_norm_deriv_cmpMap hs ht hK h0s, norm_one, Real.log_one, sub_zero] at key
  rw [gS, gT, ← tr1, ← tr2]
  exact key.trans (by ring)

end Main

/-! ### Scaling of the kernel along a pushed test -/

theorem coe_confPushTest_smul {φ : ℂ → ℂ} {U V : Opens ℂ} (hφ : IsConformalBijection φ U V)
    (c : ℝ) (g : LQGMetric.TestOn U) : ⇑(confPushTest hφ (c • g)) = c • ⇑(confPushTest hφ g) := by
  funext y
  show (V : Set ℂ).indicator
      (fun y => ‖deriv (invFunOn φ (U : Set ℂ)) y‖ ^ 2 * (c • g) (invFunOn φ (U : Set ℂ) y)) y =
    c * (V : Set ℂ).indicator
      (fun y => ‖deriv (invFunOn φ (U : Set ℂ)) y‖ ^ 2 * g (invFunOn φ (U : Set ℂ) y)) y
  by_cases hy : y ∈ (V : Set ℂ)
  · rw [indicator_of_mem hy, indicator_of_mem hy]
    show _ * (c * g _) = _
    ring
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]

/-- The kernel of a bounded domain is quadratic. -/
theorem zeroGFFTestCov_smul_bounded {V : Opens ℂ} (hV : Bornology.IsBounded (V : Set ℂ)) (c : ℝ)
    (φ : LQGMetric.TestOn V) :
    zeroGFFTestCov V (c • ⇑φ) (c • ⇑φ) = c ^ 2 * zeroGFFTestCov V φ φ := by
  have hadm := LQGMetric.zbAdmissible_of_isBounded hV
  have h := LQGMetric.zeroGFFTestCov_eq_inner hadm (c • φ) (c • φ)
  have hc : ⇑(c • φ) = c • ⇑φ := rfl
  rw [hc] at h
  rw [h, zbRiesz_smulV hadm, real_inner_smul_left, real_inner_smul_right,
    ← LQGMetric.zeroGFFTestCov_eq_inner hadm]
  ring

/-- **The kernel along a pushed test is quadratic** in the plane. -/
theorem greenCov_planeTest_smul {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
    (hKs : IsClosed (e.trace s)) (χ : LQGMetric.TestOn puncPlane)
    (hχ : tsupport χ ⊆ recipChart (e.inv s) '' ball 0 1) (c : ℝ) :
    greenCov (e.outside s) (c • ⇑(planeTest χ)) (c • ⇑(planeTest χ)) =
      c ^ 2 * greenCov (e.outside s) (planeTest χ) (planeTest χ) := by
  have hRo : IsOpen (recipChart (e.inv s) '' ball 0 1) := isOpen_recipImage hf
  let Ps : Opens ℂ := ⟨recipChart (e.inv s) '' ball 0 1 \ {0}, hRo.sdiff isClosed_singleton⟩
  have hPsP : (Ps : Set ℂ) ⊆ puncPlane := fun z hz => hz.2
  let Ds : Opens ℂ := ⟨ball 0 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩
  have hDb : Bornology.IsBounded (Ds : Set ℂ) := isBounded_ball.subset diff_subset
  have cIs : IsConformalBijection (cInv e s) Ps Ds :=
    confBij_restrict (isConformalBijection_cInv hf) diff_subset (image_cInv_diff hf subset_rfl)
  have iVs : IsConformalBijection (fun z : ℂ => z⁻¹) Ps
      (planePart (unboundedComp (e.trace s)) hf.1.1.2.1.1) :=
    confBij_restrict invPlane hPsP (image_inv_recip hf)
  let χs : LQGMetric.TestOn Ps :=
    ⟨⇑χ, χ.contDiff, χ.hasCompactSupport, fun x hx => ⟨hχ hx, χ.tsupport_subset hx⟩⟩
  have hchain : ∀ g : LQGMetric.TestOn Ps, greenCov (e.outside s) (confPushTest iVs g)
      (confPushTest iVs g) = zeroGFFTestCov Ds (confPushTest cIs g) (confPushTest cIs g) :=
    fun g => (greenCov_outside_eq e s hKs hf.1.1.2.1.1
      (fun z hz => (confPushTest iVs g).zero_on_compl hz)).trans
      ((SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal iVs g g).trans
      (SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal cIs g g).symm)
  have pS : ⇑(planeTest χ) = ⇑(confPushTest iVs χs) :=
    (coe_confPushTest_restrict invPlane iVs hPsP χ χs rfl).symm
  have h1 := hchain (c • χs)
  rw [coe_confPushTest_smul, coe_confPushTest_smul, zeroGFFTestCov_smul_bounded hDb] at h1
  rw [pS, h1, hchain]

end IGBlueprint.Lib.N21_3
