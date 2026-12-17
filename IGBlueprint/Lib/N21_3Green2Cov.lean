import IGBlueprint.Lib.N21_3Green2
import IGBlueprint.Lib.N21_3VarFix
import IGBlueprint.Lib.N21_3ModeRad
import IGBlueprint.Lib.N21_3Coef
import InteractingSLE.Spec.Sec7.LocalExtDCov

set_option autoImplicit false
noncomputable section

open Complex Set Filter Metric MeasureTheory TopologicalSpace Function
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open QuantumZipper (H zeroGFFTestCov)
open scoped ComplexConjugate NNReal

/-! # Node 21.3: the two-point covariance variation of a signed test (IG.tex (green))

`zeroGFFTestCov_sub_two` (N21_3Kernel2) writes `G_{U₁}(f, a) − G_{U₂}(f, a)` as the integral of
`f(x) a(y)` against the difference of the Green kernels when `a ≥ 0`. Writing a signed test as
`F − X` with `F, X ≥ 0` and using bilinearity in `ℍ` (`LocalExt.zeroGFFTestCov_sub_right`), the
same holds for any second test (`zeroGFFTestCov_sub_two_signed`). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint InteractingSLE InteractingSLE.Sec6

/-- The lift of a test on a subdomain of `ℍ` to a test on `ℍ`. -/
def liftTestH {U : Opens ℂ} (hU : (U : Set ℂ) ⊆ H) (f : LQGMetric.TestOn U) :
    LQGMetric.TestOn upperHalfPlaneOpens :=
  ⟨f, f.contDiff, f.hasCompactSupport, f.tsupport_subset.trans hU⟩

theorem coe_liftTestH {U : Opens ℂ} (hU : (U : Set ℂ) ⊆ H) (f : LQGMetric.TestOn U) :
    ⇑(liftTestH hU f) = ⇑f := rfl

/-- **The two-point covariance variation for a signed second test.** -/
theorem zeroGFFTestCov_sub_two_signed {U₁ U₂ : Opens ℂ} (h₁ : (U₁ : Set ℂ) ⊆ H)
    (h₂₁ : (U₂ : Set ℂ) ⊆ U₁) {ψ₁ ψ₂ : ℂ → ℂ}
    (hψ₁ : IsConformalBijection ψ₁ U₁ (ball 0 1)) (hψ₂ : IsConformalBijection ψ₂ U₂ (ball 0 1))
    (f g F X : LQGMetric.TestOn U₂) (hF0 : ∀ x, 0 ≤ F x) (hX0 : ∀ x, 0 ≤ X x)
    (hg : ∀ x, g x = F x - X x) :
    zeroGFFTestCov U₁ f g - zeroGFFTestCov U₂ f g =
      ∫ p, f p.1 * g p.2 * (greenDiff ψ₂ p.1 p.2 - greenDiff ψ₁ p.1 p.2)
        ∂((volume : Measure ℂ).prod volume) ∧
    Integrable (fun p : ℂ × ℂ => f p.1 * g p.2 * (greenDiff ψ₂ p.1 p.2 - greenDiff ψ₁ p.1 p.2))
      ((volume : Measure ℂ).prod volume) := by
  have h₂ : (U₂ : Set ℂ) ⊆ H := h₂₁.trans h₁
  obtain ⟨eF, iF⟩ := zeroGFFTestCov_sub_two h₁ h₂₁ hψ₁ hψ₂ f F hF0
  obtain ⟨eX, iX⟩ := zeroGFFTestCov_sub_two h₁ h₂₁ hψ₁ hψ₂ f X hX0
  have hgc : ⇑g = ⇑(liftTestH h₂ F - liftTestH h₂ X) := by
    funext x; rw [hg x]; rfl
  have split : ∀ U : Opens ℂ, (U : Set ℂ) ⊆ H →
      zeroGFFTestCov U f g = zeroGFFTestCov U f F - zeroGFFTestCov U f X := by
    intro U hU
    rw [hgc, show (⇑f : ℂ → ℝ) = ⇑(liftTestH h₂ f) from rfl,
      LocalExt.zeroGFFTestCov_sub_right U.isOpen hU]
    rfl
  have hint := iF.sub iX
  have hfun : (fun p : ℂ × ℂ => f p.1 * F p.2 * (greenDiff ψ₂ p.1 p.2 - greenDiff ψ₁ p.1 p.2) -
      f p.1 * X p.2 * (greenDiff ψ₂ p.1 p.2 - greenDiff ψ₁ p.1 p.2)) =
      fun p => f p.1 * g p.2 * (greenDiff ψ₂ p.1 p.2 - greenDiff ψ₁ p.1 p.2) := by
    funext p; rw [hg p.2]; ring
  refine ⟨?_, by rw [← hfun]; exact hint⟩
  rw [split U₁ h₁, split U₂ h₂, ← hfun, integral_sub iF iX, ← eF, ← eX]
  ring

/-- The kernel of the variance difference in the shifted chart at `s`. -/
def kerST (e : PlaneRay) (s t : ℝ) (x y : ℂ) : ℝ :=
  greenDiff (cmpMap (e.inv s) (e.inv t) ∘ fun z => z - shiftH) x y -
    greenDiff (fun z => z - shiftH) x y

/-- **The shifted kernel is the difference of disk Green functions.** -/
theorem kerST_eq (e : PlaneRay) (s t : ℝ) {x y : ℂ} (hxy : x ≠ y)
    (hΦ : cmpMap (e.inv s) (e.inv t) x ≠ cmpMap (e.inv s) (e.inv t) y) :
    kerST e s t (x + shiftH) (y + shiftH) =
      green2 x y - green2 (cmpMap (e.inv s) (e.inv t) x) (cmpMap (e.inv s) (e.inv t) y) := by
  have hne : x + shiftH ≠ y + shiftH := fun h => hxy (add_right_cancel h)
  have hd1 : dslope (fun z => z - shiftH) (y + shiftH) (x + shiftH) = 1 := by
    rw [dslope_of_ne _ hne, slope_def_field]
    rw [add_sub_add_right_eq_sub]
    simp only [add_sub_cancel_right]
    exact div_self (sub_ne_zero.2 hxy)
  have hd2 : dslope (cmpMap (e.inv s) (e.inv t) ∘ fun z => z - shiftH) (y + shiftH) (x + shiftH) =
      (cmpMap (e.inv s) (e.inv t) x - cmpMap (e.inv s) (e.inv t) y) / (x - y) := by
    rw [dslope_of_ne _ hne, slope_def_field]
    simp only [comp_apply, add_sub_cancel_right]
    congr 1; ring
  unfold kerST greenDiff green2
  rw [hd1, hd2, norm_one, Real.log_one, norm_div,
    Real.log_div (norm_ne_zero_iff.2 (sub_ne_zero.2 hΦ)) (norm_ne_zero_iff.2 (sub_ne_zero.2 hxy))]
  simp only [comp_apply, add_sub_cancel_right, starRingEnd_apply]
  ring

/-- **A test is a difference of two nonnegative tests with supports in the same open set.** -/
theorem exists_nonneg_sub {P : Opens ℂ} (f : LQGMetric.TestOn P) {V : Set ℂ} (hV : IsOpen V)
    (hfV : tsupport f ⊆ V) :
    ∃ F X : LQGMetric.TestOn P, (∀ x, 0 ≤ F x) ∧ (∀ x, 0 ≤ X x) ∧ f = F - X ∧
      tsupport F ⊆ V ∧ tsupport X ⊆ V := by
  have hK : IsCompact (tsupport f) := f.hasCompactSupport
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK (hV.inter P.isOpen)
    (subset_inter hfV f.tsupport_subset)
  obtain ⟨χ, hχc, hχr, hχs, hχ1⟩ := exists_contDiff_support_eq_eq_one_iff
    (n := (⊤ : ℕ∞)) isOpen_interior (isClosed_tsupport f) hKL
  have hχt : tsupport χ ⊆ L := by
    rw [tsupport, hχs]
    exact (closure_mono interior_subset).trans hL.isClosed.closure_subset
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => (hχr ⟨x, rfl⟩).1
  obtain ⟨C, hC⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  set M := max C 0
  have hXc : HasCompactSupport (fun x => M * χ x) :=
    hL.of_isClosed_subset (isClosed_tsupport _) (tsupport_mul_subset_right.trans hχt)
  let X : LQGMetric.TestOn P := ⟨fun x => M * χ x, contDiff_const.mul hχc, hXc,
    (tsupport_mul_subset_right.trans hχt).trans (hLU.trans inter_subset_right)⟩
  have hXt : tsupport X ⊆ L := tsupport_mul_subset_right.trans hχt
  refine ⟨f + X, X, fun x => ?_, fun x => mul_nonneg (le_max_right _ _) (hχ0 x), by abel, ?_,
    hXt.trans (hLU.trans inter_subset_left)⟩
  · show 0 ≤ f x + M * χ x
    by_cases hx : x ∈ tsupport f
    · rw [(hχ1 x).1 hx, mul_one]
      have := hC x
      rw [Real.norm_eq_abs] at this
      linarith [neg_abs_le (f x), le_max_left C 0]
    · rw [image_eq_zero_of_notMem_tsupport hx, zero_add]
      exact mul_nonneg (le_max_right _ _) (hχ0 x)
  · refine (tsupport_add (f := ⇑f) (g := ⇑X)).trans (union_subset hfV
      (hXt.trans (hLU.trans inter_subset_left)))

section Main

variable {e : PlaneRay} {s t : ℝ} (hs : reciprocalDisk (e.trace s) s (e.inv s))
  (ht : reciprocalDisk (e.trace t) t (e.inv t)) (hst : s ≤ t)
include hs ht hst

/-- **The variance difference of a signed reciprocal test as an iterated kernel integral.** -/
theorem greenCov_sub_iter (hKs : IsClosed (e.trace s)) (hKt : IsClosed (e.trace t))
    (f F X : LQGMetric.TestOn puncPlane) (hF0 : ∀ x, 0 ≤ F x) (hX0 : ∀ x, 0 ≤ X x)
    (hfFX : f = F - X) (hsf : tsupport f ⊆ recipChart (e.inv t) '' ball 0 1)
    (hsF : tsupport F ⊆ recipChart (e.inv t) '' ball 0 1)
    (hsX : tsupport X ⊆ recipChart (e.inv t) '' ball 0 1) :
    ∃ a : ℂ → ℝ, Continuous a ∧ HasCompactSupport a ∧ tsupport a ⊆ cmpDom (e.inv s) (e.inv t) ∧
      (∀ u : ℂ → ℝ, ∫ x, u x * a x = ∫ z, u (cInv e s z) * f z) ∧
      greenCov (e.outside s) (planeTest f) (planeTest f) -
        greenCov (e.outside t) (planeTest f) (planeTest f) =
        ∫ x, a x * ∫ y, a y * kerST e s t (x + shiftH) (y + shiftH) := by
  have h0s := zero_mem_trace e s
  have hK := trace_mono e hst
  have hRo_s : IsOpen (recipChart (e.inv s) '' ball 0 1) := isOpen_recipImage hs
  have hRo_t : IsOpen (recipChart (e.inv t) '' ball 0 1) := isOpen_recipImage ht
  have hRts := recipImage_anti hs ht hst
  let Ps : Opens ℂ := ⟨recipChart (e.inv s) '' ball 0 1 \ {0}, hRo_s.sdiff isClosed_singleton⟩
  let Pt : Opens ℂ := ⟨recipChart (e.inv t) '' ball 0 1 \ {0}, hRo_t.sdiff isClosed_singleton⟩
  have hPts : (Pt : Set ℂ) ⊆ Ps := sdiff_subset_sdiff_left hRts
  have hPsP : (Ps : Set ℂ) ⊆ puncPlane := fun z hz => hz.2
  have hPtP : (Pt : Set ℂ) ⊆ puncPlane := fun z hz => hz.2
  have hCo : IsOpen (cmpDom (e.inv s) (e.inv t)) := isOpen_cmpDom hs ht hK h0s
  have hCD : cmpDom (e.inv s) (e.inv t) ⊆ ball 0 1 := fun w hw => hw.1
  let Ds : Opens ℂ := ⟨ball 0 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩
  let Dt : Opens ℂ := ⟨cmpDom (e.inv s) (e.inv t) \ {0}, hCo.sdiff isClosed_singleton⟩
  have hcI := isConformalBijection_cInv hs
  have cIs : IsConformalBijection (cInv e s) Ps Ds :=
    confBij_restrict hcI sdiff_subset (image_cInv_diff hs subset_rfl)
  have cIt : IsConformalBijection (cInv e s) Pt Dt := by
    refine confBij_restrict hcI (sdiff_subset.trans hRts) ?_
    show cInv e s '' (recipChart (e.inv t) '' ball 0 1 \ {0}) = cmpDom (e.inv s) (e.inv t) \ {0}
    rw [← image_recipChart_cmpDom hs ht hst]
    exact image_cInv_diff hs hCD
  have iVs : IsConformalBijection (fun z : ℂ => z⁻¹) Ps
      (planePart (unboundedComp (e.trace s)) hs.1.1.2.1.1) :=
    confBij_restrict invPlane hPsP (image_inv_recip hs)
  have iVt : IsConformalBijection (fun z : ℂ => z⁻¹) Pt
      (planePart (unboundedComp (e.trace t)) ht.1.1.2.1.1) :=
    confBij_restrict invPlane hPtP (image_inv_recip ht)
  -- the tests on the reciprocal images
  have hsupp_t : ∀ h : LQGMetric.TestOn puncPlane, tsupport h ⊆ recipChart (e.inv t) '' ball 0 1 →
      tsupport h ⊆ (Pt : Set ℂ) := fun h hh x hx => ⟨hh hx, h.tsupport_subset hx⟩
  let tT : ∀ h : LQGMetric.TestOn puncPlane, tsupport h ⊆ recipChart (e.inv t) '' ball 0 1 →
      LQGMetric.TestOn Pt := fun h hh => ⟨⇑h, h.contDiff, h.hasCompactSupport, hsupp_t h hh⟩
  let tS : ∀ h : LQGMetric.TestOn puncPlane, tsupport h ⊆ recipChart (e.inv t) '' ball 0 1 →
      LQGMetric.TestOn Ps := fun h hh =>
    ⟨⇑h, h.contDiff, h.hasCompactSupport, (hsupp_t h hh).trans hPts⟩
  set ψt := tT f hsf
  set ψs := tS f hsf
  have pS : ⇑(planeTest f) = ⇑(confPushTest iVs ψs) :=
    (coe_confPushTest_restrict invPlane iVs hPsP f ψs rfl).symm
  have pT : ⇑(planeTest f) = ⇑(confPushTest iVt ψt) :=
    (coe_confPushTest_restrict invPlane iVt hPtP f ψt rfl).symm
  set a : ℂ → ℝ := ⇑(confPushTest cIs ψs) with ha
  have hcoe : ⇑(confPushTest cIt ψt) = a :=
    coe_confPushTest_restrict cIs cIt hPts ψs ψt rfl
  have gS : greenCov (e.outside s) (planeTest f) (planeTest f) =
      zeroGFFTestCov (ball 0 1) a a :=
    calc greenCov (e.outside s) (planeTest f) (planeTest f)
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
  have gT : greenCov (e.outside t) (planeTest f) (planeTest f) =
      zeroGFFTestCov (cmpDom (e.inv s) (e.inv t)) a a := by
    rw [← hcoe]
    calc greenCov (e.outside t) (planeTest f) (planeTest f)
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
  -- the shifted pushes of `f`, `F`, `X`
  let qOf : ∀ h : LQGMetric.TestOn puncPlane, (hh : tsupport h ⊆ recipChart (e.inv t) '' ball 0 1) →
      LQGMetric.TestOn U₂ := fun h hh =>
    ⟨fun z => confPushTest cIs (tS h hh) (z - c),
      (confPushTest cIs (tS h hh)).contDiff.comp (contDiff_id.sub contDiff_const),
      (confPushTest cIs (tS h hh)).hasCompactSupport.comp_homeomorph (Homeomorph.subRight c),
      (tsupport_comp_subset_preimage _ (continuous_sub_right c)).trans (preimage_mono (show
        tsupport ⇑(confPushTest cIs (tS h hh)) ⊆ cmpDom (e.inv s) (e.inv t) by
        rw [← coe_confPushTest_restrict cIs cIt hPts (tS h hh) (tT h hh) rfl]
        exact (confPushTest cIt (tT h hh)).tsupport_subset.trans sdiff_subset))⟩
  have hqf : ∀ z, qOf f hsf z = a (z - c) := fun z => rfl
  have hlin : tS f hsf = tS F hsF - tS X hsX := by
    ext x; show f x = F x - X x; rw [hfFX]; rfl
  have hqFX : ∀ z, qOf f hsf z = qOf F hsF z - qOf X hsX z := by
    intro z
    show confPushTest cIs (tS f hsf) (z - c) = confPushTest cIs (tS F hsF) (z - c) -
      confPushTest cIs (tS X hsX) (z - c)
    rw [hlin, ContinuousLinearMap.map_sub]; rfl
  have hψ₁ : IsConformalBijection (fun z => z - c) U₁ (ball 0 1) :=
    ⟨fun z _ => (differentiableAt_id.sub_const c).differentiableWithinAt,
      bijOn_sub_preimage (ball 0 1) c⟩
  have hψ₂ : IsConformalBijection (cmpMap (e.inv s) (e.inv t) ∘ fun z => z - c) U₂ (ball 0 1) :=
    isConformalBijection_comp (isConformalBijection_cmpMap hs ht hK h0s)
      ⟨fun z _ => (differentiableAt_id.sub_const c).differentiableWithinAt,
        bijOn_sub_preimage (cmpDom (e.inv s) (e.inv t)) c⟩
  obtain ⟨key, -⟩ := zeroGFFTestCov_sub_two_signed (U₁ := U₁) (U₂ := U₂)
    (preimage_sub_shiftH_subset_H subset_rfl) (fun z hz => hCD hz) hψ₁ hψ₂
    (qOf f hsf) (qOf f hsf) (qOf F hsF) (qOf X hsX)
    (fun x => confPushTest_nonneg cIs hF0 (x - c)) (fun x => confPushTest_nonneg cIs hX0 (x - c))
    hqFX
  -- the change of variables in both arguments
  have hq : ∀ u : ℂ → ℝ, ∫ y, u y * qOf f hsf y = ∫ x, u (cInv e s x + c) * f x := by
    intro u
    have hh := integral_add_right_eq_self (μ := (volume : Measure ℂ))
      (fun y => u y * a (y - c)) c
    show ∫ y, u y * a (y - c) = _
    rw [← hh]
    simp only [add_sub_cancel_right]
    exact SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest cIs ψs
      (fun x => u (x + c))
  have hint : Integrable (fun p : ℂ × ℂ => qOf f hsf p.1 * qOf f hsf p.2 * kerST e s t p.1 p.2)
      ((volume : Measure ℂ).prod volume) :=
    (zeroGFFTestCov_sub_two_signed (U₁ := U₁) (U₂ := U₂)
      (preimage_sub_shiftH_subset_H subset_rfl) (fun z hz => hCD hz) hψ₁ hψ₂
      (qOf f hsf) (qOf f hsf) (qOf F hsF) (qOf X hsX)
      (fun x => confPushTest_nonneg cIs hF0 (x - c))
      (fun x => confPushTest_nonneg cIs hX0 (x - c)) hqFX).2
  have hiter : ∫ p, qOf f hsf p.1 * qOf f hsf p.2 * kerST e s t p.1 p.2
      ∂((volume : Measure ℂ).prod volume) =
      ∫ x, a x * ∫ y, a y * kerST e s t (x + c) (y + c) := by
    rw [integral_prod _ hint]
    have e1 : ∀ x, ∫ y, qOf f hsf x * qOf f hsf y * kerST e s t x y =
        qOf f hsf x * ∫ y, a y * kerST e s t x (y + c) := by
      intro x
      rw [← integral_const_mul, ← integral_add_right_eq_self
        (fun y => qOf f hsf x * qOf f hsf y * kerST e s t x y) c]
      congr 1; funext y
      show qOf f hsf x * a (y + c - c) * _ = _
      rw [add_sub_cancel_right]; ring
    simp_rw [e1]
    rw [← integral_add_right_eq_self
      (fun x => qOf f hsf x * ∫ y, a y * kerST e s t x (y + c)) c]
    congr 1; funext x
    show a (x + c - c) * _ = _
    rw [add_sub_cancel_right]
  refine ⟨a, hac, (confPushTest cIs ψs).hasCompactSupport, ?_, fun u =>
    SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest cIs ψs u, ?_⟩
  · rw [← hcoe]; exact (confPushTest cIt ψt).tsupport_subset.trans sdiff_subset
  rw [gS, gT, ← tr1, ← tr2]
  rw [← hiter]
  exact key

end Main

/-- **The variance difference of a signed reciprocal test** (IG.tex (green), two-point Hadamard):
`G_s(f, f) − G_{s+t}(f, f) = ∫₀ᵗ P_u(f)² du` with `P_u(f) = ∫ f(z) P_u(g_u(c_s z)) dz`. -/
theorem greenCov_sub_hadamard {e : PlaneRay} {s : ℝ} {t : ℝ≥0} (hs : e.atTip s)
    (hgen : ∀ u : ℝ≥0, u ≤ t → e.atTip (s + u) ∧ e.step s u)
    (hW : ContinuousOn (fun r : ℝ => (e.inward s).W r.toNNReal) (Icc 0 (t : ℝ)))
    (hKs : IsClosed (e.trace s)) (hKt : IsClosed (e.trace (s + t)))
    (f F X : LQGMetric.TestOn puncPlane) (hF0 : ∀ x, 0 ≤ F x) (hX0 : ∀ x, 0 ≤ X x)
    (hfFX : f = F - X) (hsf : tsupport f ⊆ recipChart (e.inv (s + t)) '' ball 0 1)
    (hsF : tsupport F ⊆ recipChart (e.inv (s + t)) '' ball 0 1)
    (hsX : tsupport X ⊆ recipChart (e.inv (s + t)) '' ball 0 1) :
    greenCov (e.outside s) (planeTest f) (planeTest f) -
      greenCov (e.outside (s + t)) (planeTest f) (planeTest f) =
      ∫ u in (0 : ℝ)..t, (∫ z, f z *
        hadK (e.inward s).W u (radialMap (e.inward s).W u.toNNReal (cInv e s z))) ^ 2 := by
  obtain ⟨ht, hstep⟩ := hgen t le_rfl
  have hst : s ≤ s + t := by linarith [t.coe_nonneg]
  have hK : e.trace s ⊆ e.trace (s + t) := trace_mono e hst
  have h0 := zero_mem_trace e s
  have hΦ := isConformalBijection_cmpMap hs.1 ht.1 hK h0
  have hUo := isOpen_cmpDom hs.1 ht.1 hK h0
  have hdom := cmpDom_eq_radialDomain hs hstep
  obtain ⟨a, hac, hacs, hats, hpush, heq⟩ :=
    greenCov_sub_iter hs.1 ht.1 hst hKs hKt f F X hF0 hX0 hfFX hsf hsF hsX
  rw [heq]
  set W := (e.inward s).W
  have hats' : tsupport a ⊆ radialDomain W t := hdom ▸ hats
  have hg : ContinuousOn (radialMap W t) (radialDomain W t) := by
    rw [← hdom]
    refine hΦ.1.continuousOn.congr fun w hw => ?_
    rw [hdom] at hw
    exact (cmpMap_eq_radialMap ht hstep hw).symm
  have hinj : ∀ u ∈ Icc (0 : ℝ) t, InjOn (radialMap W u.toNNReal) (radialDomain W t) := by
    intro u hu
    have hut : u.toNNReal ≤ t := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu.1]; exact hu.2
    obtain ⟨hu', hstepu⟩ := hgen u.toNNReal hut
    have hKu : e.trace s ⊆ e.trace (s + u.toNNReal) :=
      trace_mono e (by linarith [(u.toNNReal).coe_nonneg])
    have hΦu := isConformalBijection_cmpMap hs.1 hu'.1 hKu h0
    have hdomu := cmpDom_eq_radialDomain hs hstepu
    intro x hx y hy hxy
    have hx' := radialDomain_anti hut hx
    have hy' := radialDomain_anti hut hy
    refine hΦu.2.injOn (hdomu ▸ hx') (hdomu ▸ hy') ?_
    rw [cmpMap_eq_radialMap hu' hstepu hx', cmpMap_eq_radialMap hu' hstepu hy']
    exact hxy
  have hker : ∀ x y, a x * (a y * kerST e s (s + t) (x + shiftH) (y + shiftH)) =
      a x * (a y * (green2 x y - green2 (radialMap W t x) (radialMap W t y))) ∨ x = y := by
    intro x y
    by_cases hxy : x = y
    · exact Or.inr hxy
    left
    by_cases hx : x ∈ tsupport a
    · by_cases hy : y ∈ tsupport a
      · have hne : cmpMap (e.inv s) (e.inv (s + t)) x ≠ cmpMap (e.inv s) (e.inv (s + t)) y :=
          fun h => hxy (hΦ.2.injOn (hats hx) (hats hy) h)
        rw [kerST_eq e s (s + t) hxy hne, cmpMap_eq_radialMap ht hstep (hats' hx),
          cmpMap_eq_radialMap ht hstep (hats' hy)]
      · simp [image_eq_zero_of_notMem_tsupport hy]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hne : ∀ x, ∀ᵐ y ∂(volume : Measure ℂ), y ≠ x := fun x => by
    have := measure_eq_zero_iff_ae_notMem.1 (measure_singleton (μ := (volume : Measure ℂ)) x)
    filter_upwards [this] with y hy using hy
  have hstep1 : ∀ x, a x * ∫ y, a y * kerST e s (s + t) (x + shiftH) (y + shiftH) =
      a x * ∫ y, a y * (green2 x y - green2 (radialMap W t x) (radialMap W t y)) := by
    intro x
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae ((hne x).mono fun y hy => ?_)
    exact (hker x y).resolve_right (Ne.symm hy)
  simp_rw [hstep1]
  rw [integral_green2_radialMap hW (hdom ▸ hUo) hg hac hacs hats' hinj]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show (∫ x, hadF W a (x, u)) ^ 2 = _
  congr 1
  have := hpush (fun x => hadK W u (radialMap W u.toNNReal x))
  simp only [hadF]
  rw [show (fun x => a x * hadK W u (radialMap W u.toNNReal x)) =
    fun x => hadK W u (radialMap W u.toNNReal x) * a x from funext fun x => mul_comm _ _, this]
  congr 1; funext z; ring

/-- **The variance difference of any reciprocal test** (no sign condition). -/
theorem greenCov_sub_hadamard_test {e : PlaneRay} {s : ℝ} {t : ℝ≥0} (hs : e.atTip s)
    (hgen : ∀ u : ℝ≥0, u ≤ t → e.atTip (s + u) ∧ e.step s u)
    (hW : ContinuousOn (fun r : ℝ => (e.inward s).W r.toNNReal) (Icc 0 (t : ℝ)))
    (hKs : IsClosed (e.trace s)) (hKt : IsClosed (e.trace (s + t)))
    (f : LQGMetric.TestOn puncPlane) (hsf : tsupport f ⊆ recipChart (e.inv (s + t)) '' ball 0 1) :
    greenCov (e.outside s) (planeTest f) (planeTest f) -
      greenCov (e.outside (s + t)) (planeTest f) (planeTest f) =
      ∫ u in (0 : ℝ)..t, (∫ z, f z *
        hadK (e.inward s).W u (radialMap (e.inward s).W u.toNNReal (cInv e s z))) ^ 2 := by
  obtain ⟨F, X, hF0, hX0, hfFX, hsF, hsX⟩ :=
    exists_nonneg_sub f (isOpen_recipImage (hgen t le_rfl).1.1) hsf
  exact greenCov_sub_hadamard hs hgen hW hKs hKt f F X hF0 hX0 hfFX hsf hsF hsX

section Modes

variable {e : PlaneRay} {s : ℝ} {t : ℝ≥0} {δ : ℝ} {b : ℂ → ℝ}

/-- **The two modes of the kernel in the reciprocal coordinate**: the chart `g_u ∘ c_s` fixes `0`
with derivative `e^{s+u}`. -/
theorem kernel_modes_recip (hs : e.atTip s)
    (hgen : ∀ u : ℝ≥0, u ≤ t → e.atTip (s + u) ∧ e.step s u) (hδ : 0 ≤ δ)
    (hB : closedBall 0 δ ⊆ recipChart (e.inv (s + t)) '' ball 0 1)
    (hbc : Continuous b) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) t) :
    (∫ z, b z * z.re *
        hadK (e.inward s).W u (radialMap (e.inward s).W u.toNNReal (cInv e s z)) =
      Real.exp (s + u) * Real.cos ((e.inward s).W u.toNNReal) * ∫ z, b z * ‖z‖ ^ 2) ∧
    (∫ z, b z * z.im *
        hadK (e.inward s).W u (radialMap (e.inward s).W u.toNNReal (cInv e s z)) =
      Real.exp (s + u) * Real.sin ((e.inward s).W u.toNNReal) * ∫ z, b z * ‖z‖ ^ 2) := by
  set W := (e.inward s).W with hWdef
  have hut : u.toNNReal ≤ t := by rw [Real.toNNReal_le_iff_le_coe]; exact hu.2
  obtain ⟨htu, hstep⟩ := hgen _ hut
  obtain ⟨htt, hstept⟩ := hgen t le_rfl
  have hst : s ≤ s + t := by linarith [t.coe_nonneg]
  have hK : e.trace s ⊆ e.trace (s + u.toNNReal) :=
    trace_mono e (by linarith [(u.toNNReal).coe_nonneg])
  have hdom := cmpDom_eq_radialDomain hs hstep
  have hdomt := cmpDom_eq_radialDomain hs hstept
  have hΦ := isConformalBijection_cmpMap hs.1 htu.1 hK (zero_mem_trace e s)
  have hrU : IsOpen (radialDomain W u.toNNReal) :=
    hdom ▸ isOpen_cmpDom hs.1 htu.1 hK (zero_mem_trace e s)
  have hrd : DifferentiableOn ℂ (radialMap W u.toNNReal) (radialDomain W u.toNNReal) := by
    have h1 := hΦ.1
    rw [hdom] at h1
    exact h1.congr fun w hw => (cmpMap_eq_radialMap htu hstep hw).symm
  let V := recipChart (e.inv (s + t)) '' ball 0 1
  have hVo : IsOpen V := isOpen_recipImage htt.1
  have hmaps : MapsTo (cInv e s) V (radialDomain W u.toNNReal) := by
    intro z hz
    change z ∈ recipChart (e.inv (s + t)) '' ball 0 1 at hz
    rw [← image_recipChart_cmpDom hs.1 htt.1 hst] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [cInv_spec hs.1 w hw.1]
    exact radialDomain_anti hut (hdomt ▸ hw)
  have hcd : DifferentiableOn ℂ (cInv e s) V :=
    (isConformalBijection_cInv hs.1).1.mono (recipImage_anti hs.1 htt.1 hst)
  have hg : DifferentiableOn ℂ (radialMap W u.toNNReal ∘ cInv e s) V := hrd.comp hcd hmaps
  have hgD : MapsTo (radialMap W u.toNNReal ∘ cInv e s) V D :=
    fun z hz => radialMap_mem (hmaps hz)
  have hg0 : (radialMap W u.toNNReal ∘ cInv e s) 0 = 0 := by
    rw [comp_apply, cInv_zero hs.1, radialMap_zero]
  have h0V : (0 : ℂ) ∈ V := hB (mem_closedBall_self hδ)
  have hgd : deriv (radialMap W u.toNNReal ∘ cInv e s) 0 = (Real.exp (s + u) : ℂ) := by
    have hc : HasDerivAt (cInv e s) (Real.exp s : ℂ) 0 := by
      rw [← deriv_cInv_zero hs.1]
      exact ((hcd 0 h0V).differentiableAt (hVo.mem_nhds h0V)).hasDerivAt
    have h0r : cInv e s 0 ∈ radialDomain W u.toNNReal := hmaps h0V
    have hr : HasDerivAt (radialMap W u.toNNReal) (Real.exp u : ℂ) (cInv e s 0) := by
      have hgd' : deriv (radialMap W u.toNNReal) 0 = (Real.exp (u.toNNReal : ℝ) : ℂ) :=
        hstep.1.2.2.2.2.1
      rw [Real.coe_toNNReal _ hu.1] at hgd'
      have h0r' := h0r
      rw [cInv_zero hs.1] at h0r' ⊢
      rw [← hgd']
      exact ((hrd _ h0r').differentiableAt (hrU.mem_nhds h0r')).hasDerivAt
    rw [(hr.comp 0 hc).deriv, Real.exp_add]
    push_cast
    ring
  exact ⟨integral_re_mul_kernel hδ hVo hg hgD hB hg0 hgd hbc hsupp hrad _,
    integral_im_mul_kernel hδ hVo hg hgD hB hg0 hgd hbc hsupp hrad _⟩

theorem tsupport_mode_subset {b : ℂ → ℝ} (hsupp : ∀ x, δ < ‖x‖ → b x = 0) {V : Set ℂ}
    (hB : closedBall 0 δ ⊆ V) (m : ℂ → ℝ) : tsupport (fun z => b z * m z) ⊆ V :=
  (tsupport_mul_subset_left (f := b)).trans
    ((tsupport_subset_closedBall (z := 0) fun x hx => hsupp x (by rwa [sub_zero] at hx)).trans hB)

variable (hs : e.atTip s) (hgen : ∀ u : ℝ≥0, u ≤ t → e.atTip (s + u) ∧ e.step s u)
  (hW : ContinuousOn (fun r : ℝ => (e.inward s).W r.toNNReal) (Icc 0 (t : ℝ)))
  (hKs : IsClosed (e.trace s)) (hKt : IsClosed (e.trace (s + t))) (hδ : 0 ≤ δ)
  (hB : closedBall 0 δ ⊆ recipChart (e.inv (s + t)) '' ball 0 1)
  (hbc : Continuous b) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y)
include hs hgen hW hKs hKt hδ hB hbc hsupp hrad

/-- **The mode variance rate, cosine mode** (IG.tex 9200-9215):
`G_s(f, f) − G_{s+t}(f, f) = ∫₀ᵗ (e^{s+u} cos W_u ∫ b |z|²)² du` for `f = b · Re`. -/
theorem greenCov_mode_sub_re (f : LQGMetric.TestOn puncPlane) (hf : ∀ z, f z = b z * z.re) :
    greenCov (e.outside s) (planeTest f) (planeTest f) -
      greenCov (e.outside (s + t)) (planeTest f) (planeTest f) =
      ∫ u in (0 : ℝ)..t, (Real.exp (s + u) * Real.cos ((e.inward s).W u.toNNReal) *
        ∫ z, b z * ‖z‖ ^ 2) ^ 2 := by
  have hfe : ⇑f = fun z => b z * z.re := funext hf
  have hsf : tsupport f ⊆ recipChart (e.inv (s + t)) '' ball 0 1 := by
    rw [hfe]; exact tsupport_mode_subset hsupp hB _
  rw [greenCov_sub_hadamard_test hs hgen hW hKs hKt f hsf]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le t.coe_nonneg] at hu
  show (∫ z, f z * _) ^ 2 = _
  simp_rw [hf]
  rw [(kernel_modes_recip hs hgen hδ hB hbc hsupp hrad hu).1]

/-- **The mode variance rate, sine mode.** -/
theorem greenCov_mode_sub_im (f : LQGMetric.TestOn puncPlane) (hf : ∀ z, f z = b z * z.im) :
    greenCov (e.outside s) (planeTest f) (planeTest f) -
      greenCov (e.outside (s + t)) (planeTest f) (planeTest f) =
      ∫ u in (0 : ℝ)..t, (Real.exp (s + u) * Real.sin ((e.inward s).W u.toNNReal) *
        ∫ z, b z * ‖z‖ ^ 2) ^ 2 := by
  have hfe : ⇑f = fun z => b z * z.im := funext hf
  have hsf : tsupport f ⊆ recipChart (e.inv (s + t)) '' ball 0 1 := by
    rw [hfe]; exact tsupport_mode_subset hsupp hB _
  rw [greenCov_sub_hadamard_test hs hgen hW hKs hKt f hsf]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le t.coe_nonneg] at hu
  show (∫ z, f z * _) ^ 2 = _
  simp_rw [hf]
  rw [(kernel_modes_recip hs hgen hδ hB hbc hsupp hrad hu).2]

end Modes

end IGBlueprint.Lib.N21_3
