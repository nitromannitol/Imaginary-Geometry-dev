import IGBlueprint.Lib.N21_3First
import IGBlueprint.Lib.N21_3Mart

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Function MeasureTheory Complex
open scoped Real
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)

/-! # Node 21.3: the field at the linear-mode tests (IG.tex (first))

"There use ... sine and cosine of the angle times a radial bump normalized on the linear modes
for `J`." In the reciprocal coordinate the regular mean is `Re (firstH ∘ cInv)`, holomorphic on
the reciprocal image of the disc. For a radial bump `a` there:

* `apply_fixed_re`, `apply_fixed_im`: a field representing the mean (with any integer shift)
  takes at the pushed cosine/sine test the value
  `Re/−Im (firstH'(0) cInv'(0))/2 · ∫ a|z|²`;
* `mass_planeTest_re`, `_im`: the linear-mode tests have mass `0`, so every real multiple is
  resonant;
* `condExp_char_mode_re`, `_im`: hence the conditional character of `ξ` times the test at every
  real `ξ` is the Gaussian character with that mean (the exponential martingales of the linear
  modes, read from the record filtration). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint

section Mode

variable {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed)
  {δ : ℝ} (hδ0 : 0 ≤ δ) (hB : closedBall 0 δ ⊆ recipChart (e.inv s) '' ball 0 1)
  {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)

include hf in
theorem hasDerivAt_firstH_cInv (c : ℝ) :
    DifferentiableOn ℂ (fun z => firstH e p s (cInv e s z) + c) (recipChart (e.inv s) '' ball 0 1)
      ∧ deriv (fun z => firstH e p s (cInv e s z) + c) 0 =
        deriv (firstH e p s) 0 * deriv (cInv e s) 0 := by
  have hd := SmallGammaGeodesics.CC.differentiableOn_leftInv isOpen_ball
    (differentiableOn_recipChart hf (zero_mem_trace e s)) (injOn_recipChart hf (zero_mem_trace e s))
    (cInv_spec hf)
  have hF := differentiableOn_firstH hf p
  have hcomp : DifferentiableOn ℂ (fun z => firstH e p s (cInv e s z))
      (recipChart (e.inv s) '' ball 0 1) :=
    hF.comp hd fun z hz => SmallGammaGeodesics.CC.leftInv_mem (cInv_spec hf) hz
  refine ⟨hcomp.add (differentiableOn_const _), ?_⟩
  have h0 : (0 : ℂ) ∈ recipChart (e.inv s) '' ball 0 1 :=
    ⟨0, mem_ball_self one_pos, recipChart_zero hf⟩
  have hc0 : DifferentiableAt ℂ (cInv e s) 0 := hd.differentiableAt
    ((isOpen_recipImage hf).mem_nhds h0)
  have hF0 : DifferentiableAt ℂ (firstH e p s) (cInv e s 0) := by
    rw [cInv_zero hf]; exact hF.differentiableAt (ball_mem_nhds 0 one_pos)
  have h := (hF0.hasDerivAt.comp 0 hc0.hasDerivAt).add_const (c : ℂ)
  have h' : HasDerivAt (fun z => firstH e p s (cInv e s z) + c) _ 0 := h
  rw [h'.deriv, cInv_zero hf]

include hf hB in
theorem extMean_recip_ae (b : ℂ → ℝ) (hb0 : ∀ z, b z ≠ 0 → z ≠ 0 ∧ ‖z‖ ≤ δ) (c : ℝ) :
    (fun z => (e.extMean p s z⁻¹ + c) * b z) =
      fun z => b z * (firstH e p s (cInv e s z) + c).re := by
  funext z
  by_cases hz : b z = 0
  · rw [hz, mul_zero, zero_mul]
  obtain ⟨hz0, hzδ⟩ := hb0 z hz
  rw [extMean_inv_eq hf p (hB (mem_closedBall_zero_iff.2 hzδ)) hz0, Complex.add_re, re_firstH,
    Complex.ofReal_re, mul_comm]

include hf hδ0 hB hac hsupp hrad in
/-- **The field at the pushed cosine-mode test** (IG.tex (first)). -/
theorem apply_fixed_re (bP : LQGMetric.TestOn puncPlane) (hb : ∀ z, bP z = a z * z.re)
    {M : PlaneField} {n : ℤ} (hM : Represents M (e.outside s) (fun z => e.mean p s z + n * p.r)) :
    M (planeTest bP) =
      (deriv (firstH e p s) 0 * deriv (cInv e s) 0).re / 2 * ∫ z, a z * ‖z‖ ^ 2 := by
  have hbs : ∀ x, δ < ‖x‖ → bP x = 0 := fun x hx => by rw [hb, hsupp x hx, zero_mul]
  have hts := tsupport_invPush_subset hf hB bP hbs
  rw [hM (planeTest bP) (hts.trans (exterior_subset_outside hf))]
  have hpt : ∀ z, (e.mean p s z + n * p.r) * confPushTest invPlane bP z =
      (e.extMean p s z + (n * p.r : ℝ)) * confPushTest invPlane bP z := by
    intro z
    by_cases hz : confPushTest invPlane bP z = 0
    · rw [hz, mul_zero, mul_zero]
    · have hze : z ∈ e.exterior s := hts (subset_tsupport _ hz)
      rw [PlaneRay.mean, if_pos hze]
  simp_rw [show ∀ z, (e.mean p s z + n * p.r) * (planeTest bP) z =
    (e.extMean p s z + (n * p.r : ℝ)) * confPushTest invPlane bP z from hpt]
  rw [SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest]
  rw [extMean_recip_ae hf p hB bP (fun z hz => ⟨fun h => hz (by rw [hb, h]; simp),
    not_lt.1 fun h => hz (hbs z h)⟩)]
  simp_rw [hb]
  obtain ⟨hH, hd⟩ := hasDerivAt_firstH_cInv hf p (n * p.r)
  rw [← hd]
  exact integral_re_mul_re hδ0 (isOpen_recipImage hf) hH hB hac hsupp hrad

include hf hδ0 hB hac hsupp hrad in
/-- **The field at the pushed sine-mode test.** -/
theorem apply_fixed_im (bP : LQGMetric.TestOn puncPlane) (hb : ∀ z, bP z = a z * z.im)
    {M : PlaneField} {n : ℤ} (hM : Represents M (e.outside s) (fun z => e.mean p s z + n * p.r)) :
    M (planeTest bP) =
      -((deriv (firstH e p s) 0 * deriv (cInv e s) 0).im / 2) * ∫ z, a z * ‖z‖ ^ 2 := by
  have hbs : ∀ x, δ < ‖x‖ → bP x = 0 := fun x hx => by rw [hb, hsupp x hx, zero_mul]
  have hts := tsupport_invPush_subset hf hB bP hbs
  rw [hM (planeTest bP) (hts.trans (exterior_subset_outside hf))]
  have hpt : ∀ z, (e.mean p s z + n * p.r) * confPushTest invPlane bP z =
      (e.extMean p s z + (n * p.r : ℝ)) * confPushTest invPlane bP z := by
    intro z
    by_cases hz : confPushTest invPlane bP z = 0
    · rw [hz, mul_zero, mul_zero]
    · have hze : z ∈ e.exterior s := hts (subset_tsupport _ hz)
      rw [PlaneRay.mean, if_pos hze]
  simp_rw [show ∀ z, (e.mean p s z + n * p.r) * (planeTest bP) z =
    (e.extMean p s z + (n * p.r : ℝ)) * confPushTest invPlane bP z from hpt]
  rw [SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest]
  rw [extMean_recip_ae hf p hB bP (fun z hz => ⟨fun h => hz (by rw [hb, h]; simp),
    not_lt.1 fun h => hz (hbs z h)⟩)]
  simp_rw [hb]
  obtain ⟨hH, hd⟩ := hasDerivAt_firstH_cInv hf p (n * p.r)
  rw [← hd]
  exact integral_im_mul_re hδ0 (isOpen_recipImage hf) hH hB hac hsupp hrad

end Mode

section Mass

theorem integral_odd_radial {a : ℂ → ℝ} (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)
    (L : ℂ → ℝ) (hL : ∀ z, L (-z) = -L z) : ∫ z, a z * L z = 0 := by
  have hneg : ∀ z : ℂ, a (-z) = a z := fun z => by
    have := hrad (Circle.exp π) z
    rwa [Circle.coe_exp, Complex.exp_pi_mul_I, neg_one_mul] at this
  have h := integral_neg_eq_self (fun z => a z * L z) (volume : Measure ℂ)
  simp only [hneg, hL, mul_neg, integral_neg] at h
  linarith

theorem mass_planeTest_re {a : ℂ → ℝ} (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)
    (bP : LQGMetric.TestOn puncPlane) (hb : ∀ z, bP z = a z * z.re) : mass (planeTest bP) = 0 := by
  rw [mass_planeTest]; simp_rw [hb]
  exact integral_odd_radial hrad _ fun z => by simp

theorem mass_planeTest_im {a : ℂ → ℝ} (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)
    (bP : LQGMetric.TestOn puncPlane) (hb : ∀ z, bP z = a z * z.im) : mass (planeTest bP) = 0 := by
  rw [mass_planeTest]; simp_rw [hb]
  exact integral_odd_radial hrad _ fun z => by simp

end Mass

section Char

variable {p : Seed} {J : Measure (PlanePair p)} (hJ : PlanePrescription p J) {δ T : ℝ}
  (hδ0 : 0 ≤ δ) (hδ : δ < QuantumZipper.CA.Koebe.koebeCovConst * Real.exp (-T))
  {a : ℂ → ℝ} (hac : Continuous a) (hsupp : ∀ x, δ < ‖x‖ → a x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), a (c * y) = a y)

include hJ hδ0 hδ hac hsupp hrad in
/-- **The conditional characters of the cosine mode at all real frequencies.** -/
theorem condExp_char_mode_re (bP : LQGMetric.TestOn puncPlane) (hb : ∀ z, bP z = a z * z.re)
    (ξ : ℝ) {u : ℝ} (hu : u ≤ T) :
    J[fun x : PlanePair p => x.2.character (ξ • planeTest bP) | recFilt J p.ρ u] =ᵐ[J]
      fun x => charGaussian (ξ * ((deriv (firstH x.1 p u) 0 * deriv (cInv x.1 u) 0).re / 2 *
        ∫ z, a z * ‖z‖ ^ 2)) (greenCov (x.1.outside u) (ξ • planeTest bP) (ξ • planeTest bP)) := by
  obtain ⟨M, hM, -⟩ := exists_charMart J hJ
  have hm0 := mass_planeTest_re hrad bP hb
  have hres : resonant p.r (ξ • planeTest bP) := ⟨0, by
    simp only [mass, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, show ∫ z, (planeTest bP) z = mass (planeTest bP) from rfl, hm0]
    simp⟩
  classical
  let n : PlanePair p → ℤ := fun x => if h : ∃ n : ℤ, Represents (M u x) (x.1.outside u)
    (fun z => x.1.mean p u z + n * p.r) then h.choose else 0
  filter_upwards [(hM u).2.2.2 _ hres, (hM u).1, hJ.2.2.1] with x hx hxM he
  rw [hx, map_smul, smul_eq_mul]
  have hn : Represents (M u x) (x.1.outside u) (fun z => x.1.mean p u z + n x * p.r) := by
    simp only [n, dif_pos hxM.2]
    exact hxM.2.choose_spec
  rw [apply_fixed_re (reciprocalDisk_inv he u) p hδ0 (closedBall_subset_of_le he hδ hu) hac
    hsupp hrad bP hb hn]
  rfl

include hJ hδ0 hδ hac hsupp hrad in
/-- **The conditional characters of the sine mode at all real frequencies.** -/
theorem condExp_char_mode_im (bP : LQGMetric.TestOn puncPlane) (hb : ∀ z, bP z = a z * z.im)
    (ξ : ℝ) {u : ℝ} (hu : u ≤ T) :
    J[fun x : PlanePair p => x.2.character (ξ • planeTest bP) | recFilt J p.ρ u] =ᵐ[J]
      fun x => charGaussian (ξ * (-((deriv (firstH x.1 p u) 0 * deriv (cInv x.1 u) 0).im / 2) *
        ∫ z, a z * ‖z‖ ^ 2)) (greenCov (x.1.outside u) (ξ • planeTest bP) (ξ • planeTest bP)) := by
  obtain ⟨M, hM, -⟩ := exists_charMart J hJ
  have hm0 := mass_planeTest_im hrad bP hb
  have hres : resonant p.r (ξ • planeTest bP) := ⟨0, by
    simp only [mass, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, show ∫ z, (planeTest bP) z = mass (planeTest bP) from rfl, hm0]
    simp⟩
  classical
  let n : PlanePair p → ℤ := fun x => if h : ∃ n : ℤ, Represents (M u x) (x.1.outside u)
    (fun z => x.1.mean p u z + n * p.r) then h.choose else 0
  filter_upwards [(hM u).2.2.2 _ hres, (hM u).1, hJ.2.2.1] with x hx hxM he
  rw [hx, map_smul, smul_eq_mul]
  have hn : Represents (M u x) (x.1.outside u) (fun z => x.1.mean p u z + n x * p.r) := by
    simp only [n, dif_pos hxM.2]
    exact hxM.2.choose_spec
  rw [apply_fixed_im (reciprocalDisk_inv he u) p hδ0 (closedBall_subset_of_le he hδ hu) hac
    hsupp hrad bP hb hn]
  rfl

end Char

end IGBlueprint.Lib.N21_3
