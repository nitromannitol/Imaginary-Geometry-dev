import IGBlueprint.Lib.N21_3FinLead
import IGBlueprint.Lib.N22_1FinPathDef

/-!
# Node 22.1, uniqueness: the linear modes of a ray which is generated up to a time

The chain `modeLin_sub`, `planeVar_sub_lin` of node 21.3 for rays which are only generated up to a
time `T` (`geometricTo T`), and the mean of such a ray against a linear test (`mean_linTest`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N22_1Chg

open IGBlueprint IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N21_3Fin IGBlueprint.Lib.N22_1Fin
  QuantumZipper.CA.Koebe
open SupercriticalConformalCovariance (confPushTest)

variable {p : Seed} {e : PlaneRay} {T : ℝ}

theorem geo_recip (h : e.geometricTo T) {t : ℝ} (ht : t ≤ T) :
    reciprocalDisk (e.trace t) t (e.inv t) := (h.2.2.2 t ht).2.1.1

theorem geo_closed (h : e.geometricTo T) {t : ℝ} (ht : t ≤ T) : IsClosed (e.trace t) :=
  isClosed_trace e t h.1 (h.2.2.1.mono (Iic_subset_Iic.2 ht))

theorem geo_ball (h : e.geometricTo T) {R δ : ℝ} (hδ : δ < koebeCovConst * Real.exp (-R)) {t : ℝ}
    (ht : t ≤ T) (hR : t ≤ R) : closedBall (0 : ℂ) δ ⊆ recipChart (e.inv t) '' ball 0 1 :=
  closedBall_subset_recipImage_koebe (geo_recip h ht) (hδ.trans_le
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hR)) koebeCovConst_pos.le))

/-- The moving part of the linear modes. -/
theorem modeLin_sub' (h : e.geometricTo T) (hg : goodRay e) (a : ℂ → ℝ) (α β S : ℝ)
    {s t : ℝ} (hst : s ≤ t) (htT : t ≤ T) (f : WPField p.r) :
    modeLin p a α β t (e, f) - modeLin p a α β s (e, f) =
      leadL p α β S t e * ((∫ z, a z * ‖z‖ ^ 2) / 2) -
        leadL p α β S s e * ((∫ z, a z * ‖z‖ ^ 2) / 2) := by
  have ht := first_eq (geo_recip h htT) p
  have hs := first_eq (geo_recip h (hst.trans htT)) p
  have hk := kCoef_sub_eq_integral h hst htT
  have hl := lead_sub p S s t e
  set jt := deriv (firstH e p t) 0 * deriv (cInv e t) 0 with hjt
  set js := deriv (firstH e p s) 0 * deriv (cInv e s) 0 with hjs
  have e1 : lead p S t e - lead p S s e = Complex.I * (jt - js) := by
    rw [hl, mul_sub, ht, hs, hk]
    simp only [sg, rU_eq hg, rX_eq hg, cco, uco, Kco, PlaneRay.V]
    ring
  have h1 := congrArg Complex.re e1
  have h2 := congrArg Complex.im e1
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, zero_add] at h1 h2
  unfold modeLin modeRe modeIm leadL
  show α * (jt.re / 2 * _) + β * (-(jt.im / 2) * _) -
    (α * (js.re / 2 * _) + β * (-(js.im / 2) * _)) = _
  linear_combination -(α * (∫ z, a z * ‖z‖ ^ 2) / 2) * h2 - (β * (∫ z, a z * ‖z‖ ^ 2) / 2) * h1

/-- **The variance drop of the linear tests between two times.** -/
theorem planeVar_sub_lin' (h : e.geometricTo T) {R s t δ : ℝ} (hst : s ≤ t)
    (htT : t ≤ T) (htR : t ≤ R) (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst * Real.exp (-R)) {b : ℂ → ℝ}
    (hbc : Continuous b) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) {bRe bIm : LQGMetric.TestOn puncPlane}
    (hre : ∀ z, bRe z = b z * z.re) (him : ∀ z, bIm z = b z * z.im) (α β : ℝ) :
    planeVar e s (linTest bRe bIm α β) - planeVar e t (linTest bRe bIm α β) =
      ∫ v in s..t, (Real.exp v * (α * Real.cos (e.U v) - β * Real.sin (e.U v)) *
        ∫ z, b z * ‖z‖ ^ 2) ^ 2 := by
  set τ : ℝ≥0 := (t - s).toNNReal with hτ
  have hτt : s + (τ : ℝ) = t := by rw [hτ, Real.coe_toNNReal _ (sub_nonneg.2 hst)]; ring
  obtain ⟨hs, hgen, hW⟩ := flow_of_geometricTo h (s := s) (t := τ) (by rw [hτt]; exact htT)
  have hB : closedBall 0 δ ⊆ recipChart (e.inv (s + τ)) '' ball 0 1 :=
    geo_ball h hδ (by rw [hτt]; exact htT) (by rw [hτt]; exact htR)
  have hsub : ∀ {c : ℂ → ℝ} (f : LQGMetric.TestOn puncPlane), (∀ z, f z = b z * c z) →
      tsupport f ⊆ recipChart (e.inv (s + τ)) '' ball 0 1 := fun {c} f hf => by
    rw [show ⇑f = fun z => b z * c z from funext hf]; exact tsupport_mode_subset hsupp hB c
  have h := greenCov_sub_hadamard_test hs hgen hW (geo_closed h (hst.trans htT))
    (geo_closed h (by rw [hτt]; exact htT)) (linTest bRe bIm α β)
    (hsub _ (linTest_apply hre him α β))
  have hsh : ∫ v in s..t, (Real.exp v * (α * Real.cos (e.U v) - β * Real.sin (e.U v)) *
        ∫ z, b z * ‖z‖ ^ 2) ^ 2 = ∫ u in (0 : ℝ)..τ, (Real.exp (s + u) *
          (α * Real.cos (e.U (s + u)) - β * Real.sin (e.U (s + u))) *
            ∫ z, b z * ‖z‖ ^ 2) ^ 2 := by
    rw [intervalIntegral.integral_comp_add_left (fun v => (Real.exp v *
      (α * Real.cos (e.U v) - β * Real.sin (e.U v)) * ∫ z, b z * ‖z‖ ^ 2) ^ 2) s, add_zero, hτt]
  unfold planeVar
  rw [hsh, ← hτt, h]
  refine intervalIntegral.integral_congr fun (u : ℝ) hu => ?_
  rw [uIcc_of_le τ.coe_nonneg] at hu
  obtain ⟨hVo, hg, hgD, hg0, -⟩ := kernel_chart_recip hs hgen hδ0 hB hu
  have h0 : (0 : ℂ) ∈ recipChart (e.inv (s + τ)) '' ball 0 1 := hB (mem_closedBall_self hδ0)
  have hir : Integrable fun z => bRe z * hadK (e.inward s).W u
      (radialMap (e.inward s).W u.toNNReal (cInv e s z)) :=
    integrable_mul_kernel hVo hg hgD h0 hg0 (e.inward s).W u bRe (hsub _ hre)
  have hii : Integrable fun z => bIm z * hadK (e.inward s).W u
      (radialMap (e.inward s).W u.toNNReal (cInv e s z)) :=
    integrable_mul_kernel hVo hg hgD h0 hg0 (e.inward s).W u bIm (hsub _ him)
  have hk := kernel_modes_recip hs hgen hδ0 hB hbc hsupp hrad hu
  have e1 : (∫ z, linTest bRe bIm α β z * hadK (e.inward s).W u
      (radialMap (e.inward s).W u.toNNReal (cInv e s z))) =
      α * (∫ z, bRe z * hadK (e.inward s).W u
        (radialMap (e.inward s).W u.toNNReal (cInv e s z))) +
      β * ∫ z, bIm z * hadK (e.inward s).W u
        (radialMap (e.inward s).W u.toNNReal (cInv e s z)) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hir.const_mul _)
      (hii.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    show (α * bRe z + β * bIm z) * _ = _
    ring
  have er : (∫ z, bRe z * hadK (e.inward s).W u
      (radialMap (e.inward s).W u.toNNReal (cInv e s z))) =
      Real.exp (s + u) * Real.cos ((e.inward s).W u.toNNReal) * ∫ z, b z * ‖z‖ ^ 2 := by
    simp_rw [hre]; exact hk.1
  have ei : (∫ z, bIm z * hadK (e.inward s).W u
      (radialMap (e.inward s).W u.toNNReal (cInv e s z))) =
      Real.exp (s + u) * Real.sin ((e.inward s).W u.toNNReal) * ∫ z, b z * ‖z‖ ^ 2 := by
    simp_rw [him]; exact hk.2
  show (∫ z, linTest bRe bIm α β z * _) ^ 2 = _
  rw [e1, er, ei, (inward_trig e s _).1, (inward_trig e s _).2, Real.coe_toNNReal _ hu.1]
  ring

section Test

variable {R δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ < koebeCovConst * Real.exp (-R))
  {b : ℂ → ℝ} (hbc : Continuous b) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
  (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) {bRe bIm : LQGMetric.TestOn puncPlane}
  (hre : ∀ z, bRe z = b z * z.re) (him : ∀ z, bIm z = b z * z.im)
include hδ hsupp hre him

/-- The linear test lies off the trace. -/
theorem tsupport_lin_outside (h : e.geometricTo T) {t : ℝ} (ht : t ≤ T) (htR : t ≤ R) (α β : ℝ) :
    tsupport (planeTest (linTest bRe bIm α β)) ⊆ e.exterior t :=
  tsupport_invPush_subset (geo_recip h ht) (geo_ball h hδ ht htR) _ fun x hx => by
    rw [linTest_apply hre him, hsupp x hx, zero_mul]

theorem planeVar_smul (h : e.geometricTo T) {t : ℝ} (ht : t ≤ T) (htR : t ≤ R) (α β ξ : ℝ) :
    greenCov (e.outside t) ⇑(ξ • planeTest (linTest bRe bIm α β))
        ⇑(ξ • planeTest (linTest bRe bIm α β)) = ξ ^ 2 * planeVar e t (linTest bRe bIm α β) := by
  have hB := geo_ball h hδ ht htR
  refine greenCov_planeTest_smul (geo_recip h ht) (geo_closed h ht) (linTest bRe bIm α β) ?_ ξ
  rw [show ⇑(linTest bRe bIm α β) = fun z => b z * (α * z.re + β * z.im) from
    funext (linTest_apply hre him α β)]
  exact tsupport_mode_subset hsupp hB _

include hδ0 hbc hrad in
/-- **The mean of the ray against a linear test.** -/
theorem mean_linTest (h : e.geometricTo T) {t : ℝ} (ht : t ≤ T) (htR : t ≤ R) (α β ξ : ℝ)
    (f : WPField p.r) :
    ∫ z, e.mean p t z * (ξ • planeTest (linTest bRe bIm α β)) z = ξ * modeLin p b α β t (e, f) := by
  have hf := geo_recip h ht
  have hB := geo_ball h hδ ht htR
  have hts := tsupport_lin_outside hδ hsupp hre him h ht htR α β
  have hpt : ∀ z, e.mean p t z * (ξ • planeTest (linTest bRe bIm α β)) z =
      ξ * ((e.extMean p t z + (0 : ℝ)) * confPushTest invPlane (linTest bRe bIm α β) z) := by
    intro z
    show e.mean p t z * (ξ * confPushTest invPlane (linTest bRe bIm α β) z) = _
    by_cases hz : confPushTest invPlane (linTest bRe bIm α β) z = 0
    · rw [hz]; ring
    · have hze : z ∈ e.exterior t := hts (subset_tsupport _ hz)
      rw [PlaneRay.mean, ite_eq_left hze]; ring
  simp_rw [hpt]
  rw [integral_const_mul]
  congr 1
  rw [SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest]
  rw [extMean_recip_ae hf p hB (linTest bRe bIm α β) (fun z hz =>
    ⟨fun h => hz (by rw [linTest_apply hre him, h]; simp),
      not_lt.1 fun h => hz (by rw [linTest_apply hre him, hsupp z h, zero_mul])⟩)]
  obtain ⟨hH, hd⟩ := hasDerivAt_firstH_cInv hf p 0
  have hHo := isOpen_recipImage hf
  have hcont : ContinuousOn (fun z => (firstH e p t (cInv e t z) + (0 : ℝ)).re) (closedBall 0 δ) :=
    (Complex.continuous_re.comp_continuousOn hH.continuousOn).mono hB
  have hi : ∀ L : ℂ → ℝ, Continuous L →
      Integrable fun z => b z * L z * (firstH e p t (cInv e t z) + (0 : ℝ)).re := fun L hL =>
    (integrable_mul_of_continuousOn (a := fun z => b z * L z) hcont (hbc.mul hL)
      fun x hx => by rw [hsupp x hx, zero_mul]).congr
      (Eventually.of_forall fun z => mul_comm _ _)
  have h1 := integral_re_mul_re hδ0 hHo hH hB hbc hsupp hrad
  have h2 := integral_im_mul_re hδ0 hHo hH hB hbc hsupp hrad
  rw [hd] at h1 h2
  have e1 : ∀ z, linTest bRe bIm α β z * (firstH e p t (cInv e t z) + (0 : ℝ)).re =
      α * (b z * z.re * (firstH e p t (cInv e t z) + (0 : ℝ)).re) +
        β * (b z * z.im * (firstH e p t (cInv e t z) + (0 : ℝ)).re) := fun z => by
    rw [linTest_apply hre him]; ring
  simp_rw [e1]
  rw [integral_add ((hi _ Complex.continuous_re).const_mul _)
    ((hi _ Complex.continuous_im).const_mul _), integral_const_mul, integral_const_mul, h1, h2]
  rfl

end Test

end IGBlueprint.Lib.N22_1Chg
