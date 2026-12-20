import IGBlueprint.Lib.N21_3Green2Cov

set_option autoImplicit false
noncomputable section

open Complex Set Filter Metric MeasureTheory TopologicalSpace Function
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open QuantumZipper (H zeroGFFTestCov)
open scoped ComplexConjugate NNReal RealInnerProductSpace

/-! # Node 21.3: the plane kernel is a quadratic form on reciprocal tests

For a reciprocal test `h` (supported in the reciprocal image of the disc at time `s`) the plane
kernel `planeVar e s h = G_s(h̃, h̃)` of the pushed test is `‖v_h‖²` for a vector `v_h` depending
linearly on `h` (the Riesz vector of the test pushed to the punctured disc). Hence, with the
polarised cross term `planeCross e s f g = (G_s(f+g) − G_s(f−g))/4`,

  `G_s(a f + b g) = a² G_s(f) + 2ab planeCross(f, g) + b² G_s(g)`   (`planeVar_lin`).

With the two-point Hadamard formula (`greenCov_sub_hadamard_test`) the cross term moves by
`∫₀ᵗ P_u(f) P_u(g) du` (`planeCross_sub`), and for a radial `g` of mass `1`, `P_u(g) = 1`
(`kernel_center_recip`), so for the cosine and sine modes the cross rate is
`e^{s+u} cos W_u ∫ b|z|²` and `e^{s+u} sin W_u ∫ b|z|²` (`planeCross_mode_sub_re`/`_im`). -/

namespace IGBlueprint.Lib.N21_3

open IGBlueprint InteractingSLE

theorem coe_confPushTest_add {φ : ℂ → ℂ} {U V : Opens ℂ} (hφ : IsConformalBijection φ U V)
    (g h : LQGMetric.TestOn U) :
    ⇑(confPushTest hφ (g + h)) = ⇑(confPushTest hφ g) + ⇑(confPushTest hφ h) := by
  funext y
  show (V : Set ℂ).indicator
      (fun y => ‖deriv (invFunOn φ (U : Set ℂ)) y‖ ^ 2 * (g + h) (invFunOn φ (U : Set ℂ) y)) y =
    (V : Set ℂ).indicator
      (fun y => ‖deriv (invFunOn φ (U : Set ℂ)) y‖ ^ 2 * g (invFunOn φ (U : Set ℂ) y)) y +
    (V : Set ℂ).indicator
      (fun y => ‖deriv (invFunOn φ (U : Set ℂ)) y‖ ^ 2 * h (invFunOn φ (U : Set ℂ) y)) y
  by_cases hy : y ∈ (V : Set ℂ)
  · rw [indicator_of_mem hy, indicator_of_mem hy, indicator_of_mem hy]
    show _ * (g _ + h _) = _
    ring
  · rw [indicator_of_notMem hy, indicator_of_notMem hy, indicator_of_notMem hy, add_zero]

/-- The push to the plane is linear. -/
theorem planeTest_lin (f g : LQGMetric.TestOn puncPlane) (a b : ℝ) :
    planeTest (a • f + b • g) = a • planeTest f + b • planeTest g := by
  ext z
  have h1 := congrFun (coe_confPushTest_add invPlane (a • f) (b • g)) z
  have h2 := congrFun (coe_confPushTest_smul invPlane a f) z
  have h3 := congrFun (coe_confPushTest_smul invPlane b g) z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
  show (confPushTest invPlane (a • f + b • g)) z =
    a * (confPushTest invPlane f) z + b * (confPushTest invPlane g) z
  rw [h1, h2, h3]

/-- The plane kernel of a reciprocal test at time `s`. -/
def planeVar (e : PlaneRay) (s : ℝ) (h : LQGMetric.TestOn puncPlane) : ℝ :=
  greenCov (e.outside s) (planeTest h) (planeTest h)

/-- The polarised cross term of the plane kernel. -/
def planeCross (e : PlaneRay) (s : ℝ) (f g : LQGMetric.TestOn puncPlane) : ℝ :=
  (planeVar e s (f + g) - planeVar e s (f - g)) / 4

theorem tsupport_lin_subset {f g : LQGMetric.TestOn puncPlane} {R : Set ℂ}
    (hfs : tsupport f ⊆ R) (hgs : tsupport g ⊆ R) (a b : ℝ) : tsupport ⇑(a • f + b • g) ⊆ R := by
  change tsupport ((a • ⇑f) + (b • ⇑g) : ℂ → ℝ) ⊆ R
  exact (tsupport_add (a • ⇑f) (b • ⇑g)).trans
    (union_subset ((tsupport_smul_subset_right (fun _ => a) ⇑f).trans hfs)
      ((tsupport_smul_subset_right (fun _ => b) ⇑g).trans hgs))

section Quad

variable {e : PlaneRay} {s : ℝ} (hf : reciprocalDisk (e.trace s) s (e.inv s))
  (hKs : IsClosed (e.trace s))
include hf hKs

/-- **The plane kernel is quadratic on reciprocal tests.** -/
theorem planeVar_lin (f g : LQGMetric.TestOn puncPlane)
    (hfs : tsupport f ⊆ recipChart (e.inv s) '' ball 0 1)
    (hgs : tsupport g ⊆ recipChart (e.inv s) '' ball 0 1) (a b : ℝ) :
    planeVar e s (a • f + b • g) =
      a ^ 2 * planeVar e s f + 2 * a * b * planeCross e s f g + b ^ 2 * planeVar e s g := by
  set R := recipChart (e.inv s) '' ball 0 1 with hR
  have hRo : IsOpen R := isOpen_recipImage hf
  let Ps : Opens ℂ := ⟨R \ {0}, hRo.sdiff isClosed_singleton⟩
  have hPsP : (Ps : Set ℂ) ⊆ puncPlane := fun z hz => hz.2
  let Ds : Opens ℂ := ⟨ball 0 1 \ {0}, isOpen_ball.sdiff isClosed_singleton⟩
  have hDb : Bornology.IsBounded (Ds : Set ℂ) := isBounded_ball.subset sdiff_subset
  have hadm := LQGMetric.zbAdmissible_of_isBounded hDb
  have cIs : IsConformalBijection (cInv e s) Ps Ds :=
    confBij_restrict (isConformalBijection_cInv hf) sdiff_subset (image_cInv_diff hf subset_rfl)
  have iVs : IsConformalBijection (fun z : ℂ => z⁻¹) Ps
      (planePart (unboundedComp (e.trace s)) hf.1.1.2.1.1) :=
    confBij_restrict invPlane hPsP (image_inv_recip hf)
  have hsub : ∀ h : LQGMetric.TestOn puncPlane, tsupport h ⊆ R → tsupport h ⊆ Ps :=
    fun h hh x hx => ⟨hh hx, h.tsupport_subset hx⟩
  let res : ∀ h : LQGMetric.TestOn puncPlane, tsupport h ⊆ R → LQGMetric.TestOn Ps :=
    fun h hh => ⟨⇑h, h.contDiff, h.hasCompactSupport, hsub h hh⟩
  let v := fun (h : LQGMetric.TestOn puncPlane) (hh : tsupport h ⊆ R) =>
    LQGMetric.zbRiesz Ds (confPushTest cIs (res h hh))
  have hQ : ∀ h hh, planeVar e s h = ⟪v h hh, v h hh⟫ := by
    intro h hh
    have pS : ⇑(planeTest h) = ⇑(confPushTest iVs (res h hh)) :=
      (coe_confPushTest_restrict invPlane iVs hPsP h (res h hh) rfl).symm
    have hch : greenCov (e.outside s) (confPushTest iVs (res h hh)) (confPushTest iVs (res h hh)) =
        zeroGFFTestCov Ds (confPushTest cIs (res h hh)) (confPushTest cIs (res h hh)) :=
      (greenCov_outside_eq e s hKs hf.1.1.2.1.1
        (fun z hz => (confPushTest iVs (res h hh)).zero_on_compl hz)).trans
        ((SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal iVs _ _).trans
        (SupercriticalConformalCovariance.ZBConformal.zeroGFFTestCov_conformal cIs _ _).symm)
    unfold planeVar
    rw [pS, hch, LQGMetric.zeroGFFTestCov_eq_inner hadm]
  have hlin : ∀ (c d : ℝ), v (c • f + d • g) (tsupport_lin_subset hfs hgs c d) =
      c • v f hfs + d • v g hgs := by
    intro c d
    have hpush : confPushTest cIs (res (c • f + d • g) (tsupport_lin_subset hfs hgs c d)) =
        c • confPushTest cIs (res f hfs) + d • confPushTest cIs (res g hgs) := by
      have hr : res (c • f + d • g) (tsupport_lin_subset hfs hgs c d) =
          c • res f hfs + d • res g hgs := by
        ext z; rfl
      rw [hr]
      ext y
      have h1 := congrFun (coe_confPushTest_add cIs (c • res f hfs) (d • res g hgs)) y
      have h2 := congrFun (coe_confPushTest_smul cIs c (res f hfs)) y
      have h3 := congrFun (coe_confPushTest_smul cIs d (res g hgs)) y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3
      show _ = c * _ + d * _
      rw [h1, h2, h3]
    show LQGMetric.zbRiesz Ds _ = _
    rw [hpush, zbRiesz_addV hadm, zbRiesz_smulV hadm, zbRiesz_smulV hadm]
  have hQlin : ∀ c d : ℝ, planeVar e s (c • f + d • g) =
      ⟪c • v f hfs + d • v g hgs, c • v f hfs + d • v g hgs⟫ := fun c d => by
    rw [hQ _ (tsupport_lin_subset hfs hgs c d), hlin]
  have e1 : f + g = (1 : ℝ) • f + (1 : ℝ) • g := by rw [one_smul, one_smul]
  have e2 : f - g = (1 : ℝ) • f + (-1 : ℝ) • g := by rw [one_smul, neg_one_smul, sub_eq_add_neg]
  unfold planeCross
  rw [e1, e2, hQlin, hQlin, hQlin, hQ f hfs, hQ g hgs]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (v f hfs) (v g hgs)]
  ring

end Quad

section Cross

variable {e : PlaneRay} {s : ℝ} {t : ℝ≥0} {δ : ℝ}

/-- **The chart of the kernel in the reciprocal coordinate**: `G = g_u ∘ c_s` is holomorphic on the
reciprocal image at `s + t`, maps it into the disc, fixes `0` and has derivative `e^{s+u}` there. -/
theorem kernel_chart_recip (hs : e.atTip s)
    (hgen : ∀ u : ℝ≥0, u ≤ t → e.atTip (s + u) ∧ e.step s u) (hδ : 0 ≤ δ)
    (hB : closedBall 0 δ ⊆ recipChart (e.inv (s + t)) '' ball 0 1) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) t) :
    IsOpen (recipChart (e.inv (s + t)) '' ball 0 1) ∧
    DifferentiableOn ℂ (radialMap (e.inward s).W u.toNNReal ∘ cInv e s)
      (recipChart (e.inv (s + t)) '' ball 0 1) ∧
    MapsTo (radialMap (e.inward s).W u.toNNReal ∘ cInv e s)
      (recipChart (e.inv (s + t)) '' ball 0 1) D ∧
    (radialMap (e.inward s).W u.toNNReal ∘ cInv e s) 0 = 0 ∧
    deriv (radialMap (e.inward s).W u.toNNReal ∘ cInv e s) 0 = (Real.exp (s + u) : ℂ) := by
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
  exact ⟨hVo, hg, hgD, hg0, hgd⟩

/-- The kernel of a reciprocal chart is the real part of a holomorphic function. -/
theorem differentiableOn_kernel {G : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hg : DifferentiableOn ℂ G V) (hgD : MapsTo G V D) (h0 : (0 : ℂ) ∈ V) (hg0 : G 0 = 0)
    (W : Angle) (u : ℝ) :
    DifferentiableOn ℂ (fun w => radQ (G w * cis (-W u.toNNReal))) V :=
  (kernel_props hV hg hgD (norm_cis _) h0 hg0).1

/-- A test supported in the chart domain is integrable against the kernel. -/
theorem integrable_mul_kernel {G : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hg : DifferentiableOn ℂ G V) (hgD : MapsTo G V D) (h0 : (0 : ℂ) ∈ V) (hg0 : G 0 = 0)
    (W : Angle) (u : ℝ) (h : LQGMetric.TestOn puncPlane) (hh : tsupport h ⊆ V) :
    Integrable fun z => h z * hadK W u (G z) := by
  have hK : ContinuousOn (fun z => hadK W u (G z)) V :=
    Complex.continuous_re.comp_continuousOn
      (differentiableOn_kernel hV hg hgD h0 hg0 W u).continuousOn
  have hon : IntegrableOn (fun z => h z * hadK W u (G z)) (tsupport h) :=
    (h.continuous.continuousOn.mul (hK.mono hh)).integrableOn_compact h.hasCompactSupport
  refine hon.integrable_of_forall_notMem_eq_zero fun z hz => ?_
  rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

/-- **The kernel against a radial test** is the mass: the kernel is harmonic with value `1` at
the centre. -/
theorem integral_radial_mul_kernel {G : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hg : DifferentiableOn ℂ G V) (hgD : MapsTo G V D) (hg0 : G 0 = 0) (hδ : 0 ≤ δ)
    (hB : closedBall 0 δ ⊆ V) (W : Angle) (u : ℝ) {ψ : ℂ → ℝ} (hψc : Continuous ψ)
    (hsupp : ∀ x, δ < ‖x‖ → ψ x = 0) (hrad : ∀ (c : Circle) (y : ℂ), ψ (c * y) = ψ y) :
    ∫ z, ψ z * hadK W u (G z) = ∫ z, ψ z := by
  have h0 : (0 : ℂ) ∈ V := hB (mem_closedBall_self hδ)
  have hh := harmonicOnNhd_re_of_differentiableOn hV (differentiableOn_kernel hV hg hgD h0 hg0 W u)
  have hmv := integral_mul_radial hV hh (z := 0) hB hψc
    (fun x hx => hsupp x (by rwa [sub_zero] at hx))
    (fun c y => by simp only [zero_add]; exact hrad c y)
  have hK0 : (radQ (G 0 * cis (-W u.toNNReal))).re = 1 := by
    rw [hg0, zero_mul]; simp [radQ]
  simp only [hK0, one_mul] at hmv
  rw [← hmv]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  show ψ z * (radQ (G z * cis (-W u.toNNReal))).re = (radQ (G z * cis (-W u.toNNReal))).re * ψ z
  ring

end Cross

section Rate

variable {e : PlaneRay} {s : ℝ} {t : ℝ≥0} {δ : ℝ} (hs : e.atTip s)
  (hgen : ∀ u : ℝ≥0, u ≤ t → e.atTip (s + u) ∧ e.step s u)
  (hW : ContinuousOn (fun r : ℝ => (e.inward s).W r.toNNReal) (Icc 0 (t : ℝ)))
  (hKs : IsClosed (e.trace s)) (hKt : IsClosed (e.trace (s + t))) (hδ : 0 ≤ δ)
  (hB : closedBall 0 δ ⊆ recipChart (e.inv (s + t)) '' ball 0 1)
include hs hgen hW hKs hKt hδ hB

/-- **The cross rate** (polarised two-point Hadamard formula):
`C_s(f, g) − C_{s+t}(f, g) = ∫₀ᵗ P_u(f) P_u(g) du`, read through continuous profiles `A`, `B` of
`P_u(f)`, `P_u(g)`. -/
theorem planeCross_sub (f g : LQGMetric.TestOn puncPlane)
    (hfs : tsupport f ⊆ recipChart (e.inv (s + t)) '' ball 0 1)
    (hgs : tsupport g ⊆ recipChart (e.inv (s + t)) '' ball 0 1) {A B : ℝ → ℝ}
    (hA : ∀ u ∈ Icc (0 : ℝ) t, ∫ z, f z *
      hadK (e.inward s).W u (radialMap (e.inward s).W u.toNNReal (cInv e s z)) = A u)
    (hB' : ∀ u ∈ Icc (0 : ℝ) t, ∫ z, g z *
      hadK (e.inward s).W u (radialMap (e.inward s).W u.toNNReal (cInv e s z)) = B u)
    (hAc : ContinuousOn A (Icc 0 (t : ℝ))) (hBc : ContinuousOn B (Icc 0 (t : ℝ))) :
    planeCross e s f g - planeCross e (s + t) f g = ∫ u in (0 : ℝ)..t, A u * B u := by
  set R := recipChart (e.inv (s + t)) '' ball 0 1 with hR
  have hsp : tsupport ⇑(f + g) ⊆ R := by
    change tsupport (⇑f + ⇑g : ℂ → ℝ) ⊆ R
    exact (tsupport_add _ _).trans (union_subset hfs hgs)
  have hsm : tsupport ⇑(f - g) ⊆ R := by
    change tsupport (⇑f - ⇑g : ℂ → ℝ) ⊆ R
    exact (tsupport_sub _ _).trans (union_subset hfs hgs)
  have h1 := greenCov_sub_hadamard_test hs hgen hW hKs hKt (f + g) hsp
  have h2 := greenCov_sub_hadamard_test hs hgen hW hKs hKt (f - g) hsm
  have hP : ∀ u ∈ Icc (0 : ℝ) t,
      (∫ z, (f + g) z * hadK (e.inward s).W u
        (radialMap (e.inward s).W u.toNNReal (cInv e s z))) = A u + B u ∧
      (∫ z, (f - g) z * hadK (e.inward s).W u
        (radialMap (e.inward s).W u.toNNReal (cInv e s z))) = A u - B u := by
    intro u hu
    obtain ⟨hVo, hg, hgD, hg0, -⟩ := kernel_chart_recip hs hgen hδ hB hu
    have h0 : (0 : ℂ) ∈ R := hB (mem_closedBall_self hδ)
    have hif : Integrable fun z => f z * hadK (e.inward s).W u
        (radialMap (e.inward s).W u.toNNReal (cInv e s z)) :=
      integrable_mul_kernel hVo hg hgD h0 hg0 (e.inward s).W u f hfs
    have hig : Integrable fun z => g z * hadK (e.inward s).W u
        (radialMap (e.inward s).W u.toNNReal (cInv e s z)) :=
      integrable_mul_kernel hVo hg hgD h0 hg0 (e.inward s).W u g hgs
    constructor
    · rw [← hA u hu, ← hB' u hu, ← integral_add hif hig]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show (f z + g z) * _ = f z * _ + g z * _
      ring
    · rw [← hA u hu, ← hB' u hu, ← integral_sub hif hig]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show (f z - g z) * _ = f z * _ - g z * _
      ring
  have hI : ∀ {F₁ F₂ : ℝ → ℝ}, (∀ u ∈ Icc (0 : ℝ) t, F₁ u = F₂ u) →
      ∫ u in (0 : ℝ)..t, F₁ u = ∫ u in (0 : ℝ)..t, F₂ u := fun h =>
    intervalIntegral.integral_congr fun u hu => by
      rw [uIcc_of_le t.coe_nonneg] at hu; exact h u hu
  have c1 := hI (F₁ := fun u => (∫ z, (f + g) z * hadK (e.inward s).W u
      (radialMap (e.inward s).W u.toNNReal (cInv e s z))) ^ 2)
    (F₂ := fun u => (A u + B u) ^ 2) fun u hu => by
    show (∫ z, (f + g) z * _) ^ 2 = _
    rw [(hP u hu).1]
  have c2 := hI (F₁ := fun u => (∫ z, (f - g) z * hadK (e.inward s).W u
      (radialMap (e.inward s).W u.toNNReal (cInv e s z))) ^ 2)
    (F₂ := fun u => (A u - B u) ^ 2) fun u hu => by
    show (∫ z, (f - g) z * _) ^ 2 = _
    rw [(hP u hu).2]
  have hiP : IntervalIntegrable (fun u => (A u + B u) ^ 2) volume 0 (t : ℝ) :=
    ((hAc.add hBc).pow 2).intervalIntegrable_of_Icc t.coe_nonneg
  have hiM : IntervalIntegrable (fun u => (A u - B u) ^ 2) volume 0 (t : ℝ) :=
    ((hAc.sub hBc).pow 2).intervalIntegrable_of_Icc t.coe_nonneg
  have hsplit : planeCross e s f g - planeCross e (s + t) f g =
      ((planeVar e s (f + g) - planeVar e (s + t) (f + g)) -
        (planeVar e s (f - g) - planeVar e (s + t) (f - g))) / 4 := by
    unfold planeCross; ring
  rw [hsplit]
  unfold planeVar
  rw [h1, h2, c1, c2, ← intervalIntegral.integral_sub hiP hiM, ← intervalIntegral.integral_div]
  refine intervalIntegral.integral_congr fun u _ => ?_
  show ((A u + B u) ^ 2 - (A u - B u) ^ 2) / 4 = A u * B u
  ring

/-- **The cross rate of the cosine mode with a radial test of mass `m`.** -/
theorem planeCross_mode_sub_re {b ψ : ℂ → ℝ} (hbc : Continuous b) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) (hψc : Continuous ψ)
    (hψs : ∀ x, δ < ‖x‖ → ψ x = 0) (hψr : ∀ (c : Circle) (y : ℂ), ψ (c * y) = ψ y)
    (f g : LQGMetric.TestOn puncPlane) (hf : ∀ z, f z = b z * z.re) (hg : ∀ z, g z = ψ z) :
    planeCross e s f g - planeCross e (s + t) f g =
      ∫ u in (0 : ℝ)..t, Real.exp (s + u) * Real.cos ((e.inward s).W u.toNNReal) *
        (∫ z, b z * ‖z‖ ^ 2) * ∫ z, ψ z := by
  have hfs : tsupport f ⊆ recipChart (e.inv (s + t)) '' ball 0 1 := by
    rw [show ⇑f = fun z => b z * z.re from funext hf]; exact tsupport_mode_subset hsupp hB _
  have hgs : tsupport g ⊆ recipChart (e.inv (s + t)) '' ball 0 1 := by
    rw [show ⇑g = ψ from funext hg]
    exact (tsupport_subset_closedBall (z := 0)
      fun x hx => hψs x (by rwa [sub_zero] at hx)).trans hB
  have hcos : ContinuousOn (fun u : ℝ => Real.cos ((e.inward s).W u.toNNReal)) (Icc 0 (t : ℝ)) :=
    Real.continuous_cos.comp_continuousOn hW
  refine planeCross_sub hs hgen hW hKs hKt hδ hB f g hfs hgs
    (A := fun u => Real.exp (s + u) * Real.cos ((e.inward s).W u.toNNReal) * ∫ z, b z * ‖z‖ ^ 2)
    (B := fun _ => ∫ z, ψ z) (fun u hu => ?_) (fun u hu => ?_) ?_ continuousOn_const
  · simp_rw [hf]
    exact (kernel_modes_recip hs hgen hδ hB hbc hsupp hrad hu).1
  · obtain ⟨hVo, hg', hgD, hg0, -⟩ := kernel_chart_recip hs hgen hδ hB hu
    simp_rw [hg]
    exact integral_radial_mul_kernel hVo hg' hgD hg0 hδ hB _ u hψc hψs hψr
  · exact ((Real.continuous_exp.comp (continuous_const.add continuous_id)).continuousOn.mul
      hcos).mul continuousOn_const

/-- **The cross rate of the sine mode with a radial test of mass `m`.** -/
theorem planeCross_mode_sub_im {b ψ : ℂ → ℝ} (hbc : Continuous b) (hsupp : ∀ x, δ < ‖x‖ → b x = 0)
    (hrad : ∀ (c : Circle) (y : ℂ), b (c * y) = b y) (hψc : Continuous ψ)
    (hψs : ∀ x, δ < ‖x‖ → ψ x = 0) (hψr : ∀ (c : Circle) (y : ℂ), ψ (c * y) = ψ y)
    (f g : LQGMetric.TestOn puncPlane) (hf : ∀ z, f z = b z * z.im) (hg : ∀ z, g z = ψ z) :
    planeCross e s f g - planeCross e (s + t) f g =
      ∫ u in (0 : ℝ)..t, Real.exp (s + u) * Real.sin ((e.inward s).W u.toNNReal) *
        (∫ z, b z * ‖z‖ ^ 2) * ∫ z, ψ z := by
  have hfs : tsupport f ⊆ recipChart (e.inv (s + t)) '' ball 0 1 := by
    rw [show ⇑f = fun z => b z * z.im from funext hf]; exact tsupport_mode_subset hsupp hB _
  have hgs : tsupport g ⊆ recipChart (e.inv (s + t)) '' ball 0 1 := by
    rw [show ⇑g = ψ from funext hg]
    exact (tsupport_subset_closedBall (z := 0)
      fun x hx => hψs x (by rwa [sub_zero] at hx)).trans hB
  have hsin : ContinuousOn (fun u : ℝ => Real.sin ((e.inward s).W u.toNNReal)) (Icc 0 (t : ℝ)) :=
    Real.continuous_sin.comp_continuousOn hW
  refine planeCross_sub hs hgen hW hKs hKt hδ hB f g hfs hgs
    (A := fun u => Real.exp (s + u) * Real.sin ((e.inward s).W u.toNNReal) * ∫ z, b z * ‖z‖ ^ 2)
    (B := fun _ => ∫ z, ψ z) (fun u hu => ?_) (fun u hu => ?_) ?_ continuousOn_const
  · simp_rw [hf]
    exact (kernel_modes_recip hs hgen hδ hB hbc hsupp hrad hu).2
  · obtain ⟨hVo, hg', hgD, hg0, -⟩ := kernel_chart_recip hs hgen hδ hB hu
    simp_rw [hg]
    exact integral_radial_mul_kernel hVo hg' hgD hg0 hδ hB _ u hψc hψs hψr
  · exact ((Real.continuous_exp.comp (continuous_const.add continuous_id)).continuousOn.mul
      hsin).mul continuousOn_const

end Rate

end IGBlueprint.Lib.N21_3
