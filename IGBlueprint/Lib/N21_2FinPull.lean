import IGBlueprint.Lib.N21_2FinExtRead
import IGBlueprint.Lib.N21_2FinMod
import IGBlueprint.Lib.N29_2ChartInverse
import IGBlueprint.Lib.N29_2TestEvaluation
import IGBlueprint.Lib.N29_1JacobianBranch
import IGBlueprint.Lib.N4_7

/-! # Node 21.2: conformal pullbacks of fields and the exterior logarithms after a step

As in `N21_2FinExtRead`, these facts are proved in the library only above the statement of node
21.2. `pullAdd_formula_with_testValues` is the change of variables for `pullAdd`,
`measurable_pullAdd_chartFamily` its joint measurability, and `extLogs_step` the relation between
the exterior logarithms at `s` and at `s + T`. -/

set_option autoImplicit false
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N21_3
/-! ### A conformal chart moves constant shifts of the field through `pullAdd` -/

section Chart

variable {U V : Window} {f : ℂ → ℂ}

/-- The change of variables for a conformal pullback, including pointwise evaluation of the
pushed test. -/
theorem pullAdd_formula_with_testValues (hd : DifferentiableOn ℂ f (points V))
    (hi : InjOn f (points V))
    (hU : MapsTo f (points V) (points U)) :
    ∃ P : Test V → Test U,
      (∀ φ y, P φ y = (f '' points V).indicator (fun z =>
        ‖deriv (Function.invFunOn f (points V)) z‖ ^ 2 * φ (Function.invFunOn f (points V) z)) y) ∧
      (∀ φ, mass (P φ) = mass φ) ∧
      ∀ g : ℂ → ℝ, ContinuousOn g (points V) → ∀ (h : Fld U) (φ : Test V),
        pullAdd V f g h φ = h (P φ) + ∫ z, g z * φ z := by
  have hd0 : ∀ z ∈ points V, deriv f z ≠ 0 := fun z hz =>
    QuantumZipper.CA.Koebe.deriv_ne_zero_of_injOn V.isOpen hd hi hz
  set Wo : Window := ⟨f '' points V, SmallGammaGeodesics.CC.isOpen_image_conf V.isOpen hd hi⟩
  have hbij : SupercriticalConformalCovariance.IsConformalBijection f V Wo :=
    ⟨hd, hi.bijOn_image⟩
  have hWo : Wo ≤ U := by
    rintro _ ⟨z, hz, rfl⟩
    exact hU hz
  set P : Test V → Test U := fun φ =>
    asTest U (SupercriticalConformalCovariance.confPushTest hbij φ)
  have hval : ∀ φ y, P φ y = SupercriticalConformalCovariance.confPushTest hbij φ y :=
    fun φ y => N4_7.asTest_apply hWo _ y
  have hinv : ∀ z ∈ points V, Function.invFunOn f (points V) (f z) = z :=
    fun z hz => hi.leftInvOn_invFunOn hz
  have hderiv : ∀ z ∈ points V,
      deriv (Function.invFunOn f (points V)) (f z) = (deriv f z)⁻¹ := by
    intro z hz
    have h := SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen hd hi hinv ⟨z, hz, rfl⟩
    rw [hinv z hz] at h
    exact h.deriv
  have hP2 : ∀ φ : Test V, ∀ z ∈ points V, P φ (f z) * ‖deriv f z‖ ^ 2 = φ z := by
    intro φ z hz
    rw [hval]
    change (Wo : Set ℂ).indicator (fun y => ‖deriv (Function.invFunOn f (points V)) y‖ ^ 2 *
      φ (Function.invFunOn f (points V) y)) (f z) * _ = _
    rw [indicator_of_mem (show f z ∈ (Wo : Set ℂ) from ⟨z, hz, rfl⟩), hderiv z hz, hinv z hz,
      norm_inv]
    have hn : ‖deriv f z‖ ≠ 0 := norm_ne_zero_iff.2 (hd0 z hz)
    field_simp
  have hP1 : ∀ φ : Test V, tsupport (P φ : ℂ → ℝ) ⊆ f '' points V := by
    intro φ
    have he : (P φ : ℂ → ℝ) = SupercriticalConformalCovariance.confPushTest hbij φ :=
      funext (hval φ)
    rw [he]
    exact (SupercriticalConformalCovariance.confPushTest hbij φ).tsupport_subset
  refine ⟨P, hval, fun φ => ?_, fun g hg h φ => ?_⟩
  · have h1 := SupercriticalConformalCovariance.ZBConformal.integral_mul_confPushTest hbij φ
      (fun _ => 1)
    simp only [one_mul] at h1
    rw [mass, mass, ← h1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => hval φ y)
  have hspec : PullAdd f g h (pullAdd V f g h) := by
    refine Classical.epsilon_spec (p := PullAdd f g h)
      ⟨SupercriticalConformalCovariance.ZBConformal.distPullback hbij (restrictField Wo h) +
        Distribution.ofFun V g volume ⊤, fun φ => ⟨P φ, hP1 φ, hP2 φ, ?_⟩⟩
    show SupercriticalConformalCovariance.ZBConformal.distPullback hbij (restrictField Wo h) φ +
      Distribution.ofFun V g volume ⊤ φ = _
    rw [SupercriticalConformalCovariance.ZBConformal.distPullback_apply,
      N4_7.restrictField_apply hWo,
      Distribution.ofFun_apply (hg.locallyIntegrableOn V.isOpen.measurableSet)]
    congr 1
    congr 1
    funext z
    rw [smul_eq_mul, mul_comm]
  obtain ⟨ψ, hψs, hψ, hkφ⟩ := hspec φ
  have hψe : ψ = P φ := by
    ext y
    by_cases hy : y ∈ f '' points V
    · obtain ⟨z, hz, rfl⟩ := hy
      have hn : ‖deriv f z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 (hd0 z hz))
      exact mul_right_cancel₀ hn ((hψ z hz).trans (hP2 φ z hz).symm)
    · rw [image_eq_zero_of_notMem_tsupport (fun h' => hy (hψs h')),
        image_eq_zero_of_notMem_tsupport (fun h' => hy (hP1 φ h'))]
  rw [hkφ, hψe]

/-- For an injective holomorphic `f : V → U`, `pullAdd V f g h φ = h (P φ) + ∫ g φ` with a test
`P φ` (the conformal push onto `f V`) independent of `h` and `g`, of the same mass as `φ`. -/
theorem pullAdd_formula (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hU : MapsTo f (points V) (points U)) :
    ∃ P : Test V → Test U, (∀ φ, mass (P φ) = mass φ) ∧
      ∀ g : ℂ → ℝ, ContinuousOn g (points V) → ∀ (h : Fld U) (φ : Test V),
        pullAdd V f g h φ = h (P φ) + ∫ z, g z * φ z := by
  obtain ⟨P, -, hmass, hformula⟩ := pullAdd_formula_with_testValues hd hi hU
  exact ⟨P, hmass, hformula⟩

/-- **Shifting the field by `c` and the added function by `-c'` shifts the pullback by
`c - c'`.** Only the values of the added functions on `V` matter. -/
theorem pullAdd_shift (hd : DifferentiableOn ℂ f (points V)) (hi : InjOn f (points V))
    (hU : MapsTo f (points V) (points U)) {g g' : ℂ → ℝ} (hg : ContinuousOn g (points V))
    (c c' : ℝ) (hg' : EqOn g' (fun z => g z - c') (points V)) (h : Fld U) :
    pullAdd V f g' (shift h c) = shift (pullAdd V f g h) (c - c') := by
  obtain ⟨P, hm, hP⟩ := pullAdd_formula hd hi hU
  have hgc : ContinuousOn g' (points V) := (hg.sub continuousOn_const).congr hg'
  refine fld_ext fun φ => ?_
  rw [hP g' hgc, shift_apply, shift_apply, hP g hg, hm]
  have he : ∫ z, g' z * φ z = ∫ z, (g z * φ z - c' * φ z) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ points V
    · show g' z * φ z = g z * φ z - c' * φ z
      rw [hg' hz]; ring
    · have h0 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h' => hz (φ.tsupport_subset h')
      show g' z * φ z = g z * φ z - c' * φ z
      rw [h0]; ring
  rw [he, integral_sub (integrable_mul_test hg φ)
    (integrable_mul_test (continuousOn_const (c := c')) φ), integral_const_mul, mass]
  ring

end Chart

theorem continuousOn_chartTerm {e : PlaneRay} {s : ℝ}
    (hf : reciprocalDisk (e.trace s) s (e.inv s)) (p : Seed) :
    ContinuousOn (e.chartTerm p s) (e.exterior s) := by
  have hQ := (N21_3.extLog_Q_spec hf).1.continuousOn
  have hL := (N21_3.extLog_L_spec hf).1.continuousOn
  unfold PlaneRay.chartTerm
  exact ((((continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hQ)).sub
    (continuousOn_const.mul (Complex.continuous_im.comp_continuousOn hL))).add
    (continuousOn_const.mul (Complex.continuous_re.comp_continuousOn hQ))).add
    continuousOn_const).sub continuousOn_const


open N29_2 in
/-- Conformal field pullback is jointly measurable in the field and a chart with measurable
pointwise coordinates. The continuously added function only needs measurable values on the
fixed source window. -/
theorem measurable_pullAdd_chartFamily {Ω : Type} [MeasurableSpace Ω] {U V : Window}
    (f : Ω → ℂ → ℂ) (g : Ω → ℂ → ℝ)
    (hf : ∀ ω, DifferentiableOn ℂ (f ω) (points V)) (hi : ∀ ω, InjOn (f ω) (points V))
    (hU : ∀ ω, MapsTo (f ω) (points V) (points U)) (hfm : ∀ z ∈ points V, Measurable fun ω => f ω z)
    (hg : ∀ ω, ContinuousOn (g ω) (points V)) (hgm : ∀ z ∈ points V, Measurable fun ω => g ω z) :
    Measurable fun p : Fld U × Ω => pullAdd V (f p.2) (g p.2) p.1 := by
  choose P hP _hmass hread using fun ω => pullAdd_formula_with_testValues (hf ω) (hi ω) (hU ω)
  have hInv (y : ℂ) : Measurable fun ω => Function.invFunOn (f ω) (points V) y :=
    measurable_invFunOn_chart (fun ω => (hf ω).continuousOn) hi hfm y
  have hPmeas (φ : Test V) (y : ℂ) : Measurable fun ω => P ω φ y := by
    let S := {ω | y ∈ f ω '' points V}
    have hS : MeasurableSet S := by
      simpa only [inter_univ] using
        measurableSet_mem_chartImage_inter_closed (fun ω => (hf ω).continuousOn) hfm isClosed_univ y
    have hd : Measurable fun ω : S => deriv (Function.invFunOn (f ω.1) (points V)) y := by
      let b (z : ℂ) (ω : S) := Function.invFunOn (f ω.1) (points V) z
      refine measurable_of_tendsto_metrizable (f := fun n : ℕ => fun ω : S =>
        (n : ℂ) * (b (y + (n : ℂ)⁻¹) ω - b y ω))
        (fun n => measurable_const.mul (((hInv _).comp measurable_subtype_coe).sub
          ((hInv y).comp measurable_subtype_coe))) (tendsto_pi_nhds.2 fun ω => ?_)
      have hinv := SmallGammaGeodesics.CC.hasDerivAt_leftInv V.isOpen (hf ω.1) (hi ω.1)
        (fun z hz => (hi ω.1).leftInvOn_invFunOn hz) ω.2
      have hn : Tendsto (fun n : ℕ => ‖(n : ℂ)‖) atTop atTop := by
        simpa only [Complex.norm_natCast] using (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa [b, smul_eq_mul, hinv.deriv] using hinv.hasFDerivAt.lim (1 : ℂ) hn
    refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
    · have he (ω : S) : P ω.1 φ y = ‖deriv (Function.invFunOn (f ω.1) (points V)) y‖ ^ 2 *
          φ (Function.invFunOn (f ω.1) (points V) y) := by
        rw [hP, indicator_of_mem (show y ∈ f ω.1 '' points V from ω.2)]
      change Measurable (fun ω : S => P ω.1 φ y)
      simp_rw [he]
      exact (hd.norm.pow_const 2).mul (φ.continuous.measurable.comp
        ((hInv y).comp measurable_subtype_coe))
    · have he (ω : (Sᶜ : Set Ω)) : P ω.1 φ y = 0 := by
        rw [hP, indicator_of_notMem (show y ∉ f ω.1 '' points V from ω.2)]
      change Measurable (fun ω : (Sᶜ : Set Ω) => P ω.1 φ y)
      simp_rw [he]
      exact measurable_const
  have hgmeas : Measurable fun p : (points V) × Ω => g p.2 p.1 :=
    measurable_uncurry_of_continuous_of_measurable
      (fun ω => continuousOn_iff_continuous_domRestrict.1 (hg ω)) (fun z => hgm z z.2)
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have hJ : Measurable fun p : Ω × ℂ => g p.1 p.2 * φ p.2 := by
    let A : Set (Ω × ℂ) := Prod.snd ⁻¹' points V
    have hA := V.isOpen.measurableSet.preimage (measurable_snd : Measurable (Prod.snd : Ω × ℂ → ℂ))
    refine measurable_of_restrict_of_restrict_compl hA ?_ ?_
    · have hm : Measurable fun p : A => (⟨p.1.2, p.2⟩ : points V) :=
        (measurable_snd.comp measurable_subtype_coe).subtype_mk
      exact (hgmeas.comp (hm.prodMk (measurable_fst.comp measurable_subtype_coe))).mul
        (φ.continuous.measurable.comp (measurable_snd.comp measurable_subtype_coe))
    · have hz : (fun p : (Aᶜ : Set (Ω × ℂ)) => g p.1.1 p.1.2 * φ p.1.2) = fun _ => 0 := by
        funext p
        rw [φ.zero_on_compl (show p.1.2 ∉ points V from p.2)]
        simp
      change Measurable (fun p : (Aᶜ : Set (Ω × ℂ)) => g p.1.1 p.1.2 * φ p.1.2)
      rw [hz]
      exact measurable_const
  have hiφ : Measurable fun ω => ∫ z, g ω z * φ z :=
    (hJ.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have he : (fun p : Fld U × Ω => pullAdd V (f p.2) (g p.2) p.1 φ) =
      fun p => p.1 (P p.2 φ) + ∫ z, g p.2 z * φ z := funext fun p => hread p.2 (g p.2) (hg p.2) p.1 φ
  rw [he]
  exact (measurable_pairing_of_testEval (fun ω => P ω φ) (hPmeas φ)).add (hiφ.comp measurable_snd)

open N29_1 in
/-- The normalized analytic exterior logarithms sew through the radial inverse transition.
The two respective corrections are its normalized logarithmic ratio and its Jacobian
logarithm, with the exact real capacity increment. -/
theorem extLogs_step {e : PlaneRay} (he : e.generated) (s : ℝ) (T : ℝ≥0) :
    let W := (e.inward s).W
    let G := radialInv W T
    ∀ w ∈ D,
      extQ e (s+T) w = extQ e s (G w) - logRatio D G (-(T : ℝ)) w - (T : ℂ) ∧
      extL e (s+T) w = extL e s (G w) - jacobianIntegral W T w - (T : ℂ) := by
  intro W G
  let t := s+(T : ℝ)
  let R := fun u => recipChart (e.inv u)
  have hU := (N20_0.continuous_of_generated he).1
  have hW : ContinuousOn (fun u : ℝ => W u.toNNReal) (Icc 0 (T : ℝ)) := by
    change ContinuousOn (fun u : ℝ => e.w s-(e.U (s+(u.toNNReal : ℝ))-e.U s)) _
    exact (continuous_const.sub ((hU.comp (continuous_const.add (NNReal.continuous_coe.comp continuous_real_toNNReal))).sub continuous_const)).continuousOn
  have hs := (atTip_of_gen he s).1
  have ht := (atTip_of_gen he t).1
  have hG0 : G 0 = 0 := radialInv_zero hW
  have hGd : DifferentiableOn ℂ G D := radialInv_differentiableOn hW
  have hGD : MapsTo G D D := by
    intro w hw
    obtain ⟨y,hy⟩ := (radialInv_spec hW hw).1
    change radialInv W T w ∈ D
    rw [← hy.1]
    exact hy.2.1 ⟨le_rfl,T.coe_nonneg⟩
  have hGne {w : ℂ} (hw : w ∈ D) (hne : w ≠ 0) : G w ≠ 0 := fun h => hne (RadGen.injOn_radialInv hW hw (Metric.mem_ball_self one_pos) (h.trans hG0.symm))
  have hcomp : EqOn (R t) (R s ∘ G) D := by
    intro w hw
    have hstep := ((he t).2.2.2 s (show s ≤ t by dsimp [t]; linarith [T.coe_nonneg])).2.2.2 T (le_refl _) |>.2.2
    have heq := hstep w (subset_closure hw)
    change value (invert (e.inv t (pt w))) = value (invert (e.inv s (pt (G w))))
    rw [heq]
    rfl
  have hRs : DifferentiableOn ℂ (R s) D := differentiableOn_recipChart hs (zero_mem_trace e s)
  have hRt : DifferentiableOn ℂ (R t) D := differentiableOn_recipChart ht (zero_mem_trace e t)
  have hRs0 : R s 0 = 0 := recipChart_zero hs
  have hRt0 : R t 0 = 0 := recipChart_zero ht
  have hqlog (u : ℝ) (hu : reciprocalDisk (e.trace u) u (e.inv u)) : ContinuousOn (extQ e u) D :=
    (differentiableOn_extDisc hu (extLog_Q_spec hu).1 (extLog_Q_spec hu).2.1).continuousOn
  have hllog (u : ℝ) (hu : reciprocalDisk (e.trace u) u (e.inv u)) : ContinuousOn (extL e u) D :=
    (differentiableOn_extDisc hu (extLog_L_spec hu).1 (extLog_L_spec hu).2.1).continuousOn
  have hlogR := logRatio_radialInv hW
  have hJc : ContinuousOn (jacobianIntegral W T) D := by
    intro z hz
    obtain ⟨heq,hy⟩ := traj_spec hW hz
    have hn (u : ℝ) (hu : u ∈ Icc (0 : ℝ) T) : traj W T z u*cis (-W u.toNNReal) ≠ 1 := by
      intro he
      have h := congrArg norm he
      rw [norm_mul,norm_cis,mul_one,norm_one] at h
      exact (mem_ball_zero_iff.1 (hy u hu).1).ne h
    have h := jacobianIntegral_tracking hW (fun u hu => (hy u hu).2) hn (fun u hu => (mem_ball_zero_iff.1 (hy u hu).1).le)
    rwa [heq] at h
  have hqEq := eq_of_exp_eq_on_D (g₂ := fun w => extQ e s (G w)-logRatio D G (-(T : ℝ)) w-(T : ℂ)) (hqlog t ht)
    (((hqlog s hs).comp hGd.continuousOn hGD).sub hlogR.1.continuousOn |>.sub continuousOn_const)
  have hlEq := eq_of_exp_eq_on_D (g₂ := fun w => extL e s (G w)-jacobianIntegral W T w-(T : ℂ)) (hllog t ht)
    (((hllog s hs).comp hGd.continuousOn hGD).sub hJc |>.sub continuousOn_const)
  have hqexp (w : ℂ) (hw : w ∈ D) : Complex.exp (extQ e t w) =
      Complex.exp (extQ e s (G w)-logRatio D G (-(T : ℝ)) w-(T : ℂ)) := by
    by_cases hw0 : w = 0
    · subst w
      simp only [extQ,extDisc_zero,hG0,Complex.exp_zero,sub_zero]
      rw [hlogR.2.1,Complex.ofReal_neg]
      simp
    have hGw := hGD hw
    have hGw0 := hGne hw hw0
    have hRsne := recipChart_ne_zero hs (zero_mem_trace e s) ⟨hGw,hGw0⟩
    have hq : denQ e t w = denQ e s (G w)*(G w/w)*(Real.exp T : ℂ) := by
      unfold denQ
      rw [dslope_of_ne _ hw0,dslope_of_ne _ hGw0,slope_def_field,slope_def_field]
      change (Real.exp t : ℂ)*((R t w-R t 0)/(w-0)) =
        (Real.exp s : ℂ)*((R s (G w)-R s 0)/(G w-0))*(G w/w)*(Real.exp T : ℂ)
      rw [hRt0,hRs0]
      simp only [sub_zero]
      change (Real.exp t : ℂ)*(R t w/w) = _
      rw [hcomp hw,Function.comp_apply,show t = s+T from rfl,Real.exp_add,Complex.ofReal_mul]
      field_simp [hw0,hGw0]
    rw [exp_extQ_eq ht hw,Complex.exp_sub,Complex.exp_sub,exp_extQ_eq hs hGw,hlogR.2.2 w hw,if_neg hw0,hq,Complex.ofReal_exp]
    simp only [G] at *
    field_simp [hw0,hGw0,(denQ_props hs).2.1 _ hGw,Complex.exp_ne_zero]
  have hlexp (w : ℂ) (hw : w ∈ D) : Complex.exp (extL e t w) =
      Complex.exp (extL e s (G w)-jacobianIntegral W T w-(T : ℂ)) := by
    have hGw := hGD hw
    have hder : deriv (R t) w = deriv (R s) (G w)*deriv G w := by
      have h1 := ((hRs.differentiableAt (Metric.isOpen_ball.mem_nhds hGw)).hasDerivAt.comp w
        (hGd.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt)
      have heq : R t =ᶠ[𝓝 w] R s ∘ G := eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hw) fun z hz => hcomp hz
      exact (h1.congr_of_eventuallyEq heq).deriv
    have hl : denL e t w = denL e s (G w)*deriv G w*(Real.exp T : ℂ) := by
      unfold denL
      change (Real.exp t : ℂ)*deriv (R t) w = _
      rw [hder,show t = s+T from rfl,Real.exp_add,Complex.ofReal_mul]
      ring
    rw [exp_extL_eq ht hw,Complex.exp_sub,Complex.exp_sub,exp_extL_eq hs hGw,exp_jacobianIntegral hW hw,hl,Complex.ofReal_exp]
    have hGder : deriv G w ≠ 0 := by rw [← exp_jacobianIntegral hW hw]; exact Complex.exp_ne_zero _
    change deriv (radialInv W T) w ≠ 0 at hGder
    dsimp only [G]
    field_simp [(denL_props hs).2.1 _ hGw,hGder,Complex.exp_ne_zero]
  have hq0 : extQ e t 0 = extQ e s (G 0)-logRatio D G (-(T : ℝ)) 0-(T : ℂ) := by
    rw [hG0, hlogR.2.1]
    simp [extQ,extDisc_zero]
  have hl0 : extL e t 0 = extL e s (G 0)-jacobianIntegral W T 0-(T : ℂ) := by
    rw [hG0,jacobianIntegral_zero hW]
    simp [extL,extDisc_zero]
  intro w hw
  exact ⟨hqEq hqexp hq0 w hw,hlEq hlexp hl0 w hw⟩

end IGBlueprint.Lib.N21_2Fin
