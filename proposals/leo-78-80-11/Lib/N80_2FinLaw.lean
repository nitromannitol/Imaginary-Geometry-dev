import IGBlueprint.Lib.N80_2FinDefs

/-!
# Node 80.2: the law of the circle average in a marked cut

The proofs are those of the other group (`80.2/Root80_2.lean`), with their names; what the four files repeat stands once, in `N80_2FinDefs`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Root802

open QuantumZipper LQGMetric SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
  IGBlueprint.Lib.N76_1CircleRead IGBlueprint.Lib.N76_1CircleIndex IGBlueprint.Lib.N76_1ZeroWidth
  IGBlueprint.Lib.N76_1CoupledProbe IGBlueprint.Lib.N76_1CirclePatch IGBlueprint.Lib.N76_1PushedTest
  IGBlueprint.Lib.N76_1TargetSmooth IGBlueprint.Lib.N76_1SourceMixture IGBlueprint.Lib.N76_1TargetDensity
  IGBlueprint.Lib.N76_1BumpScale IGBlueprint.Lib.N76_1Fin

-- the curve space keeps only the topology of its metric, as elsewhere in the library
attribute [-instance] curveTopology

/-- The mollified circle test integrates a function continuous near the circle to its circle average. -/
theorem tendsto_average' (V : Window) {a : ℝ} (ha : 0 < a) (h : sphere (0:ℂ) a ⊆ points V)
    (b : ℂ → ℝ) (hb : ContinuousOn b (points V)) :
    Tendsto (fun n => ∫ w, b w * circleTest (U := V) 0 a n w) atTop
      (𝓝 (Real.circleAverage b 0 a)) := by
  obtain ⟨δ, hδ, hδa, hsub⟩ := annulus_near V ha h
  let g : ℂ → ℝ := (points V).piecewise b fun _ => 0
  have hg : Measurable g := ContinuousOn.measurable_piecewise hb continuousOn_const
    V.isOpen.measurableSet
  have hge : ∀ w ∈ points V, g w = b w := fun w hw => piecewise_eq_of_mem _ _ _ hw
  have hae : ∀ᵐ p ∂base, ‖p.1‖ ≤ 1 ∧ ‖p.2‖ = 1 := by
    rw [base_eq]
    exact (Measure.quasiMeasurePreserving_fst.ae IGBlueprint.Lib.N76_1BumpScale.unit_bump_ae).and
      (Measure.quasiMeasurePreserving_snd.ae ae_unit_circle)
  let K : Set ℂ := {w : ℂ | |‖w‖ - a| ≤ δ}
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0:ℂ) (a+δ)).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) fun w hw => ?_
    have := (abs_le.1 (show |‖w‖ - a| ≤ δ from hw)).2
    rw [mem_closedBall_zero_iff]; linarith
  have hnv : ∀ v : ℂ, ‖v‖ = 1 → ‖(0:ℂ) + a • v‖ = a := fun v hv => by
    rw [zero_add, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_pos ha]
  have h0m : ∀ v : ℂ, ‖v‖ = 1 → (0:ℂ) + a • v ∈ K := fun v hv => by
    show |‖(0:ℂ) + a • v‖ - a| ≤ δ
    rw [hnv v hv, sub_self, abs_zero]; exact hδ.le
  have hshift : ∀ t : ℝ, 0 < t → ∀ u v : ℂ, ‖u‖ ≤ 1 → ‖v‖ = 1 →
      |‖(0:ℂ) + t • u + a • v‖ - a| ≤ t := by
    intro t ht u v hu hv
    have h1 := abs_norm_sub_norm_le ((0:ℂ) + t • u + a • v) ((0:ℂ) + a • v)
    rw [hnv v hv] at h1
    refine h1.trans ?_
    rw [show (0:ℂ) + t • u + a • v - ((0:ℂ) + a • v) = t • u by abel, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le hu
  have h0 : Real.circleAverage b 0 a = ∫ p, g (0 + a • p.2) ∂base := by
    rw [base_eq, integral_fun_snd (fun v : ℂ => g (0 + a • v)), probReal_univ, one_smul,
      ← integral_map (φ := fun v : ℂ => (0:ℂ) + a • v) (by fun_prop) hg.aestronglyMeasurable,
      IGBlueprint.Lib.N76_1SourceMixture.circle_map, CoordReg.integral_circleUnif_eq_circleAverage hg]
    refine Real.circleAverage_congr_sphere fun w hw => (hge w (h ?_)).symm
    rwa [abs_of_pos ha] at hw
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hb.mono hsub)
  have hint : ∀ t : ℝ, 0 < t → t ≤ δ →
      Integrable (fun p : ℂ × ℂ => g (0 + t • p.1 + a • p.2)) base := fun t ht htr => by
    refine Integrable.of_bound (hg.comp (by fun_prop)).aestronglyMeasurable C ?_
    filter_upwards [hae] with p hp
    have h1 : (0:ℂ) + t • p.1 + a • p.2 ∈ K := (hshift t ht _ _ hp.1 hp.2).trans htr
    rw [hge _ (hsub h1)]
    exact hC _ h1
  have hint0 : Integrable (fun p : ℂ × ℂ => g (0 + a • p.2)) base := by
    refine Integrable.of_bound (hg.comp (by fun_prop)).aestronglyMeasurable C ?_
    filter_upwards [hae] with p hp
    rw [hge _ (hsub (h0m _ hp.2))]
    exact hC _ (h0m _ hp.2)
  rw [h0, Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1
    (hK.uniformContinuousOn_of_continuous (hb.mono hsub)) (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((scale_lim.eventually (Iio_mem_nhds (lt_min hη hδ))).and
    (circle_apply V ha h))
  refine ⟨N, fun n hn => ?_⟩
  have ht : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
  obtain ⟨hn', happ⟩ := hN n hn.le
  have h1 : ((n : ℝ) + 1)⁻¹ < η := hn'.trans_le (min_le_left _ _)
  have h2 : ((n : ℝ) + 1)⁻¹ ≤ δ := (hn'.trans_le (min_le_right _ _)).le
  have h3 : ∫ w, b w * circleTest (U := V) 0 a n w =
      ∫ p, g (0 + ((n : ℝ) + 1)⁻¹ • p.1 + a • p.2) ∂base := by
    rw [← integral_kernel_mul ht 0 a hg]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only
    rw [happ w, mul_comm]
    by_cases hw : w ∈ points V
    · rw [hge w hw]
    · have h4 : circleKernel ((n : ℝ) + 1)⁻¹ (0, a) w = 0 :=
        kernel_zero ht ha (lt_of_not_ge fun hle => hw (hsub (show w ∈ K from hle.trans h2)))
      rw [h4, zero_mul, zero_mul]
  rw [h3, dist_eq_norm, ← integral_sub (hint _ ht h2) hint0]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le_const (C := ε / 2) ?_) (by simp; linarith)
  filter_upwards [hae] with p hp
  have m1 : (0:ℂ) + ((n : ℝ) + 1)⁻¹ • p.1 + a • p.2 ∈ K := (hshift _ ht _ _ hp.1 hp.2).trans h2
  have m2 := h0m _ hp.2
  rw [hge _ (hsub m1), hge _ (hsub m2), ← dist_eq_norm]
  refine (hu _ m1 _ m2 ?_).le
  rw [dist_eq_norm, show (0:ℂ) + ((n : ℝ) + 1)⁻¹ • p.1 + a • p.2 - (0 + a • p.2) =
    ((n : ℝ) + 1)⁻¹ • p.1 by abel, norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  exact lt_of_le_of_lt (mul_le_of_le_one_right ht.le hp.1) h1

/-! ### The statistic as a pairing of the field -/

theorem field_pair (p : PairParameters) (J : AnnularCut) (hJ : J.marked) (h : Fld J.window)
    (χ : Test (diskWin J)) : J.diskField p h χ = h (confPushTest (chart J hJ).2.2.1 χ) := by
  have hF := (chart J hJ).2.2.1
  obtain ⟨P, p1, -, p3⟩ := IGBlueprint.Lib.N21_2Fin.pullAdd_formula_with_testValues
    (U := J.window) (V := diskWin J) (f := localCoord J.outer.diskChart) hF.1 hF.2.injOn hF.2.mapsTo
  show pullAdd (diskWin J) (localCoord J.outer.diskChart) (fun _ => 0) h χ = _
  rw [p3 (fun _ => 0) continuousOn_const h χ]
  simp only [zero_mul, integral_zero, add_zero]
  congr 1
  ext y
  have himg : localCoord J.outer.diskChart '' points (diskWin J) = points J.window := hF.2.image_eq
  rw [p1, himg]
  rfl

theorem fixed_eq (p : PairParameters) (J : AnnularCut) (hJ : J.marked) (a : ℝ) (h : Fld J.window) :
    fixedCircle p J a h = limUnder atTop (fun n => h (confPushTest (chart J hJ).2.2.1
      (circleTest (U := diskWin J) 0 a n))) - J.outer.diskMean p 0 := by
  have : (fun n => J.diskField p h (circleTest (U := diskWin J) 0 a n)) =
      fun n => h (confPushTest (chart J hJ).2.2.1 (circleTest (U := diskWin J) 0 a n)) :=
    funext fun n => field_pair p J hJ h _
  show limUnder atTop (fun n => J.diskField p h (circleTest (U := diskWin J) 0 a n)) - _ = _
  rw [this]

theorem meas_fixed (p : PairParameters) (J : AnnularCut) (hJ : J.marked) (a : ℝ) :
    Measurable (fixedCircle p J a) := by
  rw [show fixedCircle p J a = _ from funext (fixed_eq p J hJ a)]
  exact (StronglyMeasurable.limUnder fun n =>
    (measurable_distOn_apply _).stronglyMeasurable).measurable.sub_const _

/-- Cutting more out of the window does not change the statistic of a circle that stays outside. -/
theorem fixed_restrict (p : PairParameters) {I J : AnnularCut} (hI : I.marked) (hJ : J.marked)
    (ho : J.outer = I.outer) (hreg : J.region ⊆ I.region) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1)
    (htI : testCircle I a) (htJ : testCircle J a) (h : Fld I.window) :
    fixedCircle p I a h = fixedCircle p J a (restrictField J.window h) := by
  have hFI := (chart I hI).2.2.1
  have hFJ := (chart J hJ).2.2.1
  have hV : diskWin J ≤ diskWin I := fun z hz => by
    have h1 := (chart J hJ).1 z |>.1 hz
    rw [ho] at h1
    exact (chart I hI).1 z |>.2 ⟨h1.1, hreg h1.2⟩
  have hW : J.window ≤ I.window := interior_mono (preimage_mono hreg)
  have hF : localCoord J.outer.diskChart = localCoord I.outer.diskChart := by rw [ho]
  have hev : (fun n => h (confPushTest hFI (circleTest (U := diskWin I) 0 a n))) =ᶠ[atTop]
      fun n => restrictField J.window h (confPushTest hFJ (circleTest (U := diskWin J) 0 a n)) := by
    filter_upwards [circle_apply (diskWin I) ha.1 (sphere_sub I hI ha htI),
      circle_apply (diskWin J) ha.1 (sphere_sub J hJ ha htJ)] with n hnI hnJ
    rw [IGBlueprint.Lib.N4_7.restrictField_apply hW]
    congr 1
    ext y
    rw [IGBlueprint.Lib.N4_7.asTest_apply hW]
    show (points I.window).indicator (fun y =>
          ‖deriv (Function.invFunOn (localCoord I.outer.diskChart) (points (diskWin I))) y‖ ^ 2 *
          circleTest (U := diskWin I) 0 a n
            (Function.invFunOn (localCoord I.outer.diskChart) (points (diskWin I)) y)) y =
      (points J.window).indicator (fun y =>
          ‖deriv (Function.invFunOn (localCoord J.outer.diskChart) (points (diskWin J))) y‖ ^ 2 *
          circleTest (U := diskWin J) 0 a n
            (Function.invFunOn (localCoord J.outer.diskChart) (points (diskWin J)) y)) y
    rw [hF]
    set F := localCoord I.outer.diskChart with hFdef
    have hbI : BijOn F (points (diskWin I)) (points I.window) := hFI.2
    have hbJ : BijOn F (points (diskWin J)) (points J.window) := hF ▸ hFJ.2
    have hsame : ∀ y ∈ points J.window, Function.invFunOn F (points (diskWin I)) y =
        Function.invFunOn F (points (diskWin J)) y := by
      intro y hy
      have h1 := hbJ.surjOn.mapsTo_invFunOn hy
      have h2 := hbJ.surjOn.rightInvOn_invFunOn hy
      have := hbI.injOn.leftInvOn_invFunOn (hV h1)
      rwa [h2] at this
    by_cases hy : y ∈ points J.window
    · have hyI : y ∈ points I.window := hW hy
      have hd : deriv (Function.invFunOn F (points (diskWin I))) y =
          deriv (Function.invFunOn F (points (diskWin J))) y :=
        Filter.EventuallyEq.deriv_eq (Filter.eventuallyEq_of_mem (J.window.isOpen.mem_nhds hy) hsame)
      rw [indicator_of_mem hy, indicator_of_mem hyI, hd, hsame y hy, hnI, hnJ]
    · rw [indicator_of_notMem hy]
      by_cases hyI : y ∈ points I.window
      · rw [indicator_of_mem hyI]
        have h0 : circleTest (U := diskWin I) 0 a n
            (Function.invFunOn F (points (diskWin I)) y) = 0 := by
          by_contra hc
          rw [hnI, ← hnJ] at hc
          have hz := (circleTest (U := diskWin J) 0 a n).tsupport_subset (subset_tsupport _ hc)
          have := hbJ.mapsTo hz
          rw [hbI.surjOn.rightInvOn_invFunOn hyI] at this
          exact hy this
        rw [h0, mul_zero]
      · rw [indicator_of_notMem hyI]
  rw [fixed_eq p I hI, fixed_eq p J hJ]
  refine congrArg₂ (fun x y : ℝ => x - y) ?_ (by rw [ho])
  unfold limUnder
  rw [Filter.map_congr hev]

/-! ### The law of the statistic -/

theorem integral_cis {m v : ℝ} (hv : 0 ≤ v) (t : ℝ) :
    ∫ x, cis (t * x) ∂gaussianReal m v.toNNReal =
      Complex.exp (t * m * Complex.I - v * t^2 / 2) := by
  have h := charFun_gaussianReal (μ := m) (v := v.toNNReal) t
  rw [charFun_apply_real] at h
  rw [show (∫ x, cis (t * x) ∂gaussianReal m v.toNNReal) =
      ∫ x, Complex.exp (t * x * Complex.I) ∂gaussianReal m v.toNNReal from
    integral_congr_ae (ae_of_all _ fun x => by simp only [cis, Complex.ofReal_mul]), h,
    Real.coe_toNNReal v hv]

theorem fixed_law (hConv : PieceConv) (hMean : PieceMean) (hVar : PieceVar) (p : PairParameters)
    (hp : p.good) (J : AnnularCut) (hJ : J.marked) (hm : J.outer.matched p) {a : ℝ}
    (ha : a ∈ Ioo (0:ℝ) 1) (ht : testCircle J a) :
    IsProbabilityMeasure (J.gaussian p) ∧
      (J.gaussian p).map (fixedCircle p J a) = gaussianReal (Real.log a⁻¹ * J.slope p)
        (Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus).toNNReal ∧
      0 ≤ Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus := by
  have hF := (chart J hJ).2.2.1
  obtain ⟨hcont, havg⟩ := hMean p hp J hJ hm a ha ht
  set m := J.physicalMean p with hmdef
  have hmloc : LocallyIntegrableOn m (points J.window) := by
    refine ContinuousOn.locallyIntegrableOn ?_ J.window.isOpen.measurableSet
    have hG := GM24.isConformalBijection_invFunOn hF
    have : EqOn (fun w => m (localCoord J.outer.diskChart
        (Function.invFunOn (localCoord J.outer.diskChart) (points (diskWin J)) w))) m
        (points J.window) := fun w hw => congrArg m (hF.2.surjOn.rightInvOn_invFunOn hw)
    exact (hcont.comp hG.1.continuousOn hG.2.mapsTo).congr this.symm
  have hadmW := adm_window J hJ
  have hadmV := adm_diskWin J hJ
  have hP : IsProbabilityMeasure (J.gaussian p) :=
    (IGBlueprint.Lib.N25_2.gff_gffLaw hadmW hmloc).1
  have hzb := IGBlueprint.Lib.N25_2.isZeroBoundaryGFF_gffLaw hadmW hmloc
  change IsZeroBoundaryGFF J.window (fun T => T - regular J.window m) (J.gaussian p) at hzb
  set μ := J.gaussian p with hμ
  have hpull := isZeroBoundaryGFF_distPullback hF hzb
  have hlaw : μ.map (fun ω => distPullback hF (ω - regular J.window m)) = gffLaw (diskWin J) 0 :=
    IGBlueprint.Lib.N25_2.map_eq_gffLaw_zero hadmV hpull
  have hconv := hConv (diskWin J) (bounded_diskWin J hJ) a ha.1 (sphere_sub J hJ ha ht)
  rw [← hlaw] at hconv
  have hconv' := ae_of_ae_map hpull.measurable.aemeasurable hconv
  set ct := fun n => circleTest (U := diskWin J) 0 a n with hct
  set ψ := fun n => confPushTest hF (ct n) with hψ
  set mn := fun n => ∫ w, m (localCoord J.outer.diskChart w) * ct n w with hmn
  set vn := fun n => zeroGFFTestCov J.window (ψ n) (ψ n) with hvn
  set Y := fun (n : ℕ) (h : Fld J.window) => (h - regular J.window m) (ψ n) with hY
  have hXY : ∀ n h, h (ψ n) = Y n h + mn n := by
    intro n h
    show h (ψ n) = h (ψ n) - regular J.window m (ψ n) + mn n
    rw [IGBlueprint.Lib.N25_2.regular_apply hmloc, integral_mul_confPushTest hF (ct n) m]
    ring
  have hYm : ∀ n, Measurable (Y n) := fun n => (measurable_distOn_apply (ψ n)).comp hzb.measurable
  have hmnlim : Tendsto mn atTop (𝓝 (J.outer.diskMean p 0 + Real.log a⁻¹ * J.slope p)) :=
    havg ▸ tendsto_average' (diskWin J) ha.1 (sphere_sub J hJ ha ht) _ hcont
  have hvnlim : Tendsto vn atTop (𝓝 (Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus)) := by
    refine (hVar J hJ a ha ht).congr fun n => ?_
    exact (zeroGFFTestCov_conformal hF (ct n) (ct n)).symm
  have hYlaw : ∀ n, μ.map (Y n) = gaussianReal 0 (vn n).toNNReal ∧ 0 ≤ vn n := by
    intro n
    have hg := (hzb.process.gaussian.hasGaussianLaw_eval (ψ n)).map_eq_gaussianReal
    have h0 : ∫ h, Y n h ∂μ = 0 := hzb.process.centered (ψ n)
    have h1 : Var[Y n; μ] = vn n := by
      rw [← covariance_self (hYm n).aemeasurable]
      exact hzb.process.covariance_eq (ψ n) (ψ n)
    refine ⟨?_, h1 ▸ variance_nonneg _ _⟩
    change μ.map (Y n) = gaussianReal (∫ h, Y n h ∂μ) (Var[Y n; μ]).toNNReal at hg
    rw [hg, h0, h1]
  have hv0 : 0 ≤ Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus :=
    ge_of_tendsto' hvnlim fun n => (hYlaw n).2
  refine ⟨hP, ?_, hv0⟩
  set c := J.outer.diskMean p 0 with hc
  have hZm : Measurable (fixedCircle p J a) := meas_fixed p J hJ a
  have hZlim : ∀ᵐ h ∂μ, Tendsto (fun n => h (ψ n) - c) atTop (𝓝 (fixedCircle p J a h)) := by
    filter_upwards [hconv'] with h hh
    obtain ⟨v, hv⟩ := hh
    have hv' : Tendsto (fun n => Y n h) atTop (𝓝 v) := hv
    have hX : Tendsto (fun n => h (ψ n)) atTop
        (𝓝 (v + (c + Real.log a⁻¹ * J.slope p))) :=
      (hv'.add hmnlim).congr fun n => (hXY n h).symm
    have hZ : fixedCircle p J a h = v + (c + Real.log a⁻¹ * J.slope p) - c := by
      rw [fixed_eq p J hJ a h]
      exact congrArg (· - c) hX.limUnder_eq
    rw [hZ]
    exact hX.sub_const c
  haveI : IsProbabilityMeasure (μ.map (fixedCircle p J a)) :=
    (Measure.isProbabilityMeasure_map_iff hZm.aemeasurable).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_apply_real, charFun_gaussianReal, Real.coe_toNNReal _ hv0,
    integral_map hZm.aemeasurable (by fun_prop)]
  have h1 : Tendsto (fun n => ∫ h, Complex.exp (t * ((h (ψ n) - c : ℝ) : ℂ) * Complex.I) ∂μ) atTop
      (𝓝 (∫ h, Complex.exp (t * (fixedCircle p J a h : ℂ) * Complex.I) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_) (integrable_const _)
      (fun n => ae_of_all _ fun h => ?_) ?_
    · have : Measurable fun h : Fld J.window => h (ψ n) - c := (measurable_distOn_apply _).sub_const _
      exact (Complex.measurable_exp.comp ((measurable_const.mul
        (Complex.measurable_ofReal.comp this)).mul_const _)).aestronglyMeasurable
    · rw [show (t:ℂ) * ((h (ψ n) - c : ℝ) : ℂ) = ((t * (h (ψ n) - c) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [hZlim] with h hh
      exact (Complex.continuous_exp.tendsto _).comp
        (((Complex.continuous_ofReal.tendsto _).comp hh).const_mul _ |>.mul_const _)
  refine tendsto_nhds_unique h1 ?_
  have h2 : ∀ n, ∫ h, Complex.exp (t * ((h (ψ n) - c : ℝ) : ℂ) * Complex.I) ∂μ =
      Complex.exp (t * (0:ℝ) * Complex.I - (vn n) * t^2 / 2) *
        Complex.exp (t * ((mn n - c : ℝ) : ℂ) * Complex.I) := by
    intro n
    have h3 := charFun_gaussianReal (μ := 0) (v := (vn n).toNNReal) t
    rw [← (hYlaw n).1, charFun_apply_real, integral_map (hYm n).aemeasurable (by fun_prop),
      Real.coe_toNNReal _ (hYlaw n).2] at h3
    rw [← h3, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun h => ?_)
    simp only
    rw [← Complex.exp_add, hXY n h]
    congr 1
    push_cast
    ring
  simp only [h2]
  have h4 : Tendsto (fun n => mn n - c) atTop (𝓝 (Real.log a⁻¹ * J.slope p)) := by
    have := hmnlim.sub_const c
    rwa [add_sub_cancel_left] at this
  have h5 : Complex.exp (t * ((Real.log a⁻¹ * J.slope p : ℝ) : ℂ) * Complex.I -
        ((Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus : ℝ) : ℂ) * t^2 / 2) =
      Complex.exp (t * (0:ℝ) * Complex.I -
          ((Real.log a⁻¹ - (Real.log a⁻¹)^2 / J.modulus : ℝ) : ℂ) * t^2 / 2) *
        Complex.exp (t * ((Real.log a⁻¹ * J.slope p : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h5]
  refine Tendsto.mul ?_ ?_
  · refine (Complex.continuous_exp.tendsto _).comp (tendsto_const_nhds.sub ?_)
    exact (((Complex.continuous_ofReal.tendsto _).comp hvnlim).mul_const _).div_const _
  · exact (Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp h4).const_mul _ |>.mul_const _)

end IGBlueprint.Root802
