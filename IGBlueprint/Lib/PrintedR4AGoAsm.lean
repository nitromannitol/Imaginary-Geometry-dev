import IGBlueprint.Lib.PrintedR4AGoStop
import IGBlueprint.Lib.PrintedR4AGoTiltLimit
import IGBlueprint.Lib.PrintedR4AGoSeq
import IGBlueprint.Lib.PrintedR4AGoGauss
import InteractingSLE.Spec.Coupling.SafeEnergy

/-!
# The ordinary coupling tilted by the exponential of the field on the test function of `K`

At a stopping time, on the event that the hull misses the test functions, the conditional
characteristic function of the field under the tilted law is that of the ordinary coupling with the
mean moved by the pairing with the potential of the test function of `K`.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set Topology Complex
open scoped NNReal ENNReal ContDiff
open QuantumZipper InteractingSLE IGBlueprint.PrintedIV LQGMetric
open InteractingSLE.Ito InteractingSLE.Coupling

namespace IGBlueprint.PrintedIV.R4A

variable {Ω : Type*} {G m0 : MeasurableSpace Ω}

/-- Conditional expectations under two measures which agree on an event of the conditioning
σ-algebra agree on that event. -/
theorem condExp_eq_of_restrict_eq {μ ν : Measure Ω} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hG : G ≤ m0) {E : Set Ω} (hE : MeasurableSet[G] E) (h : μ.restrict E = ν.restrict E)
    {f : Ω → ℂ} (hf : Measurable f) (hfb : ∀ o, ‖f o‖ ≤ 1) :
    ∀ᵐ o ∂μ, o ∈ E → (μ[f | G]) o = (ν[f | G]) o := by
  have hfi : ∀ (m : Measure Ω) [IsFiniteMeasure m], Integrable f m := fun m _ =>
    Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall hfb)
  have hrs : ∀ s : Set Ω, MeasurableSet[G] s → ∀ u : Ω → ℂ,
      ∫ o in s, E.indicator u o ∂μ = ∫ o in s, E.indicator u o ∂ν := fun s hs u => by
    have hE0 : MeasurableSet E := hG E hE
    have e : ∀ m : Measure Ω, ∫ o in s, E.indicator u o ∂m = ∫ o in s, u o ∂(m.restrict E) :=
      fun m => by
        rw [setIntegral_indicator hE0, Measure.restrict_restrict (hG s hs)]
    rw [e, e, h]
  have hsw : ∀ (m : Measure Ω) [IsFiniteMeasure m] (s : Set Ω), MeasurableSet[G] s →
      ∫ o in s, E.indicator (m[f | G]) o ∂m = ∫ o in s, E.indicator f o ∂m := fun m _ s hs => by
    rw [setIntegral_indicator (hG E hE), setIntegral_indicator (hG E hE),
      setIntegral_condExp hG (hfi m) (hs.inter hE)]
  have key : E.indicator (ν[f | G]) =ᵐ[μ] μ[E.indicator f | G] := by
    have hgm : StronglyMeasurable[G] (E.indicator (ν[f | G])) :=
      stronglyMeasurable_condExp.indicator hE
    have hgi : Integrable (E.indicator (ν[f | G])) μ := by
      refine (integrable_indicator_iff (hG E hE)).2 ?_
      show Integrable (ν[f | G]) (μ.restrict E)
      rw [h]
      exact integrable_condExp.restrict
    refine ae_eq_condExp_of_forall_setIntegral_eq hG ((hfi μ).indicator (hG E hE))
      (fun s _ _ => hgi.integrableOn) (fun s hs _ => ?_) hgm.aestronglyMeasurable
    rw [hrs s hs, hsw ν s hs, ← hrs s hs]
  filter_upwards [key, condExp_indicator (hfi μ) hE] with o h1 h2 hoE
  rw [h2, indicator_of_mem hoE, indicator_of_mem hoE] at h1
  exact h1.symm

theorem flowPair_const_mul_right (v : ℝ → ℝ) (t c : ℝ) (a b : ℂ → ℝ) :
    flowPair v t a (fun y => c * b y) = c * flowPair v t a b := by
  have h : ∀ y, flowPot v t (fun y => c * b y) y = c * flowPot v t b y := fun y => by
    simp only [flowPot]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun z => by ring)
  simp only [flowPair, h]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

theorem flowPair_const_mul_left (v : ℝ → ℝ) (t c : ℝ) (a b : ℂ → ℝ) :
    flowPair v t (fun y => c * a y) b = c * flowPair v t a b := by
  simp only [flowPair]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun z => by ring)

/-- A test function compactly inside the half plane, off the hull, has the bounds of a flow test. -/
theorem exists_flowTest_testOn {v : ℝ → ℝ} {t : ℝ} (φ : TestOn upperHalfPlaneOpens)
    (h : Disjoint (tsupport φ) (fwdHull v t)) : ∃ M R, FlowTest v t φ M R := by
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨M, max R 0, φ.contDiff.continuous, fun y => (Real.norm_eq_abs _ ▸ hM y), fun y hy => ?_,
    fun y hy hn => ?_, le_max_right _ _⟩
  · exact (mem_closedBall_zero_iff.1 (hR (subset_closure hy))).trans (le_max_left _ _)
  · refine image_eq_zero_of_notMem_tsupport fun hs => hn ⟨hy, ?_⟩
    exact disjoint_left.1 h hs

theorem integrable_couplingMean_mul_cont {κ : ℝ} {v : ℝ → ℝ} {t : ℝ} {u : ℂ → ℝ}
    (hv : Continuous v) (ht : 0 ≤ t) (hu : InnerProductSpace.HarmonicOnNhd u QuantumZipper.H)
    (φ : TestOn upperHalfPlaneOpens) (h : Disjoint (tsupport φ) (fwdHull v t)) :
    Integrable fun z => couplingMean κ v t u z * φ z := by
  have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport.isCompact
  have hsub : tsupport (φ : ℂ → ℝ) ⊆ QuantumZipper.H \ fwdHull v t := fun z hz =>
    ⟨φ.tsupport_subset hz, disjoint_left.1 h hz⟩
  have hc : ContinuousOn (fun z => couplingMean κ v t u z * φ z) (tsupport (φ : ℂ → ℝ)) :=
    ((continuousOn_couplingMean hv ht hu).mono hsub).mul φ.contDiff.continuous.continuousOn
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 (hc.integrableOn_compact hK)
  intro z hz
  refine subset_tsupport _ fun h0 => hz ?_
  simp only [h0, mul_zero]

variable {P : Measure Ω}

/-- **The tilted law at a stopping time.** -/
theorem condExp_tilted_coupling [IsProbabilityMeasure P] (hG : G ≤ m0) {κ : ℝ}
    {h : Ω → DistOn upperHalfPlaneOpens} {u0 : ℂ → ℝ} {C : ℝ}
    (hu0 : ContinuousOn u0 QuantumZipper.H) (hu0b : ∀ y ∈ QuantumZipper.H, |u0 y| ≤ C)
    (hX : IsZBGFFProcess upperHalfPlaneOpens (fun φ o => h o φ - ∫ y, u0 y * φ y) P)
    {ψ : ℂ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    {Y : Ω → ℝ} {ns : ℕ → ℕ} (hYm : Measurable Y) (hns : StrictMono ns)
    (hYl : ∀ᵐ o ∂P, Tendsto (fun k => h o (cutTest (ns k) ψ hψ hψc) - ∫ y, u0 y * cutUp (ns k) ψ y)
      atTop (𝓝 (Y o)))
    {w0 : ℝ≥0}
    (hw0 : Tendsto (fun k => (loewnerGreenEnergy (rpath (0 : ℝ≥0 → ℝ)) (0 : ℝ≥0)
      (cutTest (ns k) ψ hψ hψc))) atTop (𝓝 (w0 : ℝ)))
    {v : Ω → ℝ → ℝ} {r : Ω → ℝ} {u : Ω → ℂ → ℝ} {E : Set Ω} (hE : MeasurableSet[G] E)
    (hv : ∀ o, Continuous (v o)) (hv0 : ∀ o, v o 0 = 0) (hr : ∀ o, 0 ≤ r o)
    (hu : ∀ o, InnerProductSpace.HarmonicOnNhd (u o) QuantumZipper.H)
    (φ : TestOn upperHalfPlaneOpens) (hdis : ∀ o ∈ E, Disjoint (tsupport φ) (fwdHull (v o) (r o)))
    (hflow : ∀ o ∈ E, ∃ M R, FlowTest (v o) (r o) ψ M R)
    (hflowd : ∀ o ∈ E, Disjoint (tsupport ψ) (fwdHull (v o) (r o)))
    (hc : ∀ χ : TestOn upperHalfPlaneOpens, ∀ᵐ o ∂P, o ∈ E →
      Disjoint (tsupport χ) (fwdHull (v o) (r o)) →
      (P[fun o' => cexp (I * (h o' χ : ℂ)) | G]) o
        = cexp (I * ((∫ z, couplingMean κ (v o) (r o) (u o) z * χ z : ℝ) : ℂ)
          - (((1 / 2 : ℝ) * loewnerGreenEnergy (v o) (r o) χ : ℝ) : ℂ))) :
    ∀ᵐ o ∂(P.withDensity fun o => ENNReal.ofReal (Real.exp (Y o - w0 / 2))), o ∈ E →
      ((P.withDensity fun o => ENNReal.ofReal (Real.exp (Y o - w0 / 2)))[fun o' =>
          cexp (I * (h o' φ : ℂ)) | G]) o
        = cexp (I * ((∫ z, couplingMean κ (v o) (r o) (u o) z * φ z : ℝ)
              + (flowPair (v o) (r o) φ ψ : ℝ))
            - (loewnerGreenEnergy (v o) (r o) φ : ℂ) / 2) := by
  classical
  have hE0 : MeasurableSet E := hG E hE
  set c : ℕ → TestOn upperHalfPlaneOpens := fun k => cutTest (ns k) ψ hψ hψc with hcdef
  set a : ℕ → ℝ := fun k => ∫ y, u0 y * cutUp (ns k) ψ y with ha
  set Y' : ℕ → Ω → ℝ := fun k o => h o (c k) - a k with hY'
  have hhm : ∀ χ : TestOn upperHalfPlaneOpens, Measurable fun o => h o χ := fun χ => by
    have := (hX.measurable χ).add_const (∫ y, u0 y * χ y)
    simpa using this
  have hY'm : ∀ k, Measurable (Y' k) := fun k => (hhm _).sub_const _
  -- the variances
  set wn : ℕ → ℝ≥0 := fun k =>
    (loewnerGreenEnergy (rpath (0 : ℝ≥0 → ℝ)) (0 : ℝ≥0) (c k)).toNNReal with hwn
  have hsq : ∀ k, MemLp (Y' k) 2 P ∧ ∫ o, (Y' k o) ^ 2 ∂P
      = loewnerGreenEnergy (rpath (0 : ℝ≥0 → ℝ)) (0 : ℝ≥0) (c k) :=
    fun k => integral_sq_zbgff hX (c k)
  have hwn' : ∀ k, (wn k : ℝ) = loewnerGreenEnergy (rpath (0 : ℝ≥0 → ℝ)) (0 : ℝ≥0) (c k) :=
    fun k => Real.coe_toNNReal _ ((hsq k).2 ▸ integral_nonneg fun o => sq_nonneg _)
  have hwlim : Tendsto wn atTop (𝓝 w0) := by
    refine NNReal.tendsto_coe.1 ?_
    exact hw0.congr fun k => (hwn' k).symm
  have hlaw : ∀ k, P.map (Y' k) = gaussianReal 0 (wn k) := fun k => by
    have hg : HasGaussianLaw (Y' k) P := hX.gaussian.hasGaussianLaw_eval (c k)
    have := hg.isGaussian_map
    have h0 : ∫ o, Y' k o ∂P = 0 := hX.centered (c k)
    have hm : ∫ x, id x ∂(P.map (Y' k)) = 0 := by
      exact (integral_map (f := id) (hY'm k).aemeasurable
        measurable_id.aestronglyMeasurable).trans h0
    have hvar : Var[id; P.map (Y' k)] = (wn k : ℝ) := by
      rw [variance_id_map (hY'm k).aemeasurable,
        variance_of_integral_eq_zero (hY'm k).aemeasurable h0, (hsq k).2, hwn']
    rw [IsGaussian.eq_gaussianReal (P.map (Y' k)), hm, hvar, Real.toNNReal_coe]
    exact hg.isGaussian_map
  have hlawY : P.map Y = gaussianReal 0 w0 :=
    map_eq_gaussianReal_of_ae_tendsto hY'm hYm hlaw hwlim hYl
  obtain ⟨hiY, hpY⟩ := tilt_of_gaussian hYm hlawY
  -- the densities
  set D' : ℕ → Ω → ℝ := fun k o => Real.exp (Y' k o - wn k / 2) with hD'
  set D0 : Ω → ℝ := fun o => Real.exp (Y o - w0 / 2) with hD0def
  set D : ℕ → Ω → ℝ := fun k o => Real.exp (E.indicator (Y' k) o - wn k / 2) with hD
  set De : Ω → ℝ := fun o => Real.exp (E.indicator Y o - w0 / 2) with hDe
  have hD'i : ∀ k, Integrable (D' k) P ∧ ∫ o, D' k o ∂P = 1 := fun k => by
    obtain ⟨hi, hp⟩ := tilt_of_gaussian (hY'm k) (hlaw k)
    have hi' : Integrable (D' k) P := by
      simp only [hD', Real.exp_sub]; exact hi.div_const _
    refine ⟨hi', ?_⟩
    have h1 := hp.measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (show Integrable (D' k) P from hi')
        (Eventually.of_forall fun _ => (Real.exp_pos _).le), ENNReal.ofReal_eq_one] at h1
    exact h1
  have hD0i : Integrable D0 P ∧ ∫ o, D0 o ∂P = 1 := by
    have hi' : Integrable D0 P := by
      simp only [hD0def, Real.exp_sub]; exact hiY.div_const _
    refine ⟨hi', ?_⟩
    have h1 := hpY.measure_univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (show Integrable D0 P from hi')
        (Eventually.of_forall fun _ => (Real.exp_pos _).le), ENNReal.ofReal_eq_one] at h1
    exact h1
  have hDeq : ∀ k, D k = fun o => E.indicator (D' k) o
      + Eᶜ.indicator (fun _ => Real.exp (-(wn k : ℝ) / 2)) o := fun k => by
    funext o
    by_cases ho : o ∈ E
    · simp [hD, hD', ho]
    · simp [hD, ho, neg_div]
  have hDeeq : De = fun o => E.indicator D0 o
      + Eᶜ.indicator (fun _ => Real.exp (-(w0 : ℝ) / 2)) o := by
    funext o
    by_cases ho : o ∈ E
    · simp [hDe, hD0def, ho]
    · simp [hDe, ho, neg_div]
  have hDi : ∀ k, Integrable (D k) P := fun k => by
    rw [hDeq]; exact ((hD'i k).1.indicator hE0).add ((integrable_const _).indicator hE0.compl)
  have hDei : Integrable De P := by
    rw [hDeeq]; exact (hD0i.1.indicator hE0).add ((integrable_const _).indicator hE0.compl)
  have hL' : Tendsto (fun k => ∫ o, |D' k o - D0 o| ∂P) atTop (𝓝 0) := by
    refine tendsto_integral_abs_sub_of_nonneg (fun k => (hD'i k).1) hD0i.1
      (fun k o => (Real.exp_pos _).le) (fun o => (Real.exp_pos _).le) ?_ ?_
    · filter_upwards [hYl] with o ho
      exact (ho.sub ((NNReal.tendsto_coe.2 hwlim).div_const 2)).rexp
    · simp only [fun k => (hD'i k).2, hD0i.2]; exact tendsto_const_nhds
  have hcw : Tendsto (fun k => Real.exp (-(wn k : ℝ) / 2)) atTop (𝓝 (Real.exp (-(w0 : ℝ) / 2))) :=
    ((NNReal.tendsto_coe.2 hwlim).neg.div_const 2).rexp
  have hL : Tendsto (fun k => ∫ o, |D k o - De o| ∂P) atTop (𝓝 0) := by
    have hb : Tendsto (fun k => ∫ o, |D' k o - D0 o| ∂P
        + |Real.exp (-(wn k : ℝ) / 2) - Real.exp (-(w0 : ℝ) / 2)|) atTop (𝓝 0) := by
      simpa using hL'.add (hcw.sub_const (Real.exp (-(w0 : ℝ) / 2))).abs
    refine squeeze_zero (fun k => integral_nonneg fun o => abs_nonneg _) (fun k => ?_) hb
    have h1 : Integrable (fun o => |D' k o - D0 o|) P := ((hD'i k).1.sub hD0i.1).abs
    refine le_trans (integral_mono ((hDi k).sub hDei).abs (h1.add (integrable_const
      |Real.exp (-(wn k : ℝ) / 2) - Real.exp (-(w0 : ℝ) / 2)|)) fun o => ?_) (le_of_eq ?_)
    · show |D k o - De o| ≤ |D' k o - D0 o| + _
      rw [hDeq, hDeeq]
      by_cases ho : o ∈ E
      · simp [ho]
      · simp only [indicator_of_notMem ho, indicator_of_mem (mem_compl ho), zero_add]
        exact le_add_of_nonneg_left (abs_nonneg _)
    · rw [integral_add' h1 (integrable_const _), integral_const, probReal_univ, one_smul]
  -- the characteristic functions under the ordinary law
  set X : Ω → ℝ := E.indicator fun o => h o φ with hXdef
  have hXm : Measurable X := (hhm φ).indicator hE0
  set M1 : Ω → ℝ := E.indicator fun o => ∫ z, couplingMean κ (v o) (r o) (u o) z * φ z with hM1
  set V11 : Ω → ℝ := E.indicator fun o => flowPair (v o) (r o) φ φ with hV11
  set V12 : ℕ → Ω → ℝ := fun k => E.indicator fun o => flowPair (v o) (r o) φ (cutUp (ns k) ψ)
    with hV12
  have hV0 : ∀ o, 0 ≤ V11 o := fun o => by
    refine indicator_nonneg (fun o ho => ?_) o
    obtain ⟨M, R, hF⟩ := exists_flowTest_testOn φ (hdis o ho)
    rw [← loewnerGreenEnergy_eq_flowPair φ hF]
    exact loewnerGreenEnergy_nonneg (hv o) (hv0 o) (hr o) φ (hdis o ho)
  have hstep : ∀ k, ∃ K : Ω → ℂ, (∀ᵐ o ∂P, ‖K o‖ ≤ 1) ∧
      K = (fun o => cexp (I * (M1 o + V12 k o) - (V11 o : ℂ) / 2)) ∧
      (P.withDensity fun o => ENNReal.ofReal (D k o))[fun o => cexp (I * X o) | G]
        =ᵐ[P.withDensity fun o => ENNReal.ofReal (D k o)] K := fun k => by
    refine ⟨_, Eventually.of_forall fun o => ?_, rfl, ?_⟩
    · rw [Complex.norm_exp]
      have := hV0 o
      simp [Real.exp_le_one_iff]
      linarith
    set Z : Ω → ℝ := E.indicator (Y' k) with hZ
    have hZm : Measurable Z := (hY'm k).indicator hE0
    have hZi : Integrable (fun o => Real.exp (Z o)) P := by
      have h1 : Integrable (fun o => Real.exp (Y' k o)) P :=
        (tilt_of_gaussian (hY'm k) (hlaw k)).1
      refine (h1.add (integrable_const (1 : ℝ))).mono'
        hZm.exp.aestronglyMeasurable (Eventually.of_forall fun o => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      show Real.exp (Z o) ≤ Real.exp (Y' k o) + 1
      by_cases ho : o ∈ E
      · simp [hZ, ho]
      · simp [hZ, ho, (Real.exp_pos (Y' k o)).le]
    have : IsFiniteMeasure (P.withDensity fun o => ENNReal.ofReal (Real.exp (Z o - wn k / 2))) :=
      isFiniteMeasure_withDensity_ofReal (hDi k).hasFiniteIntegral
    refine condExp_tilt_of_condCharFun_ae hG hXm hZm (M1 := M1)
      (M2 := E.indicator fun o => (∫ z, couplingMean κ (v o) (r o) (u o) z * c k z) - a k)
      (V11 := V11) (V12 := V12 k)
      (V22 := E.indicator fun o => flowPair (v o) (r o) (cutUp (ns k) ψ) (cutUp (ns k) ψ))
      (fun s t => ?_) (Eventually.of_forall hV0) hZi _
    set χ : TestOn upperHalfPlaneOpens := s • φ + t • c k with hχ
    have hχc : (χ : ℂ → ℝ) = fun y => s * φ y + t * cutUp (ns k) ψ y := rfl
    have hhχ : ∀ o, h o χ = s * h o φ + t * h o (c k) := fun o => by
      rw [hχ, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have hsplit : (fun o => cexp (I * (s * X o + t * Z o)))
        = E.indicator (cexp (-(I * (t * a k))) • fun o => cexp (I * (h o χ : ℂ)))
          + Eᶜ.indicator (fun _ => (1 : ℂ)) := by
      funext o
      by_cases ho : o ∈ E
      · rw [Pi.add_apply, indicator_of_mem ho, indicator_of_notMem (notMem_compl_iff.2 ho),
          add_zero, Pi.smul_apply, smul_eq_mul, ← Complex.exp_add]
        simp only [hXdef, hZ, indicator_of_mem ho, hY', hhχ]
        congr 1
        push_cast
        ring
      · rw [Pi.add_apply, indicator_of_notMem ho, indicator_of_mem (mem_compl ho), zero_add]
        simp [hXdef, hZ, ho]
    have hei : Integrable (fun o => cexp (I * (h o χ : ℂ))) P :=
      Integrable.of_bound (((Complex.measurable_ofReal.comp (hhm χ)).const_mul I).cexp).aestronglyMeasurable 1 (Eventually.of_forall fun o => by rw [Complex.norm_exp]; simp)
    have h1i : Integrable (E.indicator (cexp (-(I * (t * a k))) •
        fun o => cexp (I * (h o χ : ℂ)))) P := (hei.smul _).indicator hE0
    have h2i : Integrable (Eᶜ.indicator fun _ : Ω => (1 : ℂ)) P :=
      (integrable_const _).indicator hE0.compl
    have h2c : P[Eᶜ.indicator fun _ : Ω => (1 : ℂ) | G] = Eᶜ.indicator fun _ => (1 : ℂ) :=
      condExp_of_stronglyMeasurable hG (stronglyMeasurable_const.indicator hE.compl) h2i
    rw [hsplit]
    filter_upwards [condExp_add h1i h2i G, condExp_indicator (hei.smul (cexp (-(I * (t * a k))))) hE,
      condExp_smul (μ := P) (cexp (-(I * (t * a k)))) (fun o => cexp (I * (h o χ : ℂ))) G,
      hc χ] with o e1 e2 e3 e4
    rw [e1, Pi.add_apply, h2c, e2]
    by_cases ho : o ∈ E
    swap
    · rw [indicator_of_notMem ho, indicator_of_mem (mem_compl ho), zero_add]
      simp [hM1, hV11, hV12, ho]
    obtain ⟨M, R, hFψ⟩ := hflow o ho
    obtain ⟨M', R', hFφ⟩ := exists_flowTest_testOn φ (hdis o ho)
    have hFc : FlowTest (v o) (r o) (cutUp (ns k) ψ) M (max R R') :=
      (hFψ.cutUp (ns k) hψ).mono_radius (le_max_left _ _)
    have hFφ' := hFφ.mono_radius (le_max_right R R')
    have hFtc : FlowTest (v o) (r o) (fun y => t * cutUp (ns k) ψ y)
        (|t| * M + M) (max R R') := by
      have h0 := hFc.lin hFc t
      refine ⟨hFc.cont.const_mul t, fun y => ?_, fun y hy => hFc.supp y (right_ne_zero_of_mul hy),
        fun y hy hn => by simp [hFc.hull y hy hn], hFc.R0⟩
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hFc.bound y) (abs_nonneg _)).trans
        (le_add_of_nonneg_right hFc.M0)
    have hFχ : FlowTest (v o) (r o) χ (|s| * M' + (|t| * M + M)) (max R R') := by
      rw [hχc]; exact hFφ'.lin hFtc s
    have hdχ : Disjoint (tsupport χ) (fwdHull (v o) (r o)) := by
      refine disjoint_left.2 fun y hy hK => ?_
      have hsub : tsupport (χ : ℂ → ℝ) ⊆ tsupport (φ : ℂ → ℝ) ∪ tsupport (c k : ℂ → ℝ) := by
        refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport _).union (isClosed_tsupport _))
        by_contra hn
        rw [mem_union, not_or] at hn
        apply hx
        rw [hχc]
        have h1 : φ x = 0 := image_eq_zero_of_notMem_tsupport hn.1
        have h2 : cutUp (ns k) ψ x = 0 := image_eq_zero_of_notMem_tsupport (f := (c k : ℂ → ℝ)) hn.2
        show s * φ x + t * cutUp (ns k) ψ x = 0
        rw [h1, h2, mul_zero, mul_zero, add_zero]
      rcases hsub hy with hy | hy
      · exact disjoint_left.1 (hdis o ho) hy hK
      · have hyH : y ∈ QuantumZipper.H := (c k).tsupport_subset hy
        have hsub2 : tsupport (c k : ℂ → ℝ) ⊆ tsupport ψ :=
          closure_mono fun x hx => Function.mem_support.2 fun h0 =>
          Function.mem_support.1 hx (show cutUp (ns k) ψ x = 0 by simp [cutUp, h0])
        have : Disjoint (tsupport ψ) (fwdHull (v o) (r o)) := hflowd o ho
        exact disjoint_left.1 this (hsub2 hy) hK
    have hcm : ∫ z, couplingMean κ (v o) (r o) (u o) z * χ z
        = s * (∫ z, couplingMean κ (v o) (r o) (u o) z * φ z)
          + t * ∫ z, couplingMean κ (v o) (r o) (u o) z * c k z := by
      have hdc : Disjoint (tsupport (c k)) (fwdHull (v o) (r o)) :=
        (hflowd o ho).mono_left (closure_mono fun x hx => Function.mem_support.2 fun h0 =>
          Function.mem_support.1 hx (show cutUp (ns k) ψ x = 0 by simp [cutUp, h0]))
      have i1 := integrable_couplingMean_mul_cont (κ := κ) (hv o) (hr o) (hu o) φ (hdis o ho)
      have i2 := integrable_couplingMean_mul_cont (κ := κ) (hv o) (hr o) (hu o) (c k) hdc
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (i1.const_mul s) (i2.const_mul t)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      show couplingMean κ (v o) (r o) (u o) z * (s * φ z + t * c k z) = _
      ring
    have hen : loewnerGreenEnergy (v o) (r o) χ
        = s ^ 2 * flowPair (v o) (r o) φ φ + 2 * s * t * flowPair (v o) (r o) φ (cutUp (ns k) ψ)
          + t ^ 2 * flowPair (v o) (r o) (cutUp (ns k) ψ) (cutUp (ns k) ψ) := by
      rw [loewnerGreenEnergy_eq_flowPair χ hFχ, hχc,
        flowPair_quad hFφ' hFtc (hv o) (hr o) s, flowPair_const_mul_right,
        flowPair_const_mul_right, flowPair_const_mul_left]
      ring
    rw [indicator_of_mem ho, indicator_of_notMem (notMem_compl_iff.2 ho), add_zero, e3,
      Pi.smul_apply, e4 ho hdχ, smul_eq_mul, ← Complex.exp_add]
    simp only [hM1, hV11, hV12, indicator_of_mem ho, hcm, hen]
    congr 1
    push_cast
    ring
  choose K hKb hKe hKc using hstep
  -- the limit
  have hlim := condExp_withDensity_of_tendsto (P := P) hG (D := D) (E := De)
    (fun k => ((hY'm k).indicator hE0 |>.sub_const _).exp)
    ((hYm.indicator hE0).sub_const _).exp hDi hDei (fun k o => Real.exp_pos _)
    (fun o => (Real.exp_pos _).le) hL (f := fun o => cexp (I * X o))
    ((Complex.measurable_ofReal.comp hXm).const_mul I).cexp
    (fun o => by rw [Complex.norm_exp]; simp) (K := K)
    (H := fun o => cexp (I * (M1 o + E.indicator (fun o => flowPair (v o) (r o) φ ψ) o)
      - (V11 o : ℂ) / 2)) hKb hKc (Eventually.of_forall fun o => by
      simp only [hKe]
      have h12 : Tendsto (fun k => V12 k o) atTop
          (𝓝 (E.indicator (fun o => flowPair (v o) (r o) φ ψ) o)) := by
        by_cases ho : o ∈ E
        swap
        · simp [hV12, ho]
        obtain ⟨M, R, hFψ⟩ := hflow o ho
        obtain ⟨M', R', hFφ⟩ := exists_flowTest_testOn φ (hdis o ho)
        simp only [hV12, indicator_of_mem ho]
        exact (tendsto_flowPair_cutUp_right hFφ hψ hFψ φ.hasCompactSupport (hv o) (hr o)).comp
          hns.tendsto_atTop
      exact (((((Complex.continuous_ofReal.tendsto _).comp h12).const_add _).const_mul I).sub_const
        _).cexp)
  -- transfer to the tilt of the limit
  have : IsFiniteMeasure (P.withDensity fun o => ENNReal.ofReal (De o)) :=
    isFiniteMeasure_withDensity_ofReal hDei.hasFiniteIntegral
  have : IsFiniteMeasure (P.withDensity fun o => ENNReal.ofReal (D0 o)) := by
    exact isFiniteMeasure_withDensity_ofReal hD0i.1.hasFiniteIntegral
  have hres : (P.withDensity fun o => ENNReal.ofReal (D0 o)).restrict E
      = (P.withDensity fun o => ENNReal.ofReal (De o)).restrict E := by
    rw [restrict_withDensity hE0, restrict_withDensity hE0]
    refine withDensity_congr_ae ((ae_restrict_iff' hE0).2 (Eventually.of_forall fun o ho => ?_))
    simp only [hD0def, hDe, indicator_of_mem ho]
  have htr := condExp_eq_of_restrict_eq hG hE hres (f := fun o => cexp (I * (h o φ : ℂ)))
    ((Complex.measurable_ofReal.comp (hhm φ)).const_mul I).cexp
    (fun o => by rw [Complex.norm_exp]; simp)
  have hind : ∀ᵐ o ∂(P.withDensity fun o => ENNReal.ofReal (De o)), o ∈ E →
      ((P.withDensity fun o => ENNReal.ofReal (De o))[fun o => cexp (I * (h o φ : ℂ)) | G]) o
        = ((P.withDensity fun o => ENNReal.ofReal (De o))[fun o => cexp (I * X o) | G]) o := by
    set Q := P.withDensity fun o => ENNReal.ofReal (De o) with hQ
    have i1 : Integrable (fun o => cexp (I * (h o φ : ℂ))) Q :=
      Integrable.of_bound (((Complex.measurable_ofReal.comp (hhm φ)).const_mul I).cexp).aestronglyMeasurable 1 (Eventually.of_forall fun o => by rw [Complex.norm_exp]; simp)
    have i2 : Integrable (fun o => cexp (I * X o)) Q :=
      Integrable.of_bound (((Complex.measurable_ofReal.comp hXm).const_mul I).cexp).aestronglyMeasurable 1 (Eventually.of_forall fun o => by rw [Complex.norm_exp]; simp)
    have e : E.indicator (fun o => cexp (I * (h o φ : ℂ))) = E.indicator fun o => cexp (I * X o) :=
      indicator_congr fun o ho => by simp [hXdef, ho]
    filter_upwards [condExp_indicator i1 hE, condExp_indicator i2 hE] with o h1 h2 ho
    rw [e] at h1
    have := h1.symm.trans h2
    rwa [indicator_of_mem ho, indicator_of_mem ho] at this
  have hfinal : ∀ᵐ o ∂(P.withDensity fun o => ENNReal.ofReal (D0 o)).restrict E,
      ((P.withDensity fun o => ENNReal.ofReal (D0 o))[fun o => cexp (I * (h o φ : ℂ)) | G]) o
        = cexp (I * ((∫ z, couplingMean κ (v o) (r o) (u o) z * φ z : ℝ)
              + (flowPair (v o) (r o) φ ψ : ℝ))
            - (loewnerGreenEnergy (v o) (r o) φ : ℂ) / 2) := by
    have h1 := (ae_restrict_iff' hE0).2 htr
    rw [hres] at h1 ⊢
    filter_upwards [h1, ae_restrict_of_ae hind, ae_restrict_of_ae hlim, ae_restrict_mem hE0]
      with o e1 e2 e3 ho
    rw [e1, e2 ho, e3]
    obtain ⟨M', R', hFφ⟩ := exists_flowTest_testOn φ (hdis o ho)
    simp only [hM1, hV11, indicator_of_mem ho, loewnerGreenEnergy_eq_flowPair φ hFφ]
  exact (ae_restrict_iff' hE0).1 hfinal

end IGBlueprint.PrintedIV.R4A
