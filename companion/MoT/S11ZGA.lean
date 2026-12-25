import MoT.Anc11Def
import MoT.S03F2C
import MoT.S03F1J

/-!
# 11.Zg, part A: the germ of the whole-plane field is trivial

Every pairing `(G, φ)` is the `L²` limit of pairings `(G, χ)` which are not correlated with the field on a
small disk about `0` (`exists_cut`): subtract `-Δ(λ u)/2π` with `u` the potential of `φ` and `λ` a logarithmic
cutoff, whose energy is small. So a germ event does not change the characters of the field (`char_germ`),
hence not its law, and has probability `0` or `1`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovHarm
open LQGMetric.MarkovGermVer
open QuantumZipper.GermZeroOne (IsTrivialSigma)
open scoped NNReal ENNReal Real Classical RealInnerProductSpace

namespace MoT.S11ZG

open MoT.S03F1 MoT.S03F2 MoT.Anc

/-- the unit disk as a window -/
def oneW : Window := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩

theorem oneW_bdd : Bornology.IsBounded (oneW : Set ℂ) := Metric.isBounded_ball

theorem oneW_circ : circ (oneW : Set ℂ) = 0 := by
  have h : ∀ᵐ w ∂circ, w ∉ (oneW : Set ℂ) := by
    filter_upwards [ae_circ] with w hw h
    have : ‖w‖ < 1 := by simpa [oneW] using h
    linarith
  simpa [ae_iff] using h

/-- variance of `(G, -Δf/2π)` -/
theorem pair_lp_self (f : zsSub (oneW : Set ℂ)) :
    pair (pinKer kerC circ) (lp f) (lp f) = (2 * π)⁻¹ * ∫ z in (oneW : Set ℂ), ‖fderiv ℝ f.1 z‖ ^ 2 := by
  have hs : ContDiff ℝ 1 f.1 := f.2.1.of_le (by exact_mod_cast le_top)
  have hi : Integrable fun z => ‖fderiv ℝ f.1 z‖ ^ 2 := integrable_norm_fderiv_sq f.2.1 f.2.2.1
  rw [pair_pin_lp circ_isPin oneW_circ, ← rz_inner oneW_bdd (lp f) f.2, rz_lp oneW_bdd,
    real_inner_self_eq_norm_sq, norm_gradFeat_sq hs hi.integrableOn]
  rfl

/-- the potential of `φ` for the pinned kernel, in the unit disk -/
def upot (φ : PlaneTest) (z : ℂ) : ℝ := logPot φ z + ∫ w, Real.posLog ‖w‖ * φ w

theorem upot_smooth (φ : PlaneTest) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (upot φ) :=
  (contDiff_logPot φ).add contDiff_const

theorem int_kerC (φ : PlaneTest) (z : ℂ) : Integrable fun w => kerC z w * φ w := by
  have h := φ.hasCompactSupport.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ)
    φ.continuous locallyIntegrable_log_norm z
  have h2 : Integrable fun w => φ w * Real.log ‖z - w‖ := h
  refine h2.neg.congr (Eventually.of_forall fun w => ?_)
  simp only [Pi.neg_apply, kerC]; ring

theorem pair_small (φ ψ : PlaneTest) (h : ∀ z, 1 ≤ ‖z‖ → ψ z = 0) :
    pair (pinKer kerC circ) φ ψ = ∫ x, ψ x * upot φ x := by
  rw [pair_symm (ker_pin circ_isPin)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change ∫ w, pinKer kerC circ z w * ψ z * φ w = ψ z * upot φ z
  by_cases hz : 1 ≤ ‖z‖
  · simp [h z hz]
  have hz0 : Real.posLog ‖z‖ = 0 := by
    rw [Real.posLog_eq_zero_iff, abs_norm]; exact (not_le.1 hz).le
  have hi : Integrable fun w => Real.posLog ‖w‖ * φ w :=
    ((Real.continuous_posLog.comp continuous_norm).mul φ.continuous).integrable_of_hasCompactSupport
      φ.hasCompactSupport.mul_left
  have e : ∀ w, pinKer kerC circ z w * ψ z * φ w =
      ψ z * (kerC z w * φ w + Real.posLog ‖w‖ * φ w) := fun w => by
    rw [pinKer_circ, hz0]; ring
  simp only [e]
  rw [integral_const_mul, integral_add (int_kerC φ z) hi]
  rfl

/-- energy of a function which is cut off logarithmically -/
theorem cut_energy {u : ℂ → ℝ} (hu : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) u) {M : ℝ}
    (hM : ∀ z, ‖z‖ ≤ 1 → |u z| ≤ M ∧ ‖fderiv ℝ u z‖ ≤ M) {r R : ℝ} (hr : 0 < r) (hR : 2 * r < R)
    (hR1 : R ≤ 1) :
    ∫ z in (oneW : Set ℂ), ‖fderiv ℝ (fun x => logInf r R x * u x) z‖ ^ 2 ≤
      2 * M ^ 2 * (π * R ^ 2) + 2 * M ^ 2 * (2 * π * logCutoffConst ^ 2 / Real.log (R / (2 * r))) := by
  have hls := contDiff_logInf hr hR
  have hlc := hasCompactSupport_logInf hr hR
  have d1 {g : ℂ → ℝ} (hg : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g) (z : ℂ) : DifferentiableAt ℝ g z :=
    (hg.differentiable (by simp)).differentiableAt
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 (by simp)).1
  have hB : IntegrableOn (fun _ : ℂ => 2 * M ^ 2) (Metric.closedBall 0 R) :=
    integrableOn_const measure_closedBall_lt_top.ne
  have hL := integrable_norm_fderiv_sq hls hlc
  have hpt : ∀ z, ‖fderiv ℝ (fun x => logInf r R x * u x) z‖ ^ 2 ≤
      (Metric.closedBall (0 : ℂ) R).indicator (fun _ => 2 * M ^ 2) z +
        2 * M ^ 2 * ‖fderiv ℝ (logInf r R) z‖ ^ 2 := fun z => by
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R
    · rw [indicator_of_mem hz]
      have hz' : ‖z‖ ≤ R := by simpa using hz
      obtain ⟨h1, h2⟩ := hM z (hz'.trans hR1)
      have h3 := norm_fderiv_lam_mul_sq_le (d1 hls z) (d1 hu z)
        (by have := logInf_mem_Icc r R z; rw [abs_le]; constructor <;> linarith [this.1, this.2])
      have h4 : ‖fderiv ℝ u z‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      have h5 : u z ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h6 := mul_le_mul_of_nonneg_right h5 (sq_nonneg ‖fderiv ℝ (logInf r R) z‖)
      nlinarith
    · have h0 : fderiv ℝ (fun x => logInf r R x * u x) z = 0 := by
        have ho : (Metric.closedBall (0 : ℂ) R)ᶜ ∈ 𝓝 z := Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz
        have : (fun x => logInf r R x * u x) =ᶠ[𝓝 z] fun _ => 0 := by
          filter_upwards [ho] with x hx
          have hx' : R ≤ ‖x‖ := by
            have : ¬ ‖x‖ ≤ R := by simpa using hx
            exact (not_le.1 this).le
          rw [logInf_eq_zero hr hR hx', zero_mul]
        rw [this.fderiv_eq]; simp
      rw [h0, indicator_of_notMem hz]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      positivity
  have hI : Integrable ((Metric.closedBall (0 : ℂ) R).indicator fun _ => 2 * M ^ 2) :=
    (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2 hB
  have hF := integrable_norm_fderiv_sq (hls.mul hu) (hlc.mul_right (f' := u))
  calc _ ≤ ∫ z, ‖fderiv ℝ (fun x => logInf r R x * u x) z‖ ^ 2 :=
        setIntegral_le_integral hF (Eventually.of_forall fun _ => sq_nonneg _)
    _ ≤ ∫ z, ((Metric.closedBall (0 : ℂ) R).indicator (fun _ => 2 * M ^ 2) z +
        2 * M ^ 2 * ‖fderiv ℝ (logInf r R) z‖ ^ 2) :=
        integral_mono hF (hI.add (hL.const_mul _)) hpt
    _ = 2 * M ^ 2 * (π * R ^ 2) + 2 * M ^ 2 * ∫ z, ‖fderiv ℝ (logInf r R) z‖ ^ 2 := by
        rw [integral_add hI (hL.const_mul _), integral_const_mul,
          integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
          measureReal_def, Complex.volume_closedBall]
        simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by linarith : (0:ℝ) ≤ R),
          smul_eq_mul]
        simp; ring
    _ ≤ _ := by
        gcongr
        exact integral_norm_fderiv_logInf_sq_le hr hR

/-- **Every pairing is close to one which is not correlated with the field near `0`.** -/
theorem exists_cut (φ : PlaneTest) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ χ : PlaneTest, pair (pinKer kerC circ) (φ - χ : PlaneTest) (φ - χ : PlaneTest) < ε ∧
      ∀ ψ : PlaneTest, (∀ z, ρ ≤ ‖z‖ → ψ z = 0) → pair (pinKer kerC circ) χ ψ = 0 := by
  have hu := upot_smooth φ
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ z, ‖z‖ ≤ 1 → |upot φ z| ≤ M ∧ ‖fderiv ℝ (upot φ) z‖ ≤ M := by
    obtain ⟨a, ha⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hu.continuous.continuousOn
    obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      (hu.continuous_fderiv (by simp)).continuousOn
    exact ⟨max a b, fun z hz => ⟨(ha z (by simpa using hz)).trans (le_max_left _ _),
      (hb z (by simpa using hz)).trans (le_max_right _ _)⟩⟩
  -- the bound with `r = R²/2`
  have hlim : Tendsto (fun R : ℝ => (2 * π)⁻¹ * (2 * M ^ 2 * (π * R ^ 2) +
      2 * M ^ 2 * (2 * π * logCutoffConst ^ 2 / Real.log (R / (2 * (R ^ 2 / 2)))))) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ => R ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun R : ℝ => R ^ 2) (𝓝 0) (𝓝 (0 ^ 2)) := (continuous_pow 2).tendsto 0
      rw [zero_pow two_ne_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun R : ℝ => 2 * π * logCutoffConst ^ 2 / Real.log (R / (2 * (R ^ 2 / 2))))
        (𝓝[>] 0) (𝓝 0) := by
      refine Tendsto.div_atTop tendsto_const_nhds (Real.tendsto_log_atTop.comp ?_)
      refine tendsto_inv_nhdsGT_zero.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with R hR
      have : R ≠ 0 := ne_of_gt hR
      field_simp
    simpa using (((h1.const_mul π).const_mul (2 * M ^ 2)).add (h2.const_mul (2 * M ^ 2))).const_mul (2 * π)⁻¹
  obtain ⟨R, hRε, hR0, hR1⟩ := ((hlim.eventually (gt_mem_nhds hε)).and
    (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hr : 0 < R ^ 2 / 2 := by positivity
  have hrR : 2 * (R ^ 2 / 2) < R := by nlinarith
  have hf : (fun x => logInf (R ^ 2 / 2) R x * upot φ x) ∈ zsSub (oneW : Set ℂ) := by
    refine ⟨(contDiff_logInf hr hrR).mul hu, (hasCompactSupport_logInf hr hrR).mul_right, ?_⟩
    refine (closure_minimal (fun x hx => ?_) Metric.isClosed_closedBall).trans
      (Metric.closedBall_subset_ball (x := (0 : ℂ)) hR1)
    by_contra h
    have h' : R ≤ ‖x‖ := by
      have : ¬ ‖x‖ ≤ R := by simpa using h
      exact (not_le.1 this).le
    exact hx (by simp only [logInf_eq_zero hr hrR h', zero_mul])
  set f : zsSub (oneW : Set ℂ) := ⟨_, hf⟩ with hfd
  refine ⟨2 * (R ^ 2 / 2), by positivity, φ - lp f, ?_, fun ψ hψ => ?_⟩
  · rw [show φ - (φ - lp f) = lp f from sub_sub_cancel _ _, pair_lp_self]
    refine lt_of_le_of_lt ?_ hRε
    exact mul_le_mul_of_nonneg_left (cut_energy hu hM hr hrR hR1.le) (by positivity)
  · have hK := ker_pin circ_isPin
    have h1 := pair_add_left hK (φ - lp f) (lp f) ψ
    rw [sub_add_cancel] at h1
    have h2 : pair (pinKer kerC circ) φ ψ = pair (pinKer kerC circ) (lp f) ψ := by
      rw [pair_small φ ψ fun z hz => hψ z (by linarith), pair_pin_lp circ_isPin oneW_circ]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      change ψ z * upot φ z = ψ z * (logInf (R ^ 2 / 2) R z * upot φ z)
      by_cases hz : 2 * (R ^ 2 / 2) ≤ ‖z‖
      · rw [hψ z hz, zero_mul, zero_mul]
      · rw [logInf_eq_one hr hrR (not_le.1 hz).le, one_mul]
    linarith

/-! ## The germ and the law -/

/-- the whole-plane field pinned on the unit circle -/
abbrev plane0 : Measure PlaneField := gaussField ⊤ (pinKer kerC circ)

theorem plane0_gauss : IsGauss ⊤ (pinKer kerC circ) plane0 id :=
  isGauss_id.2 (isGaussField_pin_aux .plane circ_isPin)

theorem ballWin_le (U : Window) (r : ℝ) : ballWin U r ≤ U := fun _ hz => (interior_subset hz).2

theorem near_eval {U : Window} (r : ℝ) (h : Fld U) (ψ : Test (ballWin U r)) :
    near r h ψ = h (asTest U ψ) := restrict_eval (ballWin_le U r) h ψ

theorem measurable_near {U : Window} (r : ℝ) : Measurable (near r : Fld U → Fld (ballWin U r)) :=
  Lib.N2_3R.measurable_restrictField (ballWin_le U r)

theorem asTest_off {U : Window} {r : ℝ} (ψ : Test (ballWin U r)) {z : ℂ} (hz : r ≤ ‖z‖) :
    asTest U ψ z = 0 := by
  rw [asTest_apply (ballWin_le U r)]
  refine test_off ψ fun h => ?_
  have : ‖z‖ < r := by simpa using (interior_subset h).1
  linarith

/-- a pairing not correlated with the field on radius `ρ` is independent of it -/
theorem indep_near {ρ : ℝ} {χ : PlaneTest}
    (h : ∀ ψ : PlaneTest, (∀ z, ρ ≤ ‖z‖ → ψ z = 0) → pair (pinKer kerC circ) χ ψ = 0) :
    IndepFun (fun g : PlaneField => g χ) (near ρ) plane0 := by
  have H := isGauss_iff_gau.1 plane0_gauss
  have hK := ker_pin circ_isPin
  have hgp : IsGaussianProcess (fun (x : Unit ⊕ Test (ballWin ⊤ ρ)) (g : PlaneField) =>
      Sum.elim (fun (_ : Unit) (g : PlaneField) => g χ)
        (fun (ψ : Test (ballWin ⊤ ρ)) (g : PlaneField) => near ρ g ψ) x g) plane0 := by
    refine ((H.gaussian hK).comp_right fun x : Unit ⊕ Test (ballWin ⊤ ρ) =>
      (⟨Sum.elim (fun _ => χ) (fun ψ => asTest ⊤ ψ) x, trivial⟩ : (⊤ : Submodule ℝ PlaneTest))).congr ?_
    rintro (_ | ψ)
    · exact ae_eq_refl _
    · exact Eventually.of_forall fun g => (near_eval ρ g ψ).symm
  have hi : IndepFun (fun (g : PlaneField) (_ : Unit) => g χ)
      (fun (g : PlaneField) (ψ : Test (ballWin ⊤ ρ)) => near ρ g ψ) plane0 := by
    refine IsGaussianProcess.indepFun_of_covariance_eq_zero hgp
      (fun _ => (measurable_eval χ).aemeasurable)
      (fun ψ => ((measurable_eval ψ).comp (measurable_near ρ)).aemeasurable) fun _ ψ => ?_
    simp only [near_eval]
    exact (H.cov hK (φ := χ) (ψ := asTest ⊤ ψ) trivial trivial).trans
      (h _ fun z hz => asTest_off ψ hz)
  rw [IndepFun_iff_Indep] at hi ⊢
  refine indep_of_indep_of_le_right (indep_of_indep_of_le_left hi ?_) (comap_field_le _)
  refine Measurable.comap_le ?_
  exact (measurable_pi_apply ()).comp
    (comap_measurable (fun (g : PlaneField) (_ : Unit) => g χ))

/-- the germ at `0` of a field -/
@[instance_reducible] def germ (U : Window) : MeasurableSpace (Fld U) :=
  ⨅ δ : {δ : ℝ // 0 < δ}, MeasurableSpace.comap (near δ.1) inferInstance

theorem germ_meas {U : Window} {A : Set (Fld U)} (hA : MeasurableSet[germ U] A) : MeasurableSet A :=
  (measurable_near (U := U) 1).comap_le _ (MeasurableSpace.measurableSet_iInf.1 hA ⟨1, one_pos⟩)

theorem integrable_cis {U : Window} (φ : Test U) (μ : Measure (Fld U)) [IsFiniteMeasure μ] :
    Integrable (fun g : Fld U => cis (g φ)) μ :=
  Integrable.of_bound (continuous_cis.measurable.comp (measurable_eval φ)).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => (norm_cis _).le)

/-- a germ event does not change the characters -/
theorem char_germ {A : Set PlaneField} (hA : MeasurableSet[germ ⊤] A) (φ : PlaneTest) :
    ∫ g in A, cis (g φ) ∂plane0 = plane0.real A • ∫ g, cis (g φ) ∂plane0 := by
  have H := isGauss_iff_gau.1 plane0_gauss
  have hK := ker_pin circ_isPin
  have hAm : MeasurableSet A := germ_meas hA
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨ρ, hρ, χ, h1, h2⟩ := exists_cut φ (ε := (ε / 2) ^ 2) (by positivity)
  -- independence
  have hAρ : MeasurableSet[MeasurableSpace.comap (near ρ) inferInstance] A :=
    MeasurableSpace.measurableSet_iInf.1 hA ⟨ρ, hρ⟩
  have e0 : ∫ g in A, cis (g χ) ∂plane0 = plane0.real A • ∫ g, cis (g χ) ∂plane0 := by
    have hi := indep_near h2
    rw [IndepFun_iff_Indep] at hi
    exact hi.symm.setIntegral_eq_smul (measurable_near ρ).comap_le (measurable_eval χ).aemeasurable hAρ
      continuous_cis.aestronglyMeasurable
  -- the error
  have hd : ∫ g : PlaneField, |g φ - g χ| ∂plane0 ≤ ε / 2 := by
    have m := H.memLp hK (φ := φ - χ) trivial
    have hsq := H.sq hK (φ := φ - χ) trivial
    have hv := variance_nonneg (fun g : PlaneField => |g (φ - χ)|) plane0
    have m' : MemLp (fun g : PlaneField => |g (φ - χ)|) 2 plane0 := m.abs
    rw [variance_eq_sub m'] at hv
    simp only [Pi.pow_apply, sq_abs] at hv
    have hs : ∫ g : PlaneField, g (φ - χ) ^ 2 ∂plane0 < (ε / 2) ^ 2 := by
      have := h1; rw [← hsq] at this; exact this
    have : (∫ g : PlaneField, |g (φ - χ)| ∂plane0) ^ 2 ≤ (ε / 2) ^ 2 := by linarith
    have := abs_le_of_sq_le_sq' this (by positivity)
    simpa only [map_sub] using this.2
  have hdi : Integrable (fun g : PlaneField => |g φ - g χ|) plane0 := by
    have m := (H.memLp hK (φ := φ - χ) trivial).integrable one_le_two
    simpa only [id, map_sub] using m.abs
  have hb (B : Set PlaneField) : ‖∫ g in B, cis (g φ) ∂plane0 - ∫ g in B, cis (g χ) ∂plane0‖ ≤ ε / 2 := by
    rw [← integral_sub (integrable_cis φ _) (integrable_cis χ _)]
    refine (norm_integral_le_integral_norm _).trans (le_trans ?_ hd)
    refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      hdi.integrableOn (Eventually.of_forall fun g => norm_cis_sub_le _ _)) ?_
    exact setIntegral_le_integral hdi (Eventually.of_forall fun _ => abs_nonneg _)
  have hb1 := hb A
  have hb2 := hb univ
  rw [setIntegral_univ, setIntegral_univ] at hb2
  have hP : plane0.real A ≤ 1 := measureReal_le_one
  have e : ∫ g in A, cis (g φ) ∂plane0 - plane0.real A • ∫ g, cis (g φ) ∂plane0 =
      (∫ g in A, cis (g φ) ∂plane0 - ∫ g in A, cis (g χ) ∂plane0) -
        plane0.real A • (∫ g, cis (g φ) ∂plane0 - ∫ g, cis (g χ) ∂plane0) := by
    rw [e0, smul_sub]; ring
  rw [e, zero_add]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg measureReal_nonneg]
  have := mul_le_mul hP hb2 (norm_nonneg _) zero_le_one
  linarith

/-- **The germ of the whole-plane field is trivial.** -/
theorem germ_plane0 : IsTrivialSigma (germ ⊤) plane0 := by
  intro A hA
  have hAm : MeasurableSet A := germ_meas hA
  have hf : IsFiniteMeasure (plane0 A • plane0) := Measure.smul_finite _ (measure_ne_top _ _)
  have h : plane0.restrict A = plane0 A • plane0 := by
    refine fld_law_ext fun φ => ?_
    rw [char_germ hA φ, integral_smul_measure]
    rfl
  have h1 := congrArg (fun μ : Measure PlaneField => μ Aᶜ) h
  simp only [Measure.restrict_apply hAm.compl, compl_inter_self, measure_empty, Measure.smul_apply,
    smul_eq_mul] at h1
  rcases mul_eq_zero.1 h1.symm with h2 | h2
  · exact Or.inl h2
  · exact Or.inr ((prob_compl_eq_zero_iff hAm).1 h2)

end MoT.S11ZG
