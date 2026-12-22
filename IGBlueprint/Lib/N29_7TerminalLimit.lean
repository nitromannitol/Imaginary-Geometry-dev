import IGBlueprint.DiskMean
import IGBlueprint.Lib.N22_1GreenPush

/-!
The conditional law of one coordinate of a field, obtained as the limit of the
conditionally Gaussian laws given an increasing family of observations. This is
the probabilistic core of the terminal field of node 29.7.
-/

namespace IGBlueprint.Lib.N29_7.Limit

open MeasureTheory ProbabilityTheory Filter Set Topology QuantumZipper
open scoped ENNReal NNReal Real FourierTransform
open IGBlueprint IGBlueprint.Lib

/-! ### Scaling of the zero boundary covariance -/

theorem dualNormSq_ofReal_smul (D : Set ℂ) (V : Set (ℂ → ℝ)) (μ : Measure ℂ) {a : ℝ}
    (ha : 0 ≤ a) :
    dualNormSq D V (ENNReal.ofReal a • μ) = ENNReal.ofReal (a ^ 2) * dualNormSq D V μ := by
  unfold dualNormSq
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun f => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_congr fun _ => ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal ha, smul_eq_mul, mul_pow, mul_div_assoc,
    ENNReal.ofReal_mul (sq_nonneg a)]

theorem dualCov_ofReal_smul (D : Set ℂ) (V : Set (ℂ → ℝ)) (μ ν : Measure ℂ) {a : ℝ}
    (ha : 0 ≤ a) :
    dualCov D V (ENNReal.ofReal a • μ) (ENNReal.ofReal a • ν) = a ^ 2 * dualCov D V μ ν := by
  unfold dualCov
  rw [← smul_add, dualNormSq_ofReal_smul D V _ ha, dualNormSq_ofReal_smul D V _ ha,
    dualNormSq_ofReal_smul D V _ ha]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg a)]
  ring

theorem testMeas_smul_nonneg (f : ℂ → ℝ) {c : ℝ} (hc : 0 ≤ c) :
    testMeasPos (c • f) = ENNReal.ofReal c • testMeasPos f ∧
      testMeasNeg (c • f) = ENNReal.ofReal c • testMeasNeg f := by
  constructor
  · unfold testMeasPos
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext z
    simp [ENNReal.ofReal_mul hc]
  · unfold testMeasNeg
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext z
    simp [← ENNReal.ofReal_mul hc]

theorem testMeas_smul_neg (f : ℂ → ℝ) {c : ℝ} (hc : 0 ≤ -c) :
    testMeasPos (c • f) = ENNReal.ofReal (-c) • testMeasNeg f ∧
      testMeasNeg (c • f) = ENNReal.ofReal (-c) • testMeasPos f := by
  constructor
  · unfold testMeasPos testMeasNeg
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext z
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul hc, neg_mul_neg]
  · unfold testMeasPos testMeasNeg
    rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    funext z
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← ENNReal.ofReal_mul hc, neg_mul]

theorem zeroGFFTestCov_smul_any (V : Set ℂ) (f : ℂ → ℝ) (c : ℝ) :
    zeroGFFTestCov V (c • f) (c • f) = c ^ 2 * zeroGFFTestCov V f f := by
  unfold zeroGFFTestCov
  rcases le_total 0 c with hc | hc
  · rw [(testMeas_smul_nonneg f hc).1, (testMeas_smul_nonneg f hc).2]
    simp only [dualCov_ofReal_smul _ _ _ _ hc]
    ring
  · have hc' : 0 ≤ -c := neg_nonneg.2 hc
    rw [(testMeas_smul_neg f hc').1, (testMeas_smul_neg f hc').2]
    simp only [dualCov_ofReal_smul _ _ _ _ hc']
    ring

/-! ### Completed and plain observation fields -/

theorem condExp_readSigma_comap {Ω H E : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace H]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → H} (hF : Measurable F) (f : Ω → E)
    (hf : Integrable f P) :
    condExp (readSigma P F) P f =ᵐ[P] condExp (MeasurableSpace.comap F inferInstance) P f := by
  have hle : readSigma P F ≤ mΩ := MeasurableSpace.generateFrom_le fun _ h => h.1
  have hco : MeasurableSpace.comap F inferInstance ≤ readSigma P F := by
    rintro s ⟨S, hS, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨hF hS, F ⁻¹' S, ⟨S, hS, rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩
  have hcom : MeasurableSpace.comap F inferInstance ≤ mΩ := hF.comap_le
  have hsub (s : Set Ω) (hs : MeasurableSet[readSigma P F] s) : ∃ B : Set Ω,
      MeasurableSet[MeasurableSpace.comap F inferInstance] B ∧ s =ᵐ[P] B := by
    refine MeasurableSpace.generateFrom_induction _ (fun s _ => ∃ B : Set Ω,
      MeasurableSet[MeasurableSpace.comap F inferInstance] B ∧ s =ᵐ[P] B) ?_ ?_ ?_ ?_ s hs
    · rintro t ⟨_, B, hB, h⟩ _
      exact ⟨B, hB, h.mono fun x hx => propext hx⟩
    · exact ⟨∅, @MeasurableSet.empty Ω (MeasurableSpace.comap F inferInstance), ae_eq_refl _⟩
    · rintro t _ ⟨B, hB, h⟩
      exact ⟨Bᶜ, hB.compl, h.compl⟩
    · intro t _ ht
      choose B hB h using ht
      exact ⟨⋃ i, B i, MeasurableSet.iUnion hB, EventuallyEq.countable_iUnion h⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq hle hf
    (fun _ _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
    (stronglyMeasurable_condExp.mono hco).aestronglyMeasurable).symm
  obtain ⟨B, hB, hsB⟩ := hsub s hs
  rw [setIntegral_congr_set hsB, setIntegral_congr_set (f := f) hsB,
    setIntegral_condExp hcom hf hB]

/-! ### Limits of one dimensional Gaussian characteristic functions -/

theorem gaussian_limit (μ : Measure ℝ) [IsProbabilityMeasure μ] (M v : ℕ → ℝ) (w : ℝ)
    (hv : ∀ n, 0 ≤ v n) (hw : Tendsto v atTop (𝓝 w))
    (h : ∀ᵐ c : ℝ, Tendsto (fun n => Complex.exp (Complex.I * ((c * M n : ℝ) : ℂ)
      - ((c ^ 2 * v n : ℝ) : ℂ) / 2)) atTop (𝓝 (charFun μ c))) :
    ∃ m, Tendsto M atTop (𝓝 m) ∧ μ = gaussianReal m w.toNNReal := by
  have hw0 : 0 ≤ w := ge_of_tendsto' hw hv
  have hcont : Continuous (charFun μ) := continuous_charFun
  have h0 : charFun μ 0 = 1 := by simp [charFun_zero]
  have hnorm (a b : ℝ) (hb : 0 ≤ b) :
      ‖Complex.exp (Complex.I * (a : ℂ) - (b : ℂ) / 2)‖ ≤ 1 := by
    rw [Complex.norm_exp]
    apply Real.exp_le_one_iff.2
    simp
    linarith
  -- the means stay bounded
  have hbdd : ∃ B : ℝ, ∀ᶠ n in atTop, |M n| ≤ B := by
    by_contra hb
    push Not at hb
    obtain ⟨φ, hφ, hφM⟩ := extraction_forall_of_frequently (fun k : ℕ => hb (k : ℝ))
    have hinf : Tendsto (fun k => |M (φ k)|) atTop atTop :=
      tendsto_atTop_mono (fun k => (hφM k).le) tendsto_natCast_atTop_atTop
    obtain ⟨δ', hδ', hnear⟩ := Metric.eventually_nhds_iff.1
      (hcont.continuousAt.eventually (Metric.closedBall_mem_nhds (charFun μ 0)
        (by norm_num : (0 : ℝ) < 1 / 2)))
    set δ := δ' / 2 with hδ
    have hδ0 : 0 < δ := by positivity
    set S : Set ℝ := Ioc 0 δ with hS
    have hfinS : IsFiniteMeasure (volume.restrict S) := by
      rw [hS]; infer_instance
    have hlimI : Tendsto (fun k => ∫ c in S, Complex.exp (Complex.I * ((c * M (φ k) : ℝ) : ℂ)
        - ((c ^ 2 * v (φ k) : ℝ) : ℂ) / 2)) atTop (𝓝 (∫ c in S, charFun μ c)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
        (fun k => (by fun_prop : Continuous _).aestronglyMeasurable) (integrable_const _)
        (fun k => ae_of_all _ fun c => hnorm _ _ (mul_nonneg (sq_nonneg _) (hv _))) ?_
      exact (ae_restrict_of_ae h).mono fun c hc => hc.comp hφ.tendsto_atTop
    set f : ℝ → ℂ := S.indicator fun c => Complex.exp (-((c ^ 2 * w : ℝ) : ℂ) / 2) with hf
    have hA : Tendsto (fun k => ∫ c, 𝐞 (-(c * (-(M (φ k)) / (2 * π)))) • f c) atTop (𝓝 0) := by
      refine (Real.tendsto_integral_exp_smul_cocompact f).comp ?_
      refine tendsto_cocompact_of_tendsto_dist_comp_atTop (0 : ℝ) ?_
      have e (k : ℕ) : dist (-(M (φ k)) / (2 * π)) 0 = |M (φ k)| * (2 * π)⁻¹ := by
        rw [dist_zero_right, Real.norm_eq_abs, abs_div, abs_neg,
          abs_of_pos (by positivity : (0 : ℝ) < 2 * π), div_eq_mul_inv]
      simp only [e]
      exact hinf.atTop_mul_const (by positivity)
    have hA' : Tendsto (fun k => ∫ c in S, Complex.exp (Complex.I * ((c * M (φ k) : ℝ) : ℂ)
        - ((c ^ 2 * w : ℝ) : ℂ) / 2)) atTop (𝓝 0) := by
      refine hA.congr fun k => ?_
      rw [← integral_indicator (measurableSet_Ioc : MeasurableSet S)]
      refine integral_congr_ae (ae_of_all _ fun c => ?_)
      show 𝐞 (-(c * (-(M (φ k)) / (2 * π)))) • f c = S.indicator _ c
      by_cases hc : c ∈ S
      · rw [hf, indicator_of_mem hc, indicator_of_mem hc, Circle.smul_def, Real.fourierChar_apply,
          smul_eq_mul, ← Complex.exp_add]
        congr 1
        have e : 2 * π * -(c * (-(M (φ k)) / (2 * π))) = c * M (φ k) := by
          field_simp
        rw [e]
        ring
      · rw [hf, indicator_of_notMem hc, indicator_of_notMem hc, smul_zero]
    have hB : Tendsto (fun k => ∫ c in S,
        (Complex.exp (Complex.I * ((c * M (φ k) : ℝ) : ℂ) - ((c ^ 2 * v (φ k) : ℝ) : ℂ) / 2)
          - Complex.exp (Complex.I * ((c * M (φ k) : ℝ) : ℂ) - ((c ^ 2 * w : ℝ) : ℂ) / 2)))
        atTop (𝓝 0) := by
      have hz : (0 : ℂ) = ∫ c in S, (0 : ℂ) := by simp
      rw [hz]
      refine tendsto_integral_of_dominated_convergence (fun _ => (2 : ℝ))
        (fun k => (by fun_prop : Continuous _).aestronglyMeasurable) (integrable_const _)
        (fun k => ae_of_all _ fun c => ?_) (ae_of_all _ fun c => ?_)
      · refine (norm_sub_le _ _).trans ?_
        have h1 := hnorm (c * M (φ k)) _ (mul_nonneg (sq_nonneg c) (hv (φ k)))
        have h2 := hnorm (c * M (φ k)) _ (mul_nonneg (sq_nonneg c) hw0)
        linarith
      · have e (k : ℕ) : Complex.exp (Complex.I * ((c * M (φ k) : ℝ) : ℂ)
              - ((c ^ 2 * v (φ k) : ℝ) : ℂ) / 2)
            - Complex.exp (Complex.I * ((c * M (φ k) : ℝ) : ℂ) - ((c ^ 2 * w : ℝ) : ℂ) / 2)
            = Complex.exp (Complex.I * ((c * M (φ k) : ℝ) : ℂ))
              * (Complex.exp (-((c ^ 2 * v (φ k) : ℝ) : ℂ) / 2)
                - Complex.exp (-((c ^ 2 * w : ℝ) : ℂ) / 2)) := by
          rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
          ring_nf
        refine squeeze_zero_norm (a := fun k => ‖Complex.exp (-((c ^ 2 * v (φ k) : ℝ) : ℂ) / 2)
          - Complex.exp (-((c ^ 2 * w : ℝ) : ℂ) / 2)‖) (fun k => le_of_eq ?_) ?_
        · rw [e k, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
        · have hg : Continuous fun t : ℝ => Complex.exp (-((c ^ 2 * t : ℝ) : ℂ) / 2) := by
            fun_prop
          have := ((hg.tendsto w).comp (hw.comp hφ.tendsto_atTop)).sub_const
            (Complex.exp (-((c ^ 2 * w : ℝ) : ℂ) / 2))
          rw [sub_self] at this
          exact tendsto_zero_iff_norm_tendsto_zero.1 this
    have hsum := hA'.add hB
    rw [add_zero] at hsum
    have hzero : ∫ c in S, charFun μ c = 0 := by
      refine tendsto_nhds_unique hlimI (hsum.congr fun k => ?_)
      have i1 (t : ℝ) (ht : 0 ≤ t) : Integrable (fun c : ℝ => Complex.exp
          (Complex.I * ((c * M (φ k) : ℝ) : ℂ) - ((c ^ 2 * t : ℝ) : ℂ) / 2))
          (volume.restrict S) :=
        Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable 1
          (ae_of_all _ fun c => hnorm _ _ (mul_nonneg (sq_nonneg _) ht))
      rw [integral_sub (i1 _ (hv _)) (i1 _ hw0), add_sub_cancel]
    have hint : Integrable (charFun μ) (volume.restrict S) :=
      Integrable.of_bound hcont.aestronglyMeasurable 1
        (ae_of_all _ fun c => norm_charFun_le_one c)
    have hre : ∫ c in S, (charFun μ c).re = 0 := by
      have := Complex.reCLM.integral_comp_comm hint
      simp only [Complex.reCLM_apply] at this
      rw [this, hzero, Complex.zero_re]
    have hge : ∫ _ in S, (1 / 2 : ℝ) ≤ ∫ c in S, (charFun μ c).re := by
      have hi : Integrable (fun c => (charFun μ c).re) (volume.restrict S) :=
        Complex.reCLM.integrable_comp hint
      refine setIntegral_mono_on (integrable_const _) hi measurableSet_Ioc fun c hc => ?_
      have hd : dist c 0 < δ' := by
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hc.1]
        linarith [hc.2]
      have := hnear hd
      rw [dist_eq_norm, h0] at this
      have h2 := (Complex.abs_re_le_norm (charFun μ c - 1)).trans this
      rw [Complex.sub_re, Complex.one_re] at h2
      linarith [(abs_le.1 h2).1]
    rw [hre, setIntegral_const, hS, Real.volume_real_Ioc_of_le hδ0.le, sub_zero,
      smul_eq_mul] at hge
    linarith
  -- every subsequential limit is determined by the limiting law
  have hlim (ψ : ℕ → ℕ) (hψ : Tendsto ψ atTop atTop) (m : ℝ)
      (hm : Tendsto (fun k => M (ψ k)) atTop (𝓝 m)) :
      ∀ c : ℝ, charFun μ c = Complex.exp (Complex.I * ((c * m : ℝ) : ℂ)
        - ((c ^ 2 * w : ℝ) : ℂ) / 2) := by
    have hae : charFun μ =ᵐ[volume] fun c : ℝ => Complex.exp (Complex.I * ((c * m : ℝ) : ℂ)
        - ((c ^ 2 * w : ℝ) : ℂ) / 2) := by
      refine h.mono fun c hc => ?_
      have hc' : Tendsto (fun k => Complex.exp (Complex.I * ((c * M (ψ k) : ℝ) : ℂ)
          - ((c ^ 2 * v (ψ k) : ℝ) : ℂ) / 2)) atTop (𝓝 (charFun μ c)) := hc.comp hψ
      refine tendsto_nhds_unique hc' ?_
      have e1 : Tendsto (fun k => ((c * M (ψ k) : ℝ) : ℂ)) atTop (𝓝 ((c * m : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp (hm.const_mul c)
      have e2 : Tendsto (fun k => ((c ^ 2 * v (ψ k) : ℝ) : ℂ)) atTop (𝓝 ((c ^ 2 * w : ℝ) : ℂ)) :=
        (Complex.continuous_ofReal.tendsto _).comp ((hw.comp hψ).const_mul (c ^ 2))
      exact ((e1.const_mul Complex.I).sub (e2.div_const 2)).cexp
    have hcont' : Continuous fun c : ℝ => Complex.exp (Complex.I * ((c * m : ℝ) : ℂ)
        - ((c ^ 2 * w : ℝ) : ℂ) / 2) := by fun_prop
    have heq := (Continuous.ae_eq_iff_eq volume hcont hcont').1 hae
    intro c
    exact congrFun heq c
  have huniq (m m' : ℝ) (h1 : ∀ c : ℝ, charFun μ c = Complex.exp (Complex.I * ((c * m : ℝ) : ℂ)
        - ((c ^ 2 * w : ℝ) : ℂ) / 2))
      (h2 : ∀ c : ℝ, charFun μ c = Complex.exp (Complex.I * ((c * m' : ℝ) : ℂ)
        - ((c ^ 2 * w : ℝ) : ℂ) / 2)) : m = m' := by
    by_contra hne
    have hd : m - m' ≠ 0 := sub_ne_zero.2 hne
    set c := π / (m - m') with hc
    have e : Complex.I * ((c * m : ℝ) : ℂ) - ((c ^ 2 * w : ℝ) : ℂ) / 2
        = (Complex.I * ((c * m' : ℝ) : ℂ) - ((c ^ 2 * w : ℝ) : ℂ) / 2) + π * Complex.I := by
      have : c * m = c * m' + π := by
        rw [hc]
        field_simp
        ring
      rw [this]
      push_cast
      ring
    have := (h1 c).symm.trans (h2 c)
    rw [e, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, neg_eq_iff_add_eq_zero,
      ← two_mul] at this
    exact Complex.exp_ne_zero _ ((mul_eq_zero.1 this).resolve_left two_ne_zero)
  obtain ⟨B, hB⟩ := hbdd
  have hsubseq (ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
      ∃ m, ∃ ms : ℕ → ℕ, Tendsto ms atTop atTop ∧ Tendsto (fun k => M (ns (ms k))) atTop (𝓝 m) := by
    have hfr : ∃ᶠ k in atTop, M (ns k) ∈ Icc (-B) B :=
      ((hns.eventually hB).mono fun k hk => abs_le.1 hk).frequently
    obtain ⟨m, _, ms, hms, hm⟩ := tendsto_subseq_of_frequently_bounded
      (Metric.isBounded_Icc (-B) B) hfr
    exact ⟨m, ms, hms.tendsto_atTop, hm⟩
  obtain ⟨m₀, ms₀, hms₀, hm₀⟩ := hsubseq id tendsto_id
  have hchar := hlim ms₀ hms₀ m₀ hm₀
  refine ⟨m₀, tendsto_of_subseq_tendsto fun ns hns => ?_, ?_⟩
  · obtain ⟨m, ms, hms, hm⟩ := hsubseq ns hns
    have : m = m₀ := huniq m m₀ (hlim (fun k => ns (ms k)) (hns.comp hms) m hm) hchar
    exact ⟨ms, this ▸ hm⟩
  · refine Measure.ext_of_charFun (funext fun c => ?_)
    rw [hchar c, charFun_gaussianReal, Real.coe_toNNReal w hw0]
    congr 1
    push_cast
    ring

/-! ### The conditional limit -/

theorem conditional_limit {Ω Γ Y : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace Γ]
    [MeasurableSpace Y] [Nonempty Y] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → Γ} (hG : Measurable G) {ρ : ℕ → Γ → Γ} (hρ : ∀ n, Measurable (ρ n))
    (hcomp : ∀ m n, m ≤ n → ∀ g, ρ m (ρ n g) = ρ m g)
    (hgen : MeasurableSpace.comap G inferInstance ≤
      ⨆ n, MeasurableSpace.comap (fun x => ρ n (G x)) inferInstance)
    {F : Ω → Y} {K : Kernel Γ Y} [IsMarkovKernel K] (hK : Given P G F K)
    {X : Y → ℝ} (hX : Measurable X) {Z v : ℕ → Ω → ℝ} {w : Ω → ℝ}
    (hZ : ∀ n, AEMeasurable (Z n) P) (hv : ∀ n, AEMeasurable (v n) P)
    (hv0 : ∀ n x, 0 ≤ v n x) (hw : ∀ᵐ x ∂P, Tendsto (fun n => v n x) atTop (𝓝 (w x)))
    (h : ∀ (c : ℝ) (n : ℕ),
      condExp (readSigma P (fun x => ρ n (G x))) P (fun x => cis (c * X (F x))) =ᵐ[P]
        fun x => charGaussian (c * Z n x) (c ^ 2 * v n x)) :
    ∀ᵐ x ∂P, ∃ m, Tendsto (fun n => Z n x) atTop (𝓝 m) ∧
      (K (G x)).map X = gaussianReal m (w x).toNNReal := by
  have hρG (n : ℕ) : Measurable fun x => ρ n (G x) := (hρ n).comp hG
  have hGle : MeasurableSpace.comap G inferInstance ≤ mΩ := hG.comap_le
  let ℱ : Filtration ℕ mΩ :=
    { seq := fun n => MeasurableSpace.comap (fun x => ρ n (G x)) inferInstance
      mono' := fun m n hmn => by
        have e : (fun x => ρ m (G x)) = ρ m ∘ fun x => ρ n (G x) := by
          funext x
          exact (hcomp m n hmn (G x)).symm
        show MeasurableSpace.comap (fun x => ρ m (G x)) inferInstance ≤ _
        rw [e, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (hρ m).comap_le
      le' := fun n => (hρG n).comap_le }
  have hℱG (n : ℕ) : ℱ n ≤ MeasurableSpace.comap G inferInstance := by
    show MeasurableSpace.comap (ρ n ∘ G) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (hρ n).comap_le
  let Φ : ℝ × Ω → ℂ := fun q => ∫ y, cis (q.1 * X y) ∂K (G q.2)
  have hΦm : StronglyMeasurable Φ := by
    have hu : StronglyMeasurable (Function.uncurry fun (q : ℝ × Ω) (y : Y) => cis (q.1 * X y)) := by
      refine Measurable.stronglyMeasurable ?_
      have : Measurable fun z : (ℝ × Ω) × Y => z.1.1 * X z.2 :=
        (measurable_fst.comp measurable_fst).mul (hX.comp measurable_snd)
      exact (by unfold cis; fun_prop : Continuous cis).measurable.comp this
    exact hu.integral_kernel_prod_right (κ := K.comap (fun q : ℝ × Ω => G q.2)
      (hG.comp measurable_snd))
  have hcis : Continuous cis := by unfold cis; fun_prop
  have hstep (c : ℝ) : ∀ᵐ x ∂P, Tendsto (fun n => charGaussian (c * Z n x) (c ^ 2 * v n x)) atTop
      (𝓝 (Φ (c, x))) := by
    have hfm : Measurable fun y => cis (c * X y) := hcis.measurable.comp (hX.const_mul c)
    have hfb (y : Y) : ‖cis (c * X y)‖ ≤ 1 := by
      unfold cis
      rw [Complex.norm_exp_ofReal_mul_I]
    have hfF : Integrable (fun x => cis (c * X (F x))) P :=
      Integrable.of_bound (hfm.comp_aemeasurable hK.2.1).aestronglyMeasurable 1
        (ae_of_all _ fun x => hfb _)
    set g : Ω → ℂ := fun x => Φ (c, x) with hg
    have hgm : StronglyMeasurable[MeasurableSpace.comap G inferInstance] g := by
      have : StronglyMeasurable fun z : Γ => ∫ y, cis (c * X y) ∂K z :=
        hfm.stronglyMeasurable.integral_kernel (κ := K)
      exact this.comp_measurable (comap_measurable G)
    have hgK : condExp (MeasurableSpace.comap G inferInstance) P (fun x => cis (c * X (F x)))
        =ᵐ[P] g :=
      (condExp_readSigma_comap hG _ hfF).symm.trans
        (N22_1.condExp_readSigma_given_ae hK hfm hfb)
    have hgi : Integrable g P := integrable_condExp.congr hgK
    have htow (n : ℕ) : condExp (ℱ n) P g =ᵐ[P]
        fun x => charGaussian (c * Z n x) (c ^ 2 * v n x) := by
      refine (condExp_congr_ae hgK.symm).trans ?_
      refine (condExp_condExp_of_le (hℱG n) hGle).trans ?_
      exact (condExp_readSigma_comap (hρG n) _ hfF).symm.trans (h c n)
    have hreal (T : ℂ →L[ℝ] ℝ) : ∀ᵐ x ∂P, Tendsto
        (fun n => T (charGaussian (c * Z n x) (c ^ 2 * v n x))) atTop (𝓝 (T (g x))) := by
      have hTg : Integrable (fun x => T (g x)) P := T.integrable_comp hgi
      have hmeas : StronglyMeasurable[⨆ n, ℱ n] fun x => T (g x) :=
        T.continuous.comp_stronglyMeasurable (hgm.mono hgen)
      have hconv := hTg.tendsto_ae_condExp hmeas
      have heq : ∀ᵐ x ∂P, ∀ n, (condExp (ℱ n) P fun x => T (g x)) x
          = T (charGaussian (c * Z n x) (c ^ 2 * v n x)) := by
        refine ae_all_iff.2 fun n => ?_
        filter_upwards [T.comp_condExp_comm (m := ℱ n) hgi, htow n] with x h1 h2
        have h3 : T ((condExp (ℱ n) P g) x) = (condExp (ℱ n) P fun x => T (g x)) x := h1
        rw [← h3, h2]
      filter_upwards [hconv, heq] with x h1 h2
      exact h1.congr h2
    filter_upwards [hreal Complex.reCLM, hreal Complex.imCLM] with x hre him
    simp only [Complex.reCLM_apply] at hre
    simp only [Complex.imCLM_apply] at him
    have := ((Complex.continuous_ofReal.tendsto _).comp hre).add
      (((Complex.continuous_ofReal.tendsto _).comp him).mul_const Complex.I)
    simp only [Function.comp_def, Complex.re_add_im] at this
    exact this
  -- exchange the quantifiers over the frequency and the sample
  set Z' : ℕ → Ω → ℝ := fun n => (hZ n).mk (Z n) with hZ'
  set v' : ℕ → Ω → ℝ := fun n => (hv n).mk (v n) with hv'
  have hZm (n : ℕ) : Measurable (Z' n) := (hZ n).measurable_mk
  have hvm (n : ℕ) : Measurable (v' n) := (hv n).measurable_mk
  have hZv : ∀ᵐ x ∂P, ∀ n, Z n x = Z' n x ∧ v n x = v' n x := by
    refine ae_all_iff.2 fun n => ?_
    filter_upwards [(hZ n).ae_eq_mk, (hv n).ae_eq_mk] with x h1 h2
    exact ⟨h1, h2⟩
  have hset : MeasurableSet {q : Ω × ℝ | Tendsto (fun n =>
      charGaussian (q.2 * Z' n q.1) (q.2 ^ 2 * v' n q.1)) atTop (𝓝 (Φ (q.2, q.1)))} := by
    refine measurableSet_tendsto_fun (fun n => ?_) (hΦm.measurable.comp measurable_swap)
    unfold charGaussian
    have h1 : Measurable fun q : Ω × ℝ => q.2 * Z' n q.1 :=
      measurable_snd.mul ((hZm n).comp measurable_fst)
    have h2 : Measurable fun q : Ω × ℝ => q.2 ^ 2 * v' n q.1 :=
      (measurable_snd.pow_const 2).mul ((hvm n).comp measurable_fst)
    exact (by fun_prop : Continuous fun z : ℝ × ℝ =>
      Complex.exp (Complex.I * (z.1 : ℂ) - (z.2 : ℂ) / 2)).measurable.comp (h1.prodMk h2)
  have hswap : ∀ᵐ x ∂P, ∀ᵐ c : ℝ, Tendsto (fun n => charGaussian (c * Z' n x) (c ^ 2 * v' n x))
      atTop (𝓝 (Φ (c, x))) := by
    refine (Measure.ae_ae_comm (μ := P) (ν := volume) hset).2 (ae_of_all _ fun c => ?_)
    filter_upwards [hstep c, hZv] with x h1 h2
    exact h1.congr fun n => by rw [(h2 n).1, (h2 n).2]
  filter_upwards [hswap, hZv, hw] with x h1 h2 h3
  have hmap : IsProbabilityMeasure ((K (G x)).map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  refine gaussian_limit _ (fun n => Z n x) (fun n => v n x) (w x) (fun n => hv0 n x) h3 ?_
  refine h1.mono fun c hc => ?_
  have e : charFun ((K (G x)).map X) c = Φ (c, x) := by
    rw [charFun_apply_real, integral_map hX.aemeasurable
      (by fun_prop : Continuous fun t : ℝ => Complex.exp ((c : ℂ) * (t : ℂ) * Complex.I)).aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    show _ = cis (c * X y)
    unfold cis
    push_cast
    ring_nf
  rw [e]
  exact hc.congr fun n => by rw [(h2 n).1, (h2 n).2]; rfl

end IGBlueprint.Lib.N29_7.Limit
