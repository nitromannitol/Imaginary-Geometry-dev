import IGBlueprint.Lib.N2_2Ref3

/-!
# Node 2.2, item 6: the reference kernel on every test

Integer combinations of generating tests are dense (`exists_comb_tendsto`); `G_ℍ(ψ_k) → 0` when
`ψ_k → 0` as tests, read off the characteristic function of the coupled field
(`tendsto_greenCov`); the remaining forms are continuous in the test (`abs_vcov_sub_le'`). Hence
the kernel identity of the reference field holds for every test (`setIntegral_href`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory Function ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace IGBlueprint.Lib.N2_2Integrand

open IGBlueprint IGBlueprint.Lib.N2_2Green IGBlueprint.Lib.N2_2Adapt IGBlueprint.Lib.N2_2Ito
  QuantumZipper InteractingSLE

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {w : Word} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}

/-- **Density of the integer combinations of generating tests.** -/
theorem exists_comb_tendsto (φ : HTest) :
    ∃ c : ℕ → LQGMetric.CoordJ, Tendsto (fun k => LQGMetric.comb hWin (c k)) atTop (𝓝 φ) := by
  obtain ⟨n, hn⟩ := LQGMetric.exists_exhaustK_superset hWin φ.hasCompactSupport.isCompact
    φ.tsupport_subset
  set ψ := LQGMetric.mkT hWin φ hn
  have hψφ : LQGMetric.iotaK hWin n ψ = φ := by ext; rfl
  obtain ⟨s, hs, hlim⟩ := mem_closure_iff_seq_limit.1
    (show ψ ∈ closure (LQGMetric.combSub hWin n : Set _) by
      rw [(LQGMetric.dense_combSub hWin n).closure_eq]; trivial)
  choose c hc using hs
  refine ⟨c, ?_⟩
  simp_rw [hc]
  rw [← hψφ]
  exact ((LQGMetric.iotaK hWin n).continuous.tendsto ψ).comp hlim

theorem comb_eq_genT (c : LQGMetric.CoordJ) :
    LQGMetric.comb hWin c = genT c.support (fun j => (c j : ℝ)) :=
  comb_eq_sum subset_rfl

theorem charGaussian_zero (v : ℝ) : charGaussian 0 v = ((Real.exp (-v / 2) : ℝ) : ℂ) := by
  rw [charGaussian, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

/-- **Continuity of the Green form at zero.** -/
theorem tendsto_greenCov (hC : SignedCoupling q w P F X B h) {ψ : ℕ → HTest}
    (hψ : Tendsto ψ atTop (𝓝 0)) :
    Tendsto (fun k => greenCov (points hWin) (ψ k) (ψ k)) atTop (𝓝 0) := by
  have : IsProbabilityMeasure P := hC.1
  have hint : Tendsto (fun k => ∫ ω, Complex.exp (Complex.I *
      ((h ω (ψ k) - meanD w q (ψ k) : ℝ) : ℂ)) ∂P) atTop (𝓝 (∫ _ω, (1 : ℂ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => Eventually.of_forall fun ω => ?_)
      (Eventually.of_forall fun ω => ?_)
    · have hm : Measurable fun ω => h ω (ψ k) :=
        (LQGMetric.measurable_distOn_apply (ψ k)).comp hC.2.1.2.1
      exact (Complex.measurable_exp.comp (measurable_const.mul
        (Complex.measurable_ofReal.comp (hm.sub measurable_const)))).aestronglyMeasurable
    · rw [N2_2Mix.norm_cexp_I_mul]
    · have h1 : Tendsto (fun k => h ω (ψ k)) atTop (𝓝 0) := by
        have := ((h ω).continuous.tendsto 0).comp hψ
        convert this using 2 <;> first | rfl | exact ((h ω).map_zero).symm
      have h2 : Tendsto (fun k => meanD w q (ψ k)) atTop (𝓝 0) := by
        have := ((meanD w q).continuous.tendsto 0).comp hψ
        convert this using 2 <;> first | rfl | exact ((meanD w q).map_zero).symm
      have h3 := ((Complex.continuous_ofReal.tendsto _).comp (h1.sub h2))
      have h4 := (tendsto_const_nhds (x := Complex.I)).mul h3
      have h5 := h4.cexp
      simpa using h5
  simp_rw [integral_cexp_field hC, charGaussian_zero] at hint
  rw [integral_const, probReal_univ, one_smul] at hint
  have hre : Tendsto (fun k => Real.exp (-greenCov (points hWin) (ψ k) (ψ k) / 2)) atTop (𝓝 1) := by
    have := (Complex.continuous_re.tendsto _).comp hint
    simp only [Function.comp_def, Complex.ofReal_re, Complex.one_re] at this
    exact this
  have hlog := ((Real.continuousAt_log one_ne_zero).tendsto).comp hre
  simp only [Function.comp_def, Real.log_exp, Real.log_one] at hlog
  have := hlog.const_mul (-2)
  simp only [mul_zero] at this
  refine this.congr fun k => ?_
  ring

/-- **Continuity of the remaining form in the test.** -/
theorem abs_vcov_sub_le' (hC : SignedCoupling q w P F X B h) (τ : Ω → ℝ≥0∞) (ψ χ : HTest)
    (ω : Ω) :
    |vcov P X τ ψ ψ ω - vcov P X τ χ χ ω| ≤
      greenCov (points hWin) ((ψ - χ : HTest) : ℂ → ℝ) ((ψ - χ : HTest) : ℂ → ℝ) +
        2 * (Real.sqrt (greenCov (points hWin) ((ψ - χ : HTest) : ℂ → ℝ)
          ((ψ - χ : HTest) : ℂ → ℝ)) * Real.sqrt (greenCov (points hWin) χ χ)) := by
  set e : HTest := ψ - χ with he
  have hψ : ψ = e + χ := by rw [he]; abel
  have hexp : vcov P X τ ψ ψ ω - vcov P X τ χ χ ω =
      vcov P X τ e e ω + 2 * vcov P X τ e χ ω := by
    rw [hψ, vcov_add_left hC, vcov_add_right hC, vcov_add_right hC, vcov_comm τ χ e]
    ring
  rw [hexp]
  have h1 : |vcov P X τ e e ω| ≤ greenCov (points hWin) e e := by
    rw [abs_of_nonneg (vcov_self_nonneg hC τ e ω)]
    exact vcov_le_greenCov hC τ e ω
  have h2 : |vcov P X τ e χ ω| ≤ Real.sqrt (greenCov (points hWin) e e) *
      Real.sqrt (greenCov (points hWin) χ χ) := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (greenCov_self_nonneg _)]
    refine Real.sqrt_le_sqrt ((vcov_sq_le hC τ _ _ ω).trans ?_)
    exact mul_le_mul (vcov_le_greenCov hC τ _ ω) (vcov_le_greenCov hC τ _ ω)
      (vcov_self_nonneg hC τ _ ω) (greenCov_self_nonneg _)
  calc |vcov P X τ e e ω + 2 * vcov P X τ e χ ω|
      ≤ |vcov P X τ e e ω| + |2 * vcov P X τ e χ ω| := abs_add_le _ _
    _ ≤ _ := by
      rw [abs_mul, abs_two]
      linarith

theorem tendsto_kexp {a : ℕ → ℝ} {a₀ : ℝ} {x : ℕ → ℝ} {x₀ : ℝ} {v : ℕ → ℝ} {v₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hx : Tendsto x atTop (𝓝 x₀)) (hv : Tendsto v atTop (𝓝 v₀)) :
    Tendsto (fun k => charGaussian (a k - x k) (v k)) atTop (𝓝 (charGaussian (a₀ - x₀) v₀)) := by
  unfold charGaussian
  refine Tendsto.cexp (Tendsto.sub (tendsto_const_nhds.mul ?_) (Tendsto.div_const ?_ 2))
  · exact (Complex.continuous_ofReal.tendsto _).comp (ha.sub hx)
  · exact (Complex.continuous_ofReal.tendsto _).comp hv

theorem aestronglyMeasurable_kexp (hC : SignedCoupling q w P F X B h) {τ : Ω → ℝ≥0∞}
    (hτ : Measurable τ) (a : ℝ) {I : Ω → ℝ} (hI : AEMeasurable I P) (φ : HTest) :
    AEStronglyMeasurable (kexp P X a τ I φ) P := by
  have hv := measurable_vcov hC hτ φ φ
  unfold kexp charGaussian
  refine (Complex.measurable_exp.comp_aemeasurable ?_).aestronglyMeasurable
  refine (aemeasurable_const.mul (Complex.measurable_ofReal.comp_aemeasurable
    (aemeasurable_const.sub hI))).sub ?_
  exact ((Complex.measurable_ofReal.comp hv).div_const _).aemeasurable

/-- **The reference kernel on every test.** -/
theorem setIntegral_href (hC : SignedCoupling q w P F X B h) {τ : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) {A₀ : Set Ω} (hA₀ : MeasurableSet[hτ.measurableSpace] A₀)
    (χ : HTest) :
    ∫ p in A₀ ×ˢ Set.univ, Complex.exp (Complex.I * (href hC p χ : ℂ)) ∂(P.prod N2_2Noise.gam) =
      ∫ ω in A₀, kexp P X (meanD w q χ) τ (ilimF hC hτ χ) χ ω ∂P := by
  have : IsProbabilityMeasure P := hC.1
  obtain ⟨c, hc⟩ := exists_comb_tendsto χ
  set χk : ℕ → HTest := fun k => LQGMetric.comb hWin (c k) with hχk
  have hk : ∀ k, ∫ p in A₀ ×ˢ Set.univ, Complex.exp (Complex.I * (href hC p (χk k) : ℂ))
      ∂(P.prod N2_2Noise.gam) =
      ∫ ω in A₀, kexp P X (meanD w q (χk k)) τ (ilimF hC hτ (χk k)) (χk k) ω ∂P := by
    intro k
    simp only [hχk, comb_eq_genT]
    exact setIntegral_href_gen hC hτ hA₀ _ _
  have hd0 : Tendsto (fun k => χk k - χ) atTop (𝓝 0) := by
    simpa using hc.sub_const χ
  have hd := tendsto_greenCov hC hd0
  -- the limits converge in L²
  have hL : Tendsto (fun k => eLpNorm (ilimF hC hτ (χk k) - ilimF hC hτ χ) 2 P) atTop (𝓝 0) := by
    have hub : ∀ k, eLpNorm (ilimF hC hτ (χk k) - ilimF hC hτ χ) 2 P ≤
        ENNReal.ofReal (Real.sqrt (greenCov (points hWin) ((χk k - χ : HTest) : ℂ → ℝ)
          ((χk k - χ : HTest) : ℂ → ℝ))) := by
      intro k
      have e := ilimF_add hC hτ (χk k - χ) χ
      rw [sub_add_cancel] at e
      have e' : ilimF hC hτ (χk k) - ilimF hC hτ χ =ᵐ[P] ilimF hC hτ (χk k - χ) := by
        filter_upwards [e] with ω hω
        simp only [Pi.sub_apply, hω, Pi.add_apply]
        ring
      rw [eLpNorm_congr_ae e']
      exact eLpNorm_ilimF_le hC hτ _
    have hlim : Tendsto (fun k => ENNReal.ofReal (Real.sqrt (greenCov (points hWin)
        ((χk k - χ : HTest) : ℂ → ℝ) ((χk k - χ : HTest) : ℂ → ℝ)))) atTop (𝓝 0) := by
      have := (ENNReal.continuous_ofReal.tendsto _).comp
        ((Real.continuous_sqrt.tendsto _).comp hd)
      rw [Real.sqrt_zero, ENNReal.ofReal_zero] at this
      exact this
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k => zero_le) hub
  have hM : TendstoInMeasure P (fun k => ilimF hC hτ (χk k)) atTop (ilimF hC hτ χ) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero
      (fun k => (ilimF_spec hC hτ (χk k)).1.1) (ilimF_spec hC hτ χ).1.1 hL
  obtain ⟨ns, hns, hae⟩ := hM.exists_seq_tendsto_ae
  have hcs : Tendsto (fun k => χk (ns k)) atTop (𝓝 χ) := hc.comp hns.tendsto_atTop
  -- the left sides converge
  have hLHS : Tendsto (fun k => ∫ p in A₀ ×ˢ Set.univ, Complex.exp (Complex.I *
      (href hC p (χk (ns k)) : ℂ)) ∂(P.prod N2_2Noise.gam)) atTop
      (𝓝 (∫ p in A₀ ×ˢ Set.univ, Complex.exp (Complex.I * (href hC p χ : ℂ))
        ∂(P.prod N2_2Noise.gam))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => Eventually.of_forall fun p => ?_)
      (Eventually.of_forall fun p => ?_)
    · have hm : Measurable fun p => href hC p (χk (ns k)) :=
        (LQGMetric.measurable_distOn_apply _).comp (measurable_href hC)
      exact (Complex.measurable_exp.comp (measurable_const.mul
        (Complex.measurable_ofReal.comp hm))).aestronglyMeasurable
    · rw [N2_2Mix.norm_cexp_I_mul]
    · exact ((tendsto_const_nhds (x := Complex.I)).mul ((Complex.continuous_ofReal.tendsto _).comp
        (((href hC p).continuous.tendsto χ).comp hcs))).cexp
  -- the right sides converge
  have hRHS : Tendsto (fun k => ∫ ω in A₀, kexp P X (meanD w q (χk (ns k))) τ
      (ilimF hC hτ (χk (ns k))) (χk (ns k)) ω ∂P) atTop
      (𝓝 (∫ ω in A₀, kexp P X (meanD w q χ) τ (ilimF hC hτ χ) χ ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => Eventually.of_forall fun ω => norm_kexp_le hC _ _ _ _ _)
      (ae_restrict_of_ae ?_)
    · exact (aestronglyMeasurable_kexp hC hτ.measurable' _
        (ilimF_spec hC hτ _).1.1.aemeasurable _).restrict
    · filter_upwards [hae] with ω hω
      refine tendsto_kexp (((meanD w q).continuous.tendsto χ).comp hcs) hω ?_
      have hdd : Tendsto (fun k => greenCov (points hWin) ((χk (ns k) - χ : HTest) : ℂ → ℝ)
          ((χk (ns k) - χ : HTest) : ℂ → ℝ)) atTop (𝓝 0) := hd.comp hns.tendsto_atTop
      have hb : Tendsto (fun k => greenCov (points hWin) ((χk (ns k) - χ : HTest) : ℂ → ℝ)
          ((χk (ns k) - χ : HTest) : ℂ → ℝ) + 2 * (Real.sqrt (greenCov (points hWin)
            ((χk (ns k) - χ : HTest) : ℂ → ℝ) ((χk (ns k) - χ : HTest) : ℂ → ℝ)) *
              Real.sqrt (greenCov (points hWin) χ χ))) atTop (𝓝 0) := by
        have := hdd.add (((Real.continuous_sqrt.tendsto _).comp hdd).mul_const
          (Real.sqrt (greenCov (points hWin) χ χ)) |>.const_mul 2)
        simpa using this
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun k => norm_nonneg _) (fun k => abs_vcov_sub_le' hC τ _ _ ω) hb
  have hk' : ∀ k, ∫ p in A₀ ×ˢ Set.univ, Complex.exp (Complex.I * (href hC p (χk (ns k)) : ℂ))
      ∂(P.prod N2_2Noise.gam) =
      ∫ ω in A₀, kexp P X (meanD w q (χk (ns k))) τ (ilimF hC hτ (χk (ns k))) (χk (ns k)) ω ∂P :=
    fun k => hk (ns k)
  simp_rw [hk'] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

end IGBlueprint.Lib.N2_2Integrand
