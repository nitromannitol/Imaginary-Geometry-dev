import IGBlueprint.Lib.N2_2Cond
import LQGMetric.Field.StandardBorelDist

/-! # Node 4.1, the stop kernel: the conditional mean as a random field, and all tests at once

* `exists_mean_of_kernel`: a field `Y` with zero-boundary fluctuations whose conditional
  characteristic functions over the sub-σ-algebra `m` are Gaussian with means `m₀(φ) − J_φ` has a
  conditional mean `M ω`, a field known at `m`, with `M ω φ = m₀(φ) − J_φ(ω)` almost surely for each
  test (the argument of `N2_2Integrand.exists_master`, over an abstract base).
* `charFun_of_comb`: Gaussian characteristic functions on the countable generating tests give those
  on every test, for the Green form of an open subset of `ℍ`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N4_1Kernel

open IGBlueprint InteractingSLE InteractingSLE.Coupling LQGMetric

theorem continuous_charGaussian : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
  unfold charGaussian; fun_prop

theorem norm_charGaussian_le {a v : ℝ} (hv : 0 ≤ v) : ‖charGaussian a v‖ ≤ 1 := by
  rw [charGaussian, Complex.norm_exp]
  have : (Complex.I * (a : ℂ) - (v : ℂ) / 2).re = -(v / 2) := by
    simp [Complex.sub_re, Complex.mul_re]
  rw [this, Real.exp_le_one_iff]
  linarith

theorem measurable_cexp_test (φ : HTest) :
    Measurable fun h : HField => cexp (I * ((h φ : ℝ) : ℂ)) :=
  Complex.measurable_exp.comp (measurable_const.mul
    (Complex.measurable_ofReal.comp (LQGMetric.measurable_distOn_apply φ)))

theorem norm_cexp_test (φ : HTest) (h : HField) : ‖cexp (I * ((h φ : ℝ) : ℂ))‖ ≤ 1 := by
  rw [N2_2Mix.norm_cexp_I_mul]

section Mean

variable {Ω' Ω : Type} {𝒜 : MeasurableSpace Ω'} {m : MeasurableSpace Ω}
  [mΩ' : MeasurableSpace Ω'] [mΩ : MeasurableSpace Ω] {ρ : Measure Ω'}
  [IsProbabilityMeasure ρ] {P : Measure Ω} {f : Ω' → Ω} {Y : Ω' → HField} {m₀ : HField}
  {J V : HTest → Ω → ℝ}

/-- **The conditional mean of a field with Gaussian conditional characteristic functions.** -/
theorem exists_mean_of_kernel (h𝒜 : 𝒜 = MeasurableSpace.comap f m) (hf : Measurable f) (hfP : ρ.map f = P) (hYm : Measurable Y)
    (hY : IsZeroBoundaryGFF upperHalfPlaneOpens (fun x => Y x - m₀) ρ) (hm : m ≤ mΩ)
    (hJ : ∀ φ, Measurable[m] (J φ)) (hV : ∀ φ, Measurable[m] (V φ)) (hV0 : ∀ φ ω, 0 ≤ V φ ω)
    (hJs : ∀ (t : ℝ) φ, ∀ᵐ ω ∂P, J (t • φ) ω = t * J φ ω)
    (hVs : ∀ (t : ℝ) φ ω, V (t • φ) ω = t ^ 2 * V φ ω)
    (hker : ∀ φ A, MeasurableSet[m] A → ∫ x in f ⁻¹' A, cexp (I * ((Y x φ : ℝ) : ℂ)) ∂ρ =
      ∫ x in f ⁻¹' A, charGaussian (m₀ φ - J φ (f x)) (V φ (f x)) ∂ρ) :
    ∃ M : Ω → HField, Measurable[m] M ∧ ∀ φ, ∀ᵐ ω ∂P, M ω φ = m₀ φ - J φ ω := by
  have hfm : Measurable[𝒜, m] f := by rw [h𝒜]; exact comap_measurable f
  have hle : 𝒜 ≤ mΩ' := by
    rw [h𝒜]
    exact (MeasurableSpace.comap_mono hm).trans hf.comap_le
  -- the conditional characteristic function
  have hkm : ∀ φ, Measurable[𝒜] fun x => charGaussian (m₀ φ - J φ (f x)) (V φ (f x)) := fun φ => by
    have h1 : Measurable[m] fun ω => ((m₀ φ - J φ ω, V φ ω) : ℝ × ℝ) :=
      ((hJ φ).const_sub _).prodMk (hV φ)
    exact (continuous_charGaussian.measurable.comp h1).comp hfm
  have hce : ∀ φ, ρ[fun x => cexp (I * ((Y x φ : ℝ) : ℂ)) | 𝒜] =ᵐ[ρ]
      fun x => charGaussian (m₀ φ - J φ (f x)) (V φ (f x)) := by
    intro φ
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hle ?_ ?_ ?_ ?_
    · exact Integrable.of_bound ((measurable_cexp_test φ).comp hYm).aestronglyMeasurable 1
        (Eventually.of_forall fun x => norm_cexp_test φ _)
    · intro s _ _
      exact (Integrable.of_bound ((hkm φ).mono hle le_rfl).aestronglyMeasurable 1
        (Eventually.of_forall fun x => norm_charGaussian_le (hV0 φ _))).integrableOn
    · intro s hs _
      rw [h𝒜] at hs
      obtain ⟨A, hA, rfl⟩ := hs
      exact (hker φ A hA).symm
    · exact (hkm φ).stronglyMeasurable.aestronglyMeasurable
  have hlift : ∀ {p : Ω → Prop}, (∀ᵐ ω ∂P, p ω) → ∀ᵐ x ∂ρ, p (f x) := fun {p} h => by
    rw [← hfP] at h
    exact ae_of_ae_map hf.aemeasurable h
  -- centred, with a parameter
  have hcc : ∀ (ψ : HTest) (t : ℝ),
      ρ[fun x => cexp (I * ((t * (Y x - m₀) ψ : ℝ) : ℂ)) | 𝒜] =ᵐ[ρ]
        fun x => cexp (I * ((t * (-J ψ (f x)) : ℝ) : ℂ) -
          (((1 / 2) * (t ^ 2 * V ψ (f x)) : ℝ) : ℂ)) := by
    intro ψ t
    set c : ℂ := cexp (-(I * (m₀ (t • ψ) : ℂ))) with hc
    have e1 : (fun x => cexp (I * ((t * (Y x - m₀) ψ : ℝ) : ℂ))) =
        c • fun x => cexp (I * (Y x (t • ψ) : ℂ)) := by
      funext x
      simp only [Pi.smul_apply, smul_eq_mul, hc, ← Complex.exp_add, sub_apply, map_smul]
      congr 1
      push_cast
      ring
    rw [e1]
    filter_upwards [condExp_smul c (fun x => cexp (I * (Y x (t • ψ) : ℂ))) 𝒜,
      hce (t • ψ), hlift (hJs t ψ)] with x h1 h2 h3
    rw [h1, Pi.smul_apply, h2, charGaussian, h3, hVs, hc, smul_eq_mul, ← Complex.exp_add, map_smul]
    congr 1
    push_cast
    ring
  have hcent : ∀ ψ : HTest, ρ[fun x => (Y x - m₀) ψ | 𝒜] =ᵐ[ρ] fun x => -J ψ (f x) := fun ψ => by
    have hint : Integrable (fun x => (Y x - m₀) ψ) ρ :=
      (hY.process.gaussian.hasGaussianLaw_eval ψ).memLp_two.integrable one_le_two
    exact MartMeans.condExp_ae_eq_of_condCharFun hint fun c => hcc ψ c
  have hcf : ∀ (ψ : HTest) (t : ℝ),
      ρ[fun x => cexp (I * ((t * (Y x - m₀) ψ : ℝ) : ℂ)) | 𝒜] =ᵐ[ρ]
        fun x => cexp (I * ((t * (ρ[fun x => (Y x - m₀) ψ | 𝒜]) x : ℝ) : ℂ)) *
          ((Real.exp (-(1 / 2) * (t ^ 2 * V ψ (f x))) : ℝ) : ℂ) := fun ψ t => by
    filter_upwards [hcc ψ t, hcent ψ] with x h1 h2
    rw [h1, h2, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  obtain ⟨h₁, hm₁, hh⟩ := WholeField.exists_condMean_version (𝒜 := 𝒜) hY hle
    (q := fun ψ x => V ψ (f x)) hcf
  obtain ⟨M₀, hM₀, hMf⟩ := @Measurable.exists_eq_measurable_comp Ω' Ω HField m f h₁ _ _ _
    (by rw [← h𝒜]; exact hm₁)
  refine ⟨fun ω => M₀ ω + m₀, (measurable_add_distOnConst _).comp hM₀, fun φ => ?_⟩
  have hmeas : MeasurableSet {ω | (M₀ ω + m₀) φ = m₀ φ - J φ ω} := by
    refine measurableSet_eq_fun ?_ ?_
    · exact (LQGMetric.measurable_distOn_apply φ).comp
        (((measurable_add_distOnConst _).comp hM₀).mono hm le_rfl)
    · exact ((hJ φ).mono hm le_rfl).const_sub _
  rw [← hfP]
  refine (ae_map_iff hf.aemeasurable hmeas).2 ?_
  filter_upwards [hh φ, hcent φ] with x h1 h2
  rw [h2, hMf] at h1
  show (M₀ (f x) + m₀) φ = _
  rw [add_apply]
  have h1' : M₀ (f x) φ = -J φ (f x) := h1
  rw [h1']
  ring

end Mean

/-! ### All tests at once -/

/-- The Green form of an open subset of `ℍ` is continuous in the test. -/
theorem tendsto_greenCov_test {q : ℝ} {w : Word} {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
    (hC : SignedCoupling q w P F X B h) {D : Set ℂ} (hD : IsOpen D) (hDH : D ⊆ QuantumZipper.H)
    {φ : HTest} {ψ : ℕ → HTest} (hψ : Tendsto ψ atTop (𝓝 φ)) :
    Tendsto (fun k => greenCov D (ψ k) (ψ k)) atTop (𝓝 (greenCov D φ φ)) := by
  have h0 : Tendsto (fun k => ψ k - φ) atTop (𝓝 0) := by simpa using hψ.sub_const φ
  have h1 := N2_2Integrand.tendsto_greenCov hC h0
  have hi : ∀ χ : HTest, greenCov D χ χ = ‖QuantumZipper.Thm11Asm.covVec D χ‖ ^ 2 := fun χ => by
    rw [← real_inner_self_eq_norm_sq]
    exact LocalSets.zeroGFFTestCov_eq_inner_covVec hD hDH χ χ
  have h2 : Tendsto (fun k => QuantumZipper.Thm11Asm.covVec D (ψ k)) atTop
      (𝓝 (QuantumZipper.Thm11Asm.covVec D φ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h3 : Tendsto (fun k => Real.sqrt (greenCov (points hWin) (ψ k - φ : HTest)
        (ψ k - φ : HTest))) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto _).comp h1
      rw [Real.sqrt_zero] at this
      exact this
    refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) h3
    rw [← LocalSets.covVec_sub hD hDH]
    refine Real.le_sqrt_of_sq_le ?_
    rw [← hi]
    exact LocalSets.zeroGFFTestCov_mono hD QuantumZipper.isOpen_H hDH subset_rfl _
  simp only [hi]
  exact (h2.norm).pow 2

/-- **Gaussian characteristic functions on the generating tests hold on every test.** -/
theorem charFun_of_comb {D : Set ℂ} (hcont : ∀ (φ : HTest) (ψ : ℕ → HTest),
      Tendsto ψ atTop (𝓝 φ) → Tendsto (fun k => greenCov D (ψ k) (ψ k)) atTop (𝓝 (greenCov D φ φ)))
    {Γ : Measure HField} [IsProbabilityMeasure Γ] {M : HField}
    (h : ∀ c : LQGMetric.CoordJ, ∫ g : HField, cexp (I * ((g (LQGMetric.comb hWin c) : ℝ) : ℂ)) ∂Γ =
      charGaussian (M (LQGMetric.comb hWin c))
        (greenCov D (LQGMetric.comb hWin c) (LQGMetric.comb hWin c))) (φ : HTest) :
    ∫ g : HField, cis (g φ) ∂Γ = charGaussian (M φ) (greenCov D φ φ) := by
  obtain ⟨c, hc⟩ := N2_2Integrand.exists_comb_tendsto φ
  have hL : Tendsto (fun k => ∫ g : HField, cexp (I * ((g (LQGMetric.comb hWin (c k)) : ℝ) : ℂ)) ∂Γ)
      atTop (𝓝 (∫ g : HField, cexp (I * ((g φ : ℝ) : ℂ)) ∂Γ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun k => (measurable_cexp_test _).aestronglyMeasurable) (integrable_const _)
      (fun k => Eventually.of_forall fun g => norm_cexp_test _ _)
      (Eventually.of_forall fun g => ?_)
    have h1 : Tendsto (fun k => g (LQGMetric.comb hWin (c k))) atTop (𝓝 (g φ)) :=
      (g.continuous.tendsto φ).comp hc
    exact (tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp h1)).cexp
  have hR : Tendsto (fun k => charGaussian (M (LQGMetric.comb hWin (c k)))
      (greenCov D (LQGMetric.comb hWin (c k)) (LQGMetric.comb hWin (c k)))) atTop
      (𝓝 (charGaussian (M φ) (greenCov D φ φ))) := by
    have h1 : Tendsto (fun k => M (LQGMetric.comb hWin (c k))) atTop (𝓝 (M φ)) :=
      (M.continuous.tendsto φ).comp hc
    have h2 := h1.prodMk_nhds (hcont φ _ hc)
    exact (continuous_charGaussian.tendsto _).comp h2
  simp only [h] at hL
  rw [← tendsto_nhds_unique hL hR]
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [cis, mul_comm]

end IGBlueprint.Lib.N4_1Kernel
