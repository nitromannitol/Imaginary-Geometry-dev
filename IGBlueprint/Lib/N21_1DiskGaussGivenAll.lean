import IGBlueprint.Lib.N21_1DiskGaussGiven

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE Complex
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open LQGMetric
open IGBlueprint.Lib.N2_2Noise (gam)
open IGBlueprint.Lib.N2_2Ito
open IGBlueprint.Lib.N2_2Integrand (filt)

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
  {X : Ω → Radial} {q μ : ℝ} {a : CircleWord} {B : ℝ≥0 → Ω → ℝ}

/-- The actual reconstructed disk field at a later stop has the full
Gaussian characteristic function at every earlier stop, for arbitrary
signed disk tests. The terminal field is a single random distribution
and the earlier stop may be any augmented stopping time. -/
theorem setIntegral_diskGauss_at (hq : 0<q) (ha : a.ordered)
    (hs : RadialSDE q μ a P F X B) (hLaw : P.map X=radial q μ a)
    (hc : ∀ ω,Continuous (X ω).W ∧ ∀ i,Continuous ((X ω).V i))
    (hBc : ∀ ω,Continuous (B · ω)) {τ τ' : Ω → ℝ≥0∞}
    (hτ : IsStoppingTime (filt F P) τ) (hτ' : IsStoppingTime (filt F P) τ') (hle : τ≤τ')
    {J J' : DiskTest → Ω → ℝ} (hJm : ∀ φ,Measurable (J φ)) (hJ'm : ∀ φ,Measurable (J' φ))
    (hJ : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B τ) (diskIntegrand a.data.length X φ)) atTop (J φ))
    (hJ' : ∀ φ,TendstoInMeasure P (predSum (stoppedProcess B τ') (diskIntegrand a.data.length X φ)) atTop (J' φ))
    (hEval : ∀ᵐ p ∂(P.prod gam),∀ n,diskGaussField a.data.length X τ' J' p (diskGen n)=diskGaussValues a.data.length X τ' J' p n)
    {E : Set Ω} (hE : MeasurableSet[hτ.measurableSpace] E) (φ : DiskTest) :
    ∫ p in E ×ˢ univ,cexp (I*((diskGaussField a.data.length X τ' J' p φ:ℝ):ℂ)) ∂(P.prod gam)=
      ∫ ω in E,charGaussian (-J φ ω) (diskVCov a.data.length X τ φ φ ω) ∂P := by
  letI : IsProbabilityMeasure P := hs.1
  have hInt (ω : Ω) (ψ : DiskTest) := (isIntegrand_radial hq ha hs hLaw hc ψ).memLp ω
  obtain ⟨c,hcφ⟩ := exists_disk_comb_tendsto φ
  let ψ (k : ℕ) := comb dWin (c k)
  let V (f : DiskTest) (ω : Ω) := diskVCov a.data.length X τ f f ω
  let H := diskGaussField a.data.length X τ' J'
  let Z (f : DiskTest) (ω : Ω) := charGaussian (-J f ω) (V f ω)
  have hEq (k : ℕ) : ∫ p in E ×ˢ univ,cexp (I*((H p (ψ k):ℝ):ℂ)) ∂(P.prod gam)=∫ ω in E,Z (ψ k) ω ∂P := by
    obtain ⟨S,u,he⟩ := exists_disk_comb_gen (c k)
    change ψ k=∑ i∈S,u i • diskGen i at he
    rw [he]
    exact setIntegral_diskGauss_gen_at hq ha hs hLaw hc hBc hτ hτ' hle hJ'm hJ hJ' hEval hE u S
  have h0 : greenCov D (0:DiskTest) (0:DiskTest)=0 := by
    simpa using disk_greenCov_smul_left RadGen.isOpen_D subset_rfl 0 (0:DiskTest) (0:DiskTest)
  have hd : Tendsto (fun k => greenCov D (ψ k-φ : DiskTest) (ψ k-φ : DiskTest)) atTop (𝓝 0) := by
    have ht := hcφ.sub_const φ
    rw [sub_self] at ht
    simpa only [h0] using tendsto_disk_greenCov ht
  have hplus : Tendsto (fun k => greenCov D (ψ k+φ : DiskTest) (ψ k+φ : DiskTest)) atTop
      (𝓝 (greenCov D (φ+φ : DiskTest) (φ+φ : DiskTest))) := tendsto_disk_greenCov (hcφ.add_const φ)
  have hL : Tendsto (fun k => eLpNorm (J (ψ k)-J φ) 2 P) atTop (𝓝 0) := by
    have hb (k : ℕ) : eLpNorm (J (ψ k)-J φ) 2 P≤ENNReal.ofReal (Real.sqrt (greenCov D (ψ k-φ : DiskTest) (ψ k-φ : DiskTest))) := by
      have hh := ae_diskIlim_add hc hInt hJ (ψ k-φ) φ
      rw [sub_add_cancel] at hh
      have he : J (ψ k)-J φ=ᵐ[P] J (ψ k-φ) := by
        filter_upwards [hh] with ω hω
        simp only [Pi.sub_apply,hω,Pi.add_apply]
        ring
      rw [eLpNorm_congr_ae he]
      exact diskIlim_eLpNorm_le hq ha hs hLaw hc hBc hτ _ (hJ _)
    have ht := (ENNReal.continuous_ofReal.tendsto _).comp (hd.sqrt)
    rw [Real.sqrt_zero,ENNReal.ofReal_zero] at ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) hb
  have hM : TendstoInMeasure P (fun k => J (ψ k)) atTop (J φ) :=
    tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero (fun k => (hJm (ψ k)).aestronglyMeasurable) (hJm φ).aestronglyMeasurable hL
  obtain ⟨ns,hns,hae⟩ := hM.exists_seq_tendsto_ae
  have hcs : Tendsto (fun k => ψ (ns k)) atTop (𝓝 φ) := hcφ.comp hns.tendsto_atTop
  have hHm := measurable_diskGaussField hs.2.1 hτ'.measurable' a.data.length hJ'm
  have hLHS : Tendsto (fun k => ∫ p in E ×ˢ univ,cexp (I*((H p (ψ (ns k)):ℝ):ℂ)) ∂(P.prod gam)) atTop
      (𝓝 (∫ p in E ×ˢ univ,cexp (I*((H p φ:ℝ):ℂ)) ∂(P.prod gam))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · exact (Complex.measurable_exp.comp (measurable_const.mul (Complex.measurable_ofReal.comp
        ((measurable_distOn_apply _).comp hHm)))).aestronglyMeasurable
    · rw [IGBlueprint.Lib.N2_2Mix.norm_cexp_I_mul]
    · exact ((tendsto_const_nhds (x := I)).mul ((Complex.continuous_ofReal.tendsto _).comp
        (((H p).continuous.tendsto φ).comp hcs))).cexp
  have hRHS : Tendsto (fun k => ∫ ω in E,Z (ψ (ns k)) ω ∂P) atTop (𝓝 (∫ ω in E,Z φ ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ fun ω => ?_) (ae_restrict_of_ae ?_)
    · have hVm := measurable_diskVCov hs.2.1 hτ.measurable' a.data.length (ψ (ns k)) (ψ (ns k))
      have hZ : Continuous fun p : ℝ × ℝ => charGaussian (-p.1) p.2 := by unfold charGaussian;fun_prop
      exact (hZ.measurable.comp ((hJm (ψ (ns k))).prodMk hVm)).aestronglyMeasurable
    · have hv := diskVCov_self_nonneg (hc ω) (hInt ω) τ (ψ (ns k))
      unfold Z charGaussian V
      rw [Complex.norm_exp]
      apply Real.exp_le_one_iff.2
      simp [Complex.sub_re,Complex.mul_re]
      linarith
    · filter_upwards [hae] with ω hω
      have hV : Tendsto (fun k => V (ψ (ns k)) ω) atTop (𝓝 (V φ ω)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hb := ((hd.sqrt).mul (hplus.sqrt)).comp hns.tendsto_atTop
        simp only [Real.sqrt_zero,zero_mul,Function.comp_apply] at hb
        exact squeeze_zero (fun _ => norm_nonneg _) (fun k => by
          rw [Real.norm_eq_abs]
          exact diskVCov_abs_sub_le (hc ω) (hInt ω) τ _ _ ) hb
      have hz : Continuous fun p : ℝ × ℝ => charGaussian (-p.1) p.2 := by unfold charGaussian;fun_prop
      exact (hz.tendsto _).comp (hω.prodMk_nhds hV)
  have hEq' (k : ℕ) := hEq (ns k)
  simp_rw [hEq'] at hLHS
  exact tendsto_nhds_unique hLHS hRHS

end IGBlueprint.Lib.N21_1Pair
