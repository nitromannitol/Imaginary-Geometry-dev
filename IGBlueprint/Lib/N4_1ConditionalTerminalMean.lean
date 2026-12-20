import IGBlueprint.Lib.N4_1ConditionalTerminalCovRead

/-! At the terminal stop, the actual predictable sums and bracket are
measurable for the increasing stopped-record sigma algebra. The signed
coupling transfer identity then supplies the full terminal conditional
Gaussian mean as a random distribution. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Integrand N2_2Ito InteractingSLE InteractingSLE.Coupling LQGMetric
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {q : ℝ} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {X : Ω → Stage} {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField}
  {N : Nest} {A : Launch}

/-- Every finite grid read is continuous in the stopping time along the
actual continuous version of the original Brownian innovation. -/
theorem predSum_tendsto_stop (hC : SignedCoupling q A.word P F X B h)
    {τ : ℕ → Ω → ℝ≥0∞} {σ : Ω → ℝ≥0∞} {ω : Ω}
    (hlim : Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) (φ : HTest) (k : ℕ) :
    Tendsto (fun n => predSum (stoppedProcess (noiseC P B) (τ n)) (integrand P X φ) k ω)
      atTop (𝓝 (predSum (stoppedProcess (noiseC P B) σ) (integrand P X φ) k ω)) := by
  have hstop (t : ℝ≥0) : Tendsto (fun n => stoppedProcess (noiseC P B) (τ n) t ω) atTop
      (𝓝 (stoppedProcess (noiseC P B) σ t ω)) := by
    have hl : Tendsto (fun n => min (t:ℝ≥0∞) (τ n ω)) atTop (𝓝 (min (t:ℝ≥0∞) (σ ω))) :=
      tendsto_const_nhds.min hlim
    have hne (ρ : ℝ≥0∞) : min (t:ℝ≥0∞) ρ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
    have ht := (ENNReal.tendsto_toNNReal (hne (σ ω))).comp hl
    have he := (continuous_noiseC hC ω).continuousAt.tendsto.comp ht
    unfold stoppedProcess
    have e (ρ : ℝ≥0∞) : (min (t:ℝ≥0∞) ρ).toNNReal =
        (min (t:WithTop ℝ≥0) ρ).untopA := toNNReal_eq_untopA (hne ρ)
    simpa only [Function.comp_def,e] using he
  unfold predSum elemSum
  exact tendsto_finset_sum _ fun i _ => (tendsto_const_nhds.mul ((hstop _).sub (hstop _)))

/-- Measurability of the actual terminal stochastic integral and its
remaining bracket for the increasing stopped-record sigma algebra. -/
theorem aesm_terminal_record (hq : 0 < q)
    (hC : SignedCoupling q A.word P F X B h) [IsProbabilityMeasure P]
    (r : RecordedDrive A.word X) {τ : ℕ → Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime (driveInfo P A.word X r) (τ n))
    (hτζ : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life)
    (hmono : Monotone τ) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P A.word X r) σ) (hle : ∀ n, τ n ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) (φ ψ : HTest) :
    let G := ⨆ n, (hτ n).measurableSpace
    letI := mΩ
    @AEStronglyMeasurable Ω ℝ _ G mΩ (letI := mΩ; ilimF hC (isStoppingTime_filt hC r hσ) φ) P ∧
      @AEStronglyMeasurable Ω ℝ _ G mΩ (letI := mΩ; vcov P X σ φ ψ) P := by
  let G := ⨆ n, (hτ n).measurableSpace
  letI := mΩ
  have hG : G ≤ mΩ := iSup_le fun n => stop_le (hτ n)
  have hS (k n : ℕ) : @AEStronglyMeasurable Ω ℝ _ G mΩ
      (letI := mΩ; predSum (stoppedProcess (noiseC P B) (τ n)) (integrand P X φ) k) P :=
    (aesm_predSum hC hq r (hτ n) (hτζ n) φ k).mono (le_iSup _ n)
  have hS' (k : ℕ) : @AEStronglyMeasurable Ω ℝ _ G mΩ
      (letI := mΩ; predSum (stoppedProcess (noiseC P B) σ) (integrand P X φ) k) P := by
    apply aesm_of_tendstoInMeasure (fun n => hS k n)
    exact tendstoInMeasure_of_tendsto_ae (fun n => (hS k n).mono hG)
      (hlim.mono fun ω hω => predSum_tendsto_stop hC hω φ k)
  refine ⟨aesm_of_tendstoInMeasure hS' (ilimF_spec hC (isStoppingTime_filt hC r hσ) φ).2.2,?_⟩
  have hv (n : ℕ) : @AEStronglyMeasurable Ω ℝ _ G mΩ (letI := mΩ; vcov P X (τ n) φ ψ) P :=
    (aesm_vcov hC r (hτ n) (hτζ n) φ ψ).mono (le_iSup _ n)
  apply aesm_of_tendstoInMeasure hv
  exact tendstoInMeasure_of_tendsto_ae (fun n => (hv n).mono hG)
    (hlim.mono fun ω hω => vcov_tendsto_stop hC (fun n m hnm => hmono hnm ω) (fun n => hle n ω) hω φ ψ)

/-- The terminal Gaussian character from the general signed-coupling
transfer identity on the increasing record. -/
theorem terminal_condExp_cexp (hq : 0 < q) (hA : A.valid N)
    (hC : SignedCoupling q A.word P F X B h) [IsProbabilityMeasure P]
    (r : RecordedDrive A.word X) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P A.word X r) σ)
    {G : MeasurableSpace Ω} (hG : G ≤ hσ.measurableSpace) (φ : HTest)
    (hI : @AEStronglyMeasurable Ω ℝ _ G mΩ (letI := mΩ; ilimF hC (isStoppingTime_filt hC r hσ) φ) P)
    (hV : @AEStronglyMeasurable Ω ℝ _ G mΩ (letI := mΩ; vcov P X σ φ φ) P) :
    letI := mΩ
    P[fun ω => cexp (I*(h ω φ:ℂ)) | G] =ᵐ[P]
      kexp P X (meanD A.word q φ) σ (ilimF hC (isStoppingTime_filt hC r hσ) φ) φ := by
  letI := mΩ
  have hGm := hG.trans (stop_le hσ)
  obtain ⟨I',hI'm,hII'⟩ := hI
  obtain ⟨v',hv'm,hvv'⟩ := hV
  let g : Ω → ℂ := fun ω => charGaussian (meanD A.word q φ-I' ω) (v' ω)
  have hgm : StronglyMeasurable[G] g :=
    (show Continuous (fun p : ℝ × ℝ => charGaussian (meanD A.word q φ-p.1) p.2) by
      unfold charGaussian; fun_prop).comp_stronglyMeasurable (hI'm.prodMk hv'm)
  have hkg : kexp P X (meanD A.word q φ) σ (ilimF hC (isStoppingTime_filt hC r hσ) φ) φ =ᵐ[P] g := by
    filter_upwards [hII',hvv'] with ω h1 h2
    simp only [kexp,g,h1,h2]
  have hk := (hgm.mono hGm).aestronglyMeasurable.congr hkg.symm
  have hf := ((measurable_cexp_apply φ).comp hC.2.1.2.1).aestronglyMeasurable (μ := P)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hGm ?_ ?_ ?_ ⟨g,hgm,hkg⟩
  · exact Integrable.of_bound hf 1 (ae_of_all _ fun ω => by rw [N2_2Mix.norm_cexp_I_mul])
  · intro s _ _
    exact (Integrable.of_bound hk 1 (ae_of_all _ fun ω => norm_kexp_le hC _ _ _ _ ω)).integrableOn
  · intro s hs _
    exact (setIntegral_cexp_field_eq hC hq hA.1.1 r hσ (hG _ hs) φ).symm

/-- The terminal mean distribution and exact tested stochastic integral,
including when the lifetime is reached. -/
theorem terminal_conditional_mean (hq : 0 < q) (hA : A.valid N)
    (hC : SignedCoupling q A.word P F X B h) [IsProbabilityMeasure P]
    (r : RecordedDrive A.word X) {τ : ℕ → Ω → ℝ≥0∞}
    (hτ : ∀ n, IsStoppingTime (driveInfo P A.word X r) (τ n))
    (hτζ : ∀ n, ∀ᵐ ω ∂P, τ n ω < (X ω).life)
    (hmono : Monotone τ) {σ : Ω → ℝ≥0∞}
    (hσ : IsStoppingTime (driveInfo P A.word X r) σ) (hle : ∀ n, τ n ≤ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (fun n => τ n ω) atTop (𝓝 (σ ω))) :
    let G := ⨆ n, (hτ n).measurableSpace
    letI := mΩ
    ∃ M : Ω → HField, @Measurable Ω HField G _ M ∧
      (∀ φ : HTest, (fun ω => M ω φ) =ᵐ[P]
        fun ω => meanD A.word q φ-ilimF hC (isStoppingTime_filt hC r hσ) φ ω) ∧
      (∀ φ : HTest, P[fun ω => cexp (I*(h ω φ:ℂ)) | G] =ᵐ[P]
        fun ω => charGaussian (M ω φ) (vcov P X σ φ φ ω)) := by
  let G := ⨆ n, (hτ n).measurableSpace
  letI := mΩ
  have hG : G ≤ hσ.measurableSpace := iSup_le fun n => (hτ n).measurableSpace_mono hσ (hle n)
  have hGm := hG.trans (stop_le hσ)
  have hχ (φ : HTest) := terminal_condExp_cexp hq hA hC r hσ hG φ
    (aesm_terminal_record hq hC r hτ hτζ hmono hσ hle hlim φ φ).1
    (aesm_terminal_record hq hC r hτ hτζ hmono hσ hle hlim φ φ).2
  have hχ₀ (ψ : HTest) (t : ℝ) :
      P[fun ω => cexp (I*((t*(h ω-meanD A.word q) ψ:ℝ):ℂ)) | G] =ᵐ[P]
      fun ω => cexp (I*((t*(-ilimF hC (isStoppingTime_filt hC r hσ) ψ ω):ℝ):ℂ)-
        (((1/2)*(t^2*vcov P X σ ψ ψ ω):ℝ):ℂ)) := by
    let c := cexp (-(I*(meanD A.word q (t • ψ):ℂ)))
    have he : (fun ω => cexp (I*((t*(h ω-meanD A.word q) ψ:ℝ):ℂ))) =
        c • fun ω => cexp (I*(h ω (t • ψ):ℂ)) := by
      funext ω
      simp only [Pi.smul_apply,smul_eq_mul,c,← Complex.exp_add,sub_apply,map_smul]
      congr 1
      push_cast
      ring
    rw [he]
    filter_upwards [condExp_smul c (fun ω => cexp (I*(h ω (t • ψ):ℂ))) G,hχ (t • ψ),
      ilimF_smul hC (isStoppingTime_filt hC r hσ) t ψ] with ω h1 h2 h3
    rw [h1,Pi.smul_apply,h2,kexp,charGaussian,h3,vcov_smul_left,vcov_smul_right,show c = cexp (-(I*(meanD A.word q (t • ψ):ℂ))) from rfl,smul_eq_mul,
      ← Complex.exp_add,map_smul]
    congr 1
    push_cast
    ring
  have hmean₀ (ψ : HTest) : P[fun ω => (h ω-meanD A.word q) ψ | G] =ᵐ[P]
      fun ω => -ilimF hC (isStoppingTime_filt hC r hσ) ψ ω :=
    MartMeans.condExp_ae_eq_of_condCharFun
      (((gff_centred hC).process.gaussian.hasGaussianLaw_eval ψ).memLp_two.integrable one_le_two)
      (fun t => hχ₀ ψ t)
  have hcf (ψ : HTest) (t : ℝ) :
      P[fun ω => cexp (I*((t*(h ω-meanD A.word q) ψ:ℝ):ℂ)) | G] =ᵐ[P]
      fun ω => cexp (I*((t*(P[fun ω => (h ω-meanD A.word q) ψ | G]) ω:ℝ):ℂ)) *
        ((Real.exp (-(1/2)*(t^2*vcov P X σ ψ ψ ω)) : ℝ):ℂ) := by
    filter_upwards [hχ₀ ψ t,hmean₀ ψ] with ω h1 h2
    rw [h1,h2,Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    push_cast
    ring
  obtain ⟨M₀,hM₀,hMread⟩ := WholeField.exists_condMean_version (gff_centred hC) hGm hcf
  have hm (φ : HTest) : (fun ω => (M₀ ω+meanD A.word q) φ) =ᵐ[P]
      fun ω => meanD A.word q φ-ilimF hC (isStoppingTime_filt hC r hσ) φ ω := by
    filter_upwards [hMread φ,hmean₀ φ] with ω h1 h2
    simp only [add_apply]
    rw [h1,h2]
    ring
  refine ⟨fun ω => M₀ ω+meanD A.word q,(measurable_add_distOnConst _).comp hM₀,hm,fun φ => ?_⟩
  filter_upwards [hχ φ,hm φ] with ω h1 h2
  rw [h1,kexp,h2]

end IGBlueprint.Lib.N4_1
