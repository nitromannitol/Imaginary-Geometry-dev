import IGBlueprint.Lib.N3_2ObservablePocket
import InteractingSLE.Spec.Sec7.Lemma72CLocal
import InteractingSLE.GFF.LocalSets.SubdomainLaw

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N3_2
open IGBlueprint InteractingSLE QuantumZipper LQGMetric
open IGBlueprint.Lib.N4_5ZR IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5KernelMean

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Remove a measurable conditional Gaussian phase. -/
theorem center_actual_charFun {𝒢 : MeasurableSpace Ω} (h𝒢 : 𝒢 ≤ mΩ)
    {X M v : Ω→ℝ} (hX : Measurable[mΩ, inferInstance] X) (hM : Measurable[𝒢] M)
    (hc : P[fun ω=>cis (X ω) | 𝒢] =ᵐ[P] fun ω=>charGaussian (M ω) (v ω)) :
    P[fun ω=>Complex.exp (Complex.I*((X ω-M ω:ℝ):ℂ)) | 𝒢] =ᵐ[P]
      fun ω=>((Real.exp (-(1/2)*v ω):ℝ):ℂ) := by
  letI : MeasurableSpace Ω := mΩ
  let W : Ω→ℂ := fun ω=>Complex.exp (-(Complex.I*(M ω:ℂ)))
  have hWm : StronglyMeasurable[𝒢] W := (Complex.measurable_exp.comp
    ((measurable_const.mul (Complex.measurable_ofReal.comp hM)).neg)).stronglyMeasurable
  have hWb : ∀ ω,‖W ω‖ ≤ 1 := fun ω=>by
    simp only [W,neg_mul_eq_mul_neg,←Complex.ofReal_neg,Complex.norm_exp_I_mul_ofReal]; rfl
  have hF : Integrable (fun ω=>cis (X ω)) P := by
    simpa only [cis,mul_comm] using GFF.integrable_exp_I_mul (P:=P) hX
  have hWF := hF.bdd_mul (hWm.mono h𝒢).aestronglyMeasurable (Eventually.of_forall hWb)
  have hp := condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ) hWm
    (by simpa [ContinuousLinearMap.mul_apply'] using hWF) hF
  have he : (fun ω=>Complex.exp (Complex.I*((X ω-M ω:ℝ):ℂ))) =
      fun ω=>(ContinuousLinearMap.mul ℝ ℂ) (W ω) (cis (X ω)) := by
    funext ω
    simp only [W,cis,ContinuousLinearMap.mul_apply',Complex.ofReal_sub,←Complex.exp_add]
    congr 1; ring
  rw [he]
  filter_upwards [hp,hc] with ω h1 h2
  rw [h1,ContinuousLinearMap.mul_apply',h2]
  rw [show (↑(Real.exp (-(1/2)*v ω)):ℂ)=Complex.exp (↑(-(1/2)*v ω:ℝ)) from Complex.ofReal_exp _]
  simp only [W,charGaussian,←Complex.exp_add,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
  congr 1; ring

/-- Transfer the actual completed-path conditional Gaussian law to any
realization of its paired measure. -/
theorem actual_chord_charFun {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready)
    {C : Ω→Curve} {f : Ω→HField} (hC : Measurable C) (hf : Measurable f)
    (hp : PathOf k w P f C) (φ : HTest) :
    letI : IsProbabilityMeasure (paired k w) := isProb_paired hk hw
    P[fun ω=>cis (f ω φ) | MeasurableSpace.comap C inferInstance] =ᵐ[P]
      fun ω=>charGaussian (kernelMean k w φ (C ω)) (zeroGFFTestCov (offTr (C ω)) φ φ) := by
  letI : IsProbabilityMeasure (paired k w) := isProb_paired hk hw
  obtain ⟨M,hMm,hMp,hmean,hχ⟩ := actual_observable_pocket_kernel hk hw
  have hPair := hp.2
  have hClaw : P.map C=(paired k w).map Prod.fst := by
    rw [←hPair,Measure.map_map measurable_fst (hC.prodMk hf)]; rfl
  let F : HField→ℂ := fun u=>cis (u φ)
  have hF : Measurable F := Complex.measurable_exp.comp
    ((Complex.measurable_ofReal.comp (measurable_distOn_apply φ)).mul measurable_const)
  have hi : Integrable (F ∘ f) P := by
    apply Integrable.of_bound (hF.comp hf).aestronglyMeasurable 1
    exact Eventually.of_forall fun ω=>IGBlueprint.Lib.N4_5L.norm_cis_le (f ω φ)
  have hK := condExp_ae_eq_integral_condDistrib hC hf.aemeasurable hF.stronglyMeasurable hi
  have hKD (μ ν : Measure (Curve × HField)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
      (e : μ = ν) : μ.condKernel = ν.condKernel := by subst ν; rfl
  have heK : condDistrib f C P=(paired k w).condKernel := by rw [condDistrib]; exact hKD _ _ hPair
  rw [heK] at hK
  refine hK.trans ?_
  filter_upwards [ae_of_ae_map hC.aemeasurable (hClaw.symm ▸ hχ φ)] with ω hω
  exact hω

/-- If additional history marks preserve the Gaussian covariance off the
completed chord, even the finer conditional mean is the observable
completed-chord kernel mean. -/
theorem actual_chord_mean_under_marks {k : ℝ} {w : Word} (hk : ordinary k) (hw : w.ready)
    {C : Ω→Curve} {f g : Ω→HField} (hC : Measurable C) (hf : Measurable f)
    (hp : PathOf k w P f C) {𝒦 : MeasurableSpace Ω} (h𝒦 : 𝒦 ≤ mΩ)
    (hC𝒦 : Measurable[𝒦] C) (hg : Measurable[𝒦] g)
    (hG : @IsCondZeroBoundaryGFF Ω mΩ P 𝒦 (fun ω=>(offTr (C ω):Set ℂ)) (fun ω=>f ω-g ω))
    (φ : HTest) :
    letI : IsProbabilityMeasure (paired k w) := isProb_paired hk hw
    ∀ᵐ ω ∂P,g ω φ=kernelMean k w φ (C ω) := by
  letI : IsProbabilityMeasure (paired k w) := isProb_paired hk hw
  let 𝒢 := MeasurableSpace.comap C (inferInstance : MeasurableSpace Curve)
  letI : MeasurableSpace Ω := mΩ
  have hle : 𝒢 ≤ 𝒦 := hC𝒦.comap_le
  have hle' : 𝒢 ≤ mΩ := hle.trans h𝒦
  have hCm : Measurable[𝒢] C := Measurable.of_comap_le le_rfl
  have hscale (a : ℝ) (c : Curve) : kernelMean k w (a • φ) c=a*kernelMean k w φ c := by
    unfold kernelMean
    simp only [map_smul,smul_eq_mul,integral_const_mul]
  have hn : ∀ n : ℕ,∀ᵐ ω ∂P,Real.cos (((n:ℝ)+1)⁻¹*(g ω φ-kernelMean k w φ (C ω)))=1 := by
    intro n
    let a : ℝ := ((n:ℝ)+1)⁻¹
    have hMm : Measurable[𝒢] (fun ω=>kernelMean k w (a • φ) (C ω)) :=
      (measurable_kernelMean (a • φ)).comp hCm
    have hc := center_actual_charFun hle' ((measurable_distOn_apply (a • φ)).comp hf) hMm
      (actual_chord_charFun hk hw hC hf hp (a • φ))
    have hc' := hG (a • φ)
    simp only [sub_apply] at hc'
    have hcos := LocalSets.ae_cos_eq_one_of_condCharFun hle h𝒦
      ((measurable_distOn_apply (a • φ)).comp hf) hMm
      ((measurable_distOn_apply (a • φ)).comp hg) hc hc'
      (G:=univ) MeasurableSet.univ (ae_of_all _ fun _ _=>rfl)
    filter_upwards [hcos] with ω hω
    simpa only [Function.comp_apply,map_smul,smul_eq_mul,hscale,←mul_sub,a] using hω (mem_univ ω)
  filter_upwards [ae_all_iff.2 hn] with ω hω
  exact sub_eq_zero.1 (LocalSets.eq_zero_of_forall_cos_eq_one hω)

end IGBlueprint.Lib.N3_2
