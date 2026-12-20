import IGBlueprint.Lib.N25_5BankKernelIntegral

/-! The actual centered residual has a conditional probability kernel on
ambient distributions. Its fixed test characteristics hold simultaneously
on any countable family of tests. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open IGBlueprint LQGMetric

namespace IGBlueprint.Lib.N25_5BankKernel

/-- Disintegrate the actual residual relative to the original observation
sigma algebra, with no countable-generation hypothesis on the experiment. -/
theorem residual_measure_spec {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {U : Window} {Y : Ω → Fld U} {A : Ω → Set ℂ}
    (h : letI := mΩ; GreenGiven P G Y (fun _ => 0) A) :
    let κ := N25_5BankKernelIntegral.residualMeasure mΩ G P Y
    Measurable[G] κ ∧ (∀ ω, IsProbabilityMeasure (κ ω)) ∧
      (∀ φ : Test U, (fun ω => ∫ T, cis (T φ) ∂κ ω) =ᵐ[P]
        fun ω => charGaussian 0 (greenCov (A ω) φ φ)) ∧
      ∀ F : Ω × Fld U → ℂ,
        Measurable[(G.prod inferInstance)] F →
        Integrable (fun ω => F (ω,Y ω)) P →
        condExp G P (fun ω => F (ω,Y ω)) =ᵐ[P]
          fun ω => ∫ T, F (ω,T) ∂κ ω := by
  letI := mΩ
  have hY := N25_5BankResidual.residual_aemeasurable h
  -- The conditioning identity has target sigma algebra G.
  have hid : Measurable[mΩ,G] (id : Ω → Ω) := measurable_id.mono hG le_rfl
  let k : @Kernel Ω (Fld U) G inferInstance := @condDistrib Ω Ω (Fld U) _ _ _ mΩ G Y id P _
  have hk : @IsMarkovKernel Ω (Fld U) G inferInstance k := by
    letI := G
    dsimp [k]
    infer_instance
  let κ : Ω → Measure (Fld U) := @Kernel.toFun Ω (Fld U) G inferInstance k
  have hκ : Measurable[G] κ := @Kernel.measurable' Ω (Fld U) G inferInstance k
  refine ⟨hκ,fun ω => ?_,?_,?_⟩
  · letI := G
    letI : IsMarkovKernel k := hk
    exact inferInstanceAs (IsProbabilityMeasure (k ω))
  · intro φ
    let f (T : Fld U) := cis (T φ)
    have hf : Measurable f := ((by unfold cis; fun_prop : Measurable cis)).comp (measurable_distOn_apply φ)
    have hi : Integrable (fun ω => f (Y ω)) P := by
      refine Integrable.of_bound (hf.comp_aemeasurable hY).aestronglyMeasurable 1 (ae_of_all _ fun ω => ?_)
      exact (Complex.norm_exp_ofReal_mul_I _).le
    have he := condExp_ae_eq_integral_condDistrib (mβ := G) (X := id) hid hY hf.stronglyMeasurable hi
    rw [MeasurableSpace.comap_id] at he
    change condExp G P (fun ω => f (Y ω)) =ᵐ[P] fun ω => ∫ T, f T ∂κ ω at he
    exact he.symm.trans (h.2.2 φ)
  · intro F hF hi
    have he := condExp_prod_ae_eq_integral_condDistrib (mβ := G) (X := id) hid hY hF.stronglyMeasurable hi
    rw [MeasurableSpace.comap_id] at he
    exact he

/-- Existential form of the actual residual kernel specification. -/
theorem exists_residual_kernel {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {U : Window} {Y : Ω → Fld U} {A : Ω → Set ℂ}
    (h : letI := mΩ; GreenGiven P G Y (fun _ => 0) A) :
    ∃ κ : Ω → Measure (Fld U), Measurable[G] κ ∧ (∀ ω, IsProbabilityMeasure (κ ω)) ∧
      (∀ φ : Test U, (fun ω => ∫ T, cis (T φ) ∂κ ω) =ᵐ[P]
        fun ω => charGaussian 0 (greenCov (A ω) φ φ)) ∧
      ∀ F : Ω × Fld U → ℂ,
        Measurable[(G.prod inferInstance)] F →
        Integrable (fun ω => F (ω,Y ω)) P →
        condExp G P (fun ω => F (ω,Y ω)) =ᵐ[P]
          fun ω => ∫ T, F (ω,T) ∂κ ω := by
  letI := mΩ
  exact ⟨_,residual_measure_spec hG h⟩

end IGBlueprint.Lib.N25_5BankKernel
