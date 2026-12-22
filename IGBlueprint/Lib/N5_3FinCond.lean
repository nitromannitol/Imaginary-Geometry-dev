import IGBlueprint.Lib.N5_3FinFiber
import IGBlueprint.Lib.N5_3FinKer

/-! For a fixed first curve: the field given the second curve has the kernel law off both curves. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N5_3Fin
open IGBlueprint N6_6Region IGBlueprint.Lib.N4_5J IGBlueprint.Lib.N4_5K IGBlueprint.Lib.N4_5ZR

variable {σ : Side} {c y : Curve} {k e b : ℝ} {w₁ w₂ : Word} {μ : Measure HField}

/-- What the kernel `N` of field laws off a pair of curves does. -/
def Kernelizes (N : Kernel (Curve × Curve) HField) (g : (Curve × Curve) × ℂ → ℝ) (d : ℝ)
    (S : Set HField) : Prop :=
  ∀ x ∈ ThinPair d, LocallyIntegrableOn (fun z => g (x, z)) (off2 x) →
    ∀ ν : Measure HField, IsProbabilityMeasure ν → (∀ᵐ u ∂ν, u ∈ S) →
    Chars x (fun z => g (x, z)) ν → N x = ν

theorem Fiber.disintegrate (h : Fiber k w₁ w₂ b e σ c μ) {M₁ : ℂ → ℝ}
    (hP₁ : ∀ p : Pocket, p.ofChord c → PointMean k w₁ p M₁)
    (hχ : ∀ Φ : HTest, tsupport (Φ : ℂ → ℝ) ⊆ offTr c →
      ∫ u, Complex.exp (Complex.I * (u Φ : ℂ)) ∂μ = gCF (offTr c) M₁ Φ)
    {g : (Curve × Curve) × ℂ → ℝ} (hg : Measurable g) {N : Kernel (Curve × Curve) HField}
    [IsMarkovKernel N] {d : ℝ} {S : Set HField} (hN : Kernelizes N g d S) (hS : MeasurableSet S)
    (hμS : ∀ᵐ u ∂μ, u ∈ S)
    (hloc : ∀ᵐ y ∂μ.map (draw k w₂ b e σ h.good),
      LocallyIntegrableOn (fun z => g ((c, y), z)) (off2 (c, y)))
    (hthin : ∀ᵐ u ∂μ, (c, draw k w₂ b e σ h.good u) ∈ ThinPair d)
    (hJ : ∀ᵐ u ∂μ, Duo c (draw k w₂ b e σ h.good u) σ ∧
      Joint k w₁ w₂ e c (draw k w₂ b e σ h.good u) σ
        fun z => g ((c, draw k w₂ b e σ h.good u), z)) :
    μ.map (fun u => (draw k w₂ b e σ h.good u, u)) =
      (μ.map (draw k w₂ b e σ h.good)) ⊗ₘ
        N.comap (fun y : Curve => (c, y)) measurable_prodMk_left := by
  have := h.prob
  have hD := h.measurable_draw
  have hT : Measurable fun u => (draw k w₂ b e σ h.good u, u) := hD.prodMk measurable_id
  set ρ := μ.map fun u => (draw k w₂ b e σ h.good u, u) with hρ
  have hρP : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 h.prob
  have hfst : ρ.fst = μ.map (draw k w₂ b e σ h.good) := by
    rw [Measure.fst, hρ, Measure.map_map measurable_fst hT]; rfl
  have hfP : IsProbabilityMeasure (μ.map (draw k w₂ b e σ h.good)) :=
    (Measure.isProbabilityMeasure_map_iff hD.aemeasurable).2 h.prob
  rw [← hfst] at hfP hloc ⊢
  have hdis := ρ.disintegrate ρ.condKernel
  -- support
  have h1 : ∀ᵐ y ∂ρ.fst, ∀ᵐ u ∂ρ.condKernel y, u ∈ S := by
    have h2 : ∀ᵐ x ∂ρ, x.2 ∈ S := by
      rw [hρ, ae_map_iff hT.aemeasurable (hS.preimage measurable_snd)]
      exact hμS
    rw [← hdis] at h2
    exact Measure.ae_ae_of_ae_compProd h2
  have h3 : ∀ᵐ y ∂ρ.fst, (c, y) ∈ ThinPair d := by
    rw [hfst, ae_map_iff hD.aemeasurable ((measurableSet_thinPair d).preimage measurable_prodMk_left)]
    exact hthin
  -- characters
  have h4 : ∀ᵐ y ∂ρ.fst, Chars (c, y) (fun z => g ((c, y), z)) (ρ.condKernel y) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun j => ?_
    let E : Set Curve := {y | ob s ⊆ off2 (c, y)}
    have hE : MeasurableSet E := (measurableSet_ob_off s).preimage measurable_prodMk_left
    let F₁ : Curve → ℂ := fun y => ∫ u, Complex.exp (Complex.I * (u (ψt s j) : ℂ)) ∂ρ.condKernel y
    let F₂ : Curve → ℂ := fun y => gCF (off2 (c, y)) (fun z => g ((c, y), z)) (ψt s j)
    have hF₁ : Measurable F₁ :=
      ((measurable_cexp (ψt s j)).stronglyMeasurable.integral_kernel (κ := ρ.condKernel)).measurable
    have hF₂ : Measurable F₂ := (measurable_gCF2 hg (ψt s j)).comp measurable_prodMk_left
    have b₁ : ∀ y, ‖F₁ y‖ ≤ 1 := fun y => (norm_integral_le_of_norm_le_const (C := 1)
      (Eventually.of_forall fun u => (Complex.norm_exp_I_mul_ofReal _).le)).trans (by simp)
    have b₂ : ∀ y, ‖F₂ y‖ ≤ 1 := fun y => norm_gCF_le (off2_sub _) _ _
    have i₁ : Integrable F₁ ρ.fst := Integrable.of_bound hF₁.aestronglyMeasurable 1 (ae_of_all _ b₁)
    have i₂ : Integrable F₂ ρ.fst := Integrable.of_bound hF₂.aestronglyMeasurable 1 (ae_of_all _ b₂)
    have key : E.indicator F₁ =ᵐ[ρ.fst] E.indicator F₂ := by
      refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (i₁.indicator hE) (i₂.indicator hE)
        fun A hA _ => ?_
      rw [setIntegral_indicator hE, setIntegral_indicator hE]
      have hAE := hA.inter hE
      have hex : Measurable fun x : Curve × HField => Complex.exp (Complex.I * (x.2 (ψt s j) : ℂ)) :=
        (measurable_cexp _).comp measurable_snd
      have e1 : ∫ y in A ∩ E, F₁ y ∂ρ.fst = ∫ u in draw k w₂ b e σ h.good ⁻¹' (A ∩ E),
          Complex.exp (Complex.I * (u (ψt s j) : ℂ)) ∂μ := by
        have e2 := Measure.setIntegral_condKernel_univ_right (ρ := ρ) hAE
          (f := fun x : Curve × HField => Complex.exp (Complex.I * (x.2 (ψt s j) : ℂ)))
          (Integrable.of_bound hex.aestronglyMeasurable 1 (Eventually.of_forall fun u =>
            (Complex.norm_exp_I_mul_ofReal _).le)).integrableOn
        refine e2.trans ?_
        rw [hρ, setIntegral_map (hAE.prod MeasurableSet.univ) hex.aestronglyMeasurable
          hT.aemeasurable]
        congr 2
        ext u; simp
      have e3 : ∫ y in A ∩ E, F₂ y ∂ρ.fst = ∫ u in draw k w₂ b e σ h.good ⁻¹' (A ∩ E),
          F₂ (draw k w₂ b e σ h.good u) ∂μ := by
        rw [hfst, setIntegral_map hAE hF₂.aestronglyMeasurable hD.aemeasurable]
      rw [e1, e3]
      exact h.setIntegral_char hP₁ hχ (m := fun y z => g ((c, y), z)) hJ (ψt s j) hAE
        fun y hy => (tsupport_ψt s j).trans hy.2
    filter_upwards [key] with y hy hs
    have hyE : y ∈ E := hs
    rwa [indicator_of_mem hyE, indicator_of_mem hyE] at hy
  have h5 : ∀ᵐ y ∂ρ.fst, ρ.condKernel y = N.comap (fun y : Curve => (c, y)) measurable_prodMk_left y := by
    filter_upwards [h1, h3, h4, hloc] with y y1 y3 y4 y5
    exact (hN (c, y) y3 y5 _ inferInstance y1 y4).symm
  conv_lhs => rw [← hdis]
  exact Measure.compProd_congr h5

end IGBlueprint.Lib.N5_3Fin
