import Mathlib.MeasureTheory.Integral.Prod
import QuantumZipper.Proofs.ItoLite.OptionalStopping

/-! # S07H, file K: an integral of martingales over a parameter is a martingale (general lemma) -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace MoT.S07H

variable {X : Type*} [MeasurableSpace X]

theorem sm_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure X} [SFinite μ] {ψ : X → ℝ} (hψ : Measurable ψ) {Y : X → Ω → ℝ}
    (hY : Measurable (Function.uncurry Y)) : StronglyMeasurable fun ω => ∫ x, ψ x * Y x ω ∂μ := by
  have h : Measurable (Function.uncurry fun (ω : Ω) (x : X) => ψ x * Y x ω) :=
    (hψ.comp measurable_snd).mul (hY.comp measurable_swap)
  exact h.stronglyMeasurable.integral_prod_right

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}

theorem martingale_integral [IsProbabilityMeasure P] {μ : Measure X} [SFinite μ] {ψ : X → ℝ} (hψ : Measurable ψ) (hψi : Integrable ψ μ)
    {Y : X → ℝ≥0 → Ω → ℝ} {K : ℝ} (hY : ∀ x, Martingale (Y x) 𝓕 P)
    (hm : ∀ t, Measurable[(inferInstance : MeasurableSpace X).prod (𝓕 t)] fun q : X × Ω => Y q.1 t q.2)
    (hK : ∀ x t ω, |Y x t ω| ≤ K) :
    Martingale (fun t ω => ∫ x, ψ x * Y x t ω ∂μ) 𝓕 P := by
  have ha (t : ℝ≥0) : StronglyMeasurable[𝓕 t] fun ω => ∫ x, ψ x * Y x t ω ∂μ :=
    @sm_integral X _ Ω (𝓕 t) μ _ ψ hψ (fun x => Y x t) (hm t)
  have hb (t : ℝ≥0) (ω : Ω) : ‖∫ x, ψ x * Y x t ω ∂μ‖ ≤ ∫ x, ‖ψ x‖ * K ∂μ := by
    refine norm_integral_le_of_norm_le (hψi.norm.mul_const K) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hK x t ω) (norm_nonneg _)
  refine QuantumZipper.ItoLite.martingale_of_setIntegral_eq_nnreal ha
    (fun t => Integrable.of_bound ((ha t).mono (𝓕.le t)).aestronglyMeasurable _ (Eventually.of_forall (hb t))) fun s t hst A hA => ?_
  have hswap (t : ℝ≥0) : ∫ ω in A, ∫ x, ψ x * Y x t ω ∂μ ∂P = ∫ x, ψ x * ∫ ω in A, Y x t ω ∂P ∂μ := by
    have hm' : Measurable fun q : X × Ω => Y q.1 t q.2 :=
      (hm t).mono (sup_le_sup le_rfl (MeasurableSpace.comap_mono (𝓕.le t))) le_rfl
    have hi : Integrable (fun q : X × Ω => ψ q.1 * Y q.1 t q.2) (μ.prod (P.restrict A)) := by
      refine Integrable.mono' (g := fun q : X × Ω => ‖ψ q.1‖ * K) ?_ ((hψ.comp measurable_fst).mul hm').aestronglyMeasurable
        (Eventually.of_forall fun q => ?_)
      · exact (hψi.norm.mul_const K).comp_fst _
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hK _ t _) (norm_nonneg _)
    rw [← integral_integral_swap hi]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; rw [integral_const_mul])
  rw [hswap, hswap]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only
  rw [(hY x).setIntegral_eq hst hA]

/-- Joint measurability of a function which is continuous in the parameter. -/
theorem measurable_joint {Ω : Type*} [MeasurableSpace Ω] {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [OpensMeasurableSpace X] {Y : X → Ω → ℝ} (hc : ∀ ω, Continuous fun x => Y x ω)
    (hm : ∀ x, Measurable (Y x)) : Measurable fun q : X × Ω => Y q.1 q.2 :=
  measurable_uncurry_of_continuous_of_measurable hc hm

end MoT.S07H
