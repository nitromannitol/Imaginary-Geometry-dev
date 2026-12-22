import IGBlueprint.Lib.N11_1FinHit
import Mathlib.Probability.Kernel.Condexp
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Martingale.Convergence

/-! # Node 11.1: conditional Gaussian laws along increasing stops -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N11_1FinMar


/-- Equality of integrals over an increasing family of σ-algebras passes to the generated one. -/
theorem int_iSup {Ω : Type} {m0 : MeasurableSpace Ω} {ρ : Measure Ω} {G : ℕ → MeasurableSpace Ω} (hG : Monotone G) (hle : ∀ n, G n ≤ m0)
    {f g : Ω → ℂ} (hf : Integrable f ρ) (hg : Integrable g ρ)
    (h : ∀ n B, MeasurableSet[G n] B → ∫ x in B, f x ∂ρ = ∫ x in B, g x ∂ρ) {B : Set Ω}
    (hB : MeasurableSet[⨆ n, G n] B) : ∫ x in B, f x ∂ρ = ∫ x in B, g x ∂ρ := by
  have hle' : ⨆ n, G n ≤ m0 := iSup_le hle
  let C : Set (Set Ω) := ⋃ n, {s | MeasurableSet[G n] s}
  have hC : ⨆ n, G n = MeasurableSpace.generateFrom C :=
    (MeasurableSpace.generateFrom_iUnion_measurableSet G).symm
  have hpi : IsPiSystem C := by
    intro s hs t ht _
    obtain ⟨n, hn⟩ := mem_iUnion.1 hs
    obtain ⟨m, hm⟩ := mem_iUnion.1 ht
    exact mem_iUnion.2 ⟨max n m, MeasurableSet.inter (hG (le_max_left n m) _ hn)
      (hG (le_max_right n m) _ hm)⟩
  have hU : ∫ x, f x ∂ρ = ∫ x, g x ∂ρ := by
    have := h 0 univ MeasurableSet.univ
    rwa [setIntegral_univ, setIntegral_univ] at this
  refine MeasurableSpace.induction_on_inter (m := ⨆ n, G n)
    (C := fun B _ => ∫ x in B, f x ∂ρ = ∫ x in B, g x ∂ρ) hC hpi (by simp) ?_ ?_ ?_ B hB
  · intro t ht
    obtain ⟨n, hn⟩ := mem_iUnion.1 ht
    exact h n t hn
  · intro t ht hi
    have h1 := integral_add_compl (hle' t ht) hf
    have h2 := integral_add_compl (hle' t ht) hg
    rw [hi] at h1
    have h3 := h1.trans (hU.trans h2.symm)
    exact add_left_cancel h3
  · intro s hd hs hi
    rw [integral_iUnion (fun i => hle' _ (hs i)) hd hf.integrableOn,
      integral_iUnion (fun i => hle' _ (hs i)) hd hg.integrableOn]
    exact tsum_congr hi

/-- **The conditional mean from the conditional characters.** -/
theorem condMean {Ω : Type} {G m0 : MeasurableSpace Ω} [StandardBorelSpace Ω] [Nonempty Ω]
    {ρ : Measure Ω} [IsProbabilityMeasure ρ] (hG : G ≤ m0) {Y : Ω → ℝ} (hY : Measurable Y) (hYi : Integrable Y ρ)
    {a v : Ω → ℝ} (ha : Measurable[G] a) (hv : Measurable[G] v) (hv0 : ∀ᵐ ω ∂ρ, 0 ≤ v ω)
    (h : ∀ q : ℚ, ∀ B, MeasurableSet[G] B → ∫ x in B, cexp (((q : ℝ) * Y x : ℝ) * I) ∂ρ =
      ∫ x in B, cexp (((q : ℝ) * a x : ℝ) * I - ((q : ℝ) ^ 2 * v x / 2 : ℝ)) ∂ρ) :
    ρ[Y | G] =ᵐ[ρ] a := by
  have h1 := condExp_ae_eq_integral_condExpKernel hG hYi
  have h2 : ∀ᵐ ω ∂ρ, ∀ q : ℚ, ∫ y, cexp (((q : ℝ) * Y y : ℝ) * I) ∂condExpKernel ρ G ω =
      cexp (((q : ℝ) * a ω : ℝ) * I - ((q : ℝ) ^ 2 * v ω / 2 : ℝ)) := by
    refine ae_all_iff.2 fun q => ?_
    have hf : Integrable (fun x => cexp (((q : ℝ) * Y x : ℝ) * I)) ρ :=
      Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun x => by
        rw [Complex.norm_exp_ofReal_mul_I])
    have hgm : Measurable[G] fun x => cexp (((q : ℝ) * a x : ℝ) * I -
        ((q : ℝ) ^ 2 * v x / 2 : ℝ)) := by fun_prop
    have h3 := condExp_ae_eq_integral_condExpKernel hG hf
    have h4 : (fun x => cexp (((q : ℝ) * a x : ℝ) * I - ((q : ℝ) ^ 2 * v x / 2 : ℝ))) =ᵐ[ρ]
        ρ[fun x => cexp (((q : ℝ) * Y x : ℝ) * I) | G] := by
      refine ae_eq_condExp_of_forall_setIntegral_eq hG hf (fun B hB _ => ?_)
        (fun B hB _ => (h q B hB).symm) hgm.stronglyMeasurable.aestronglyMeasurable
      refine Integrable.integrableOn (Integrable.of_bound
        (hgm.mono hG le_rfl).aestronglyMeasurable 1 ?_)
      filter_upwards [hv0] with x hx
      rw [Complex.norm_exp]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, zero_sub]
      exact Real.exp_le_one_iff.2 (by have := sq_nonneg (q : ℝ); nlinarith)
    filter_upwards [h3, h4] with ω h5 h6
    rw [← h5, ← h6]
  filter_upwards [h1, h2, hv0] with ω h3 h4 h5
  rw [h3]
  have h6 : (condExpKernel ρ G ω).map Y = gaussianReal (a ω) (v ω).toNNReal := by
    have : IsProbabilityMeasure ((condExpKernel ρ G ω).map Y) :=
      (Measure.isProbabilityMeasure_map_iff (hY.aemeasurable)).2 inferInstance
    refine Measure.ext_of_charFun ?_
    refine Continuous.ext_on (Rat.denseRange_cast (𝕜 := ℝ)) continuous_charFun
      continuous_charFun ?_
    rintro _ ⟨q, rfl⟩
    rw [charFun_gaussianReal, charFun_apply_real, integral_map hY.aemeasurable (by fun_prop)]
    have h7 := h4 q
    push_cast at h7 ⊢
    rw [Real.coe_toNNReal _ h5]
    convert h7 using 2
    ring
  have h8 := integral_id_gaussianReal (μ := a ω) (v := (v ω).toNNReal)
  rw [← h6, integral_map hY.aemeasurable (by fun_prop)] at h8
  exact h8

end IGBlueprint.Lib.N11_1FinMar
