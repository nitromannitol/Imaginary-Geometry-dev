import IGBlueprint.Lib.N21_3ConditionalVariance
import IGBlueprint.Lib.N21_2GivenCondDistrib
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_3

/-- On a finite early-center restriction, bounded conditional centers
and variances imply the required exponential integrability of the actual
field evaluation. -/
theorem exp_integrable_of_bounded_gaussian_given {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω→X} (hH : Measurable H)
    {Y : Ω→ℝ} (K : Kernel X ℝ) [IsMarkovKernel K] (h : Given P H Y K)
    {N : Ω→ℝ} {v : Ω→ℝ≥0} {C D : ℝ} (hC : 0≤C) (hD : 0≤D)
    (hG : ∀ᵐ x∂P,K (H x)=gaussianReal (N x) (v x))
    (hB : ∀ᵐ x∂P,|N x|≤C ∧ (v x:ℝ)≤D) (a : ℝ) :
    Integrable (fun x=>Real.exp (a*Y x)) P := by
  let μ := P.map H
  let f (y : ℝ) := Real.exp (a*y)
  have hf : StronglyMeasurable f := (Real.continuous_exp.comp (continuous_const.mul continuous_id)).stronglyMeasurable
  have hKInt : ∀ᵐ z∂μ,Integrable f (K z) := by
    apply (ae_map_iff hH.aemeasurable (ProbabilityTheory.measurableSet_integrable (κ:=K) hf)).2
    filter_upwards [hG] with x hx
    change Integrable f (K (H x))
    rw [hx]
    exact integrable_exp_mul_gaussianReal (μ:=N x) (v:=v x) a
  let M (z : X) := ∫ y,‖f y‖∂K z
  have hm : Measurable M := hf.norm.integral_kernel.measurable
  have hMb : ∀ᵐ z∂μ,‖M z‖≤Real.exp (|a| * C+D*a^2/2) := by
    apply (ae_map_iff hH.aemeasurable (measurableSet_le hm.norm measurable_const)).2
    filter_upwards [hG,hB] with x hx hb
    change ‖∫ y,‖Real.exp (a*y)‖∂K (H x)‖≤Real.exp (|a| * C+D*a^2/2)
    rw [hx]
    simp_rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    change ‖mgf id (gaussianReal (N x) (v x)) a‖≤_
    rw [mgf_id_gaussianReal,Real.norm_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.2
    have h1 : N x*a≤|a| * C := by
      calc N x*a≤|N x*a| := le_abs_self _
           _=|a| * |N x| := by rw [abs_mul,mul_comm]
           _≤_ := mul_le_mul_of_nonneg_left hb.1 (abs_nonneg _)
    have h2 := mul_le_mul_of_nonneg_right hb.2 (sq_nonneg a)
    linarith
  have hMi : Integrable M μ := Integrable.of_bound hm.aestronglyMeasurable _ hMb
  have hi : Integrable (f∘(Prod.snd : X×ℝ→ℝ)) (μ ⊗ₘ K) :=
    (Measure.integrable_compProd_iff (hf.comp_measurable measurable_snd).aestronglyMeasurable).2 ⟨hKInt,hMi⟩
  have hpair : P.map (fun x=>(H x,Y x))=μ ⊗ₘ K := by
    apply Measure.ext_prod
    intro A B hA hB
    rw [Measure.map_apply_of_aemeasurable (hH.aemeasurable.prodMk h.2.1) (hA.prod hB),
      Measure.compProd_apply_prod hA hB,setLIntegral_map hA (K.measurable_coe hB) hH]
    exact h.2.2.2.2 A B hA hB
  rw [←hpair] at hi
  exact (integrable_map_measure (hf.comp_measurable measurable_snd).aestronglyMeasurable
    (hH.aemeasurable.prodMk h.2.1)).1 hi

end IGBlueprint.Lib.N22_1
