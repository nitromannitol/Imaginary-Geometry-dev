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
and variances imply the required square integrability of the actual
field evaluation. -/
theorem memLp_of_bounded_gaussian_given {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω→X} (hH : Measurable H)
    {Y : Ω→ℝ} (K : Kernel X ℝ) [IsMarkovKernel K] (h : Given P H Y K)
    {N : Ω→ℝ} {v : Ω→ℝ≥0} {C D : ℝ} (hC : 0≤C) (hD : 0≤D)
    (hG : ∀ᵐ x∂P,K (H x)=gaussianReal (N x) (v x))
    (hB : ∀ᵐ x∂P,|N x|≤C ∧ (v x:ℝ)≤D) :
    MemLp Y 2 P := by
  let μ := P.map H
  let f (y : ℝ) := y^2
  have hf : StronglyMeasurable f := (continuous_id.pow 2).stronglyMeasurable
  have hKInt : ∀ᵐ z∂μ,Integrable f (K z) := by
    apply (ae_map_iff hH.aemeasurable (ProbabilityTheory.measurableSet_integrable (κ:=K) hf)).2
    filter_upwards [hG] with x hx
    change Integrable f (K (H x))
    rw [hx]
    exact (memLp_id_gaussianReal (μ:=N x) (v:=v x) 2).integrable_sq
  let M (z : X) := ∫ y,‖f y‖∂K z
  have hm : Measurable M := hf.norm.integral_kernel.measurable
  have hMb : ∀ᵐ z∂μ,‖M z‖≤C^2+D := by
    apply (ae_map_iff hH.aemeasurable (measurableSet_le hm.norm measurable_const)).2
    filter_upwards [hG,hB] with x hx hb
    change ‖∫ y,‖y^2‖∂K (H x)‖≤C^2+D
    rw [hx]
    simp_rw [Real.norm_of_nonneg (sq_nonneg _)]
    rw [gaussian_second_moment,Real.norm_of_nonneg (by positivity)]
    exact add_le_add (by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) hb.1 2) hb.2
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
  apply (memLp_two_iff_integrable_sq h.2.1.aestronglyMeasurable).2
  exact (integrable_map_measure (hf.comp_measurable measurable_snd).aestronglyMeasurable
    (hH.aemeasurable.prodMk h.2.1)).1 hi

end IGBlueprint.Lib.N22_1
