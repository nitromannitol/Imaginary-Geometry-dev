import IGBlueprint.Lib.N21_3ConditionalVariance
import IGBlueprint.Lib.N21_2GivenCondDistrib

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
namespace IGBlueprint.Lib.N22_1
open IGBlueprint IGBlueprint.Lib N21_2 N21_3

/-- The first two real conditional moments follow from the full
Gaussian evaluation law, for any finite probability restriction. -/
theorem given_gaussian_moments {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω→X} (hH : Measurable H)
    {Y : Ω→ℝ} (hY : MemLp Y 2 P) (K : Kernel X ℝ) [IsMarkovKernel K]
    (h : Given P H Y K) {N : Ω→ℝ} {v : Ω→ℝ≥0}
    (hG : ∀ᵐ x∂P,K (H x)=gaussianReal (N x) (v x)) :
    P[Y|readSigma P H]=ᵐ[P] N ∧
      P[fun x=>Y x^2|readSigma P H]=ᵐ[P] fun x=>N x^2+(v x:ℝ) := by
  have hK := given_kernel_unique (given_condDistrib h.1 h.2.1) h
  have hL : ∀ᵐ x∂P,condDistrib Y H P (H x)=gaussianReal (N x) (v x) :=
    by
      filter_upwards [hK,hG] with x hx hy
      exact hx.trans hy
  have hi := hY.integrable (by norm_num)
  have hs := hY.integrable_sq
  have h1 := (condExp_read_eq_observed hH hi).trans
    (condExp_ae_eq_integral_condDistrib hH h.2.1 continuous_id.stronglyMeasurable hi)
  have h2 := (condExp_read_eq_observed hH hs).trans
    (condExp_ae_eq_integral_condDistrib hH h.2.1 (continuous_id.pow 2).stronglyMeasurable hs)
  constructor
  · refine h1.trans ?_
    filter_upwards [hL] with x hx
    rw [hx]
    exact integral_id_gaussianReal
  · refine h2.trans ?_
    filter_upwards [hL] with x hx
    rw [hx]
    exact gaussian_second_moment _ _

/-- At every absolute marked stop the variance of a fixed exterior
unit-mass test is a deterministic constant minus capacity. On a
finite restriction, its mean is consequently a martingale with
capacity as its square compensator. -/
theorem center_clock_martingales {Ω X I : Type} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace X] [Preorder I] {P : Measure Ω} [IsProbabilityMeasure P]
    (𝓕 : Filtration I mΩ) (H : I→Ω→X) (hH : ∀ t,Measurable (H t))
    (h𝓕 : ∀ t,𝓕 t=readSigma P (H t)) {Y : Ω→ℝ} (hY : MemLp Y 2 P)
    (N T : I→Ω→ℝ) (hN : StronglyAdapted 𝓕 N) (hT : StronglyAdapted 𝓕 T)
    (C : ℝ) (hV : ∀ t,∀ᵐ x∂P,0≤C-T t x)
    (hG : ∀ t,∃ K : Kernel X ℝ,∃ _ : IsMarkovKernel K,Given P (H t) Y K ∧
      ∀ᵐ x∂P,K (H t x)=gaussianReal (N t x) (C-T t x).toNNReal) :
    Martingale N 𝓕 P ∧ Martingale (fun t x=>N t x^2-T t x) 𝓕 P := by
  have hm (t : I) : P[Y|𝓕 t]=ᵐ[P] N t ∧
      P[fun x=>Y x^2|𝓕 t]=ᵐ[P] fun x=>N t x^2+(C-T t x) := by
    obtain ⟨K,hK,hGiven,hGaussian⟩ := hG t
    letI := hK
    obtain ⟨hmean,hsq⟩ := given_gaussian_moments (hH t) hY K hGiven hGaussian
    rw [h𝓕 t]
    refine ⟨hmean,hsq.trans ?_⟩
    filter_upwards [hV t] with x hx
    rw [Real.coe_toNNReal _ hx]
  refine ⟨(martingale_condExp Y 𝓕 P).congr hN (fun t=>(hm t).1),?_⟩
  let Z := fun x=>Y x^2-C
  have hA : StronglyAdapted 𝓕 (fun t x=>N t x^2-T t x) :=
    fun t=>((hN t).pow 2).sub (hT t)
  refine (martingale_condExp Z 𝓕 P).congr hA fun t=>?_
  have hCE := condExp_sub (m:=𝓕 t) hY.integrable_sq (integrable_const (μ:=P) C)
  rw [condExp_const (𝓕.le t)] at hCE
  refine hCE.trans ?_
  filter_upwards [(hm t).2] with x hx
  change P[fun x=>Y x^2|𝓕 t] x-C=_
  rw [hx]
  ring

end IGBlueprint.Lib.N22_1
