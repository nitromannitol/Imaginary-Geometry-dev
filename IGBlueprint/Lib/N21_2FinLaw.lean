import IGBlueprint.Lib.N21_2FinCE
import IGBlueprint.Lib.N21_2FinMod

/-! # Node 21.2: tools for laws on sequences

A finite law on a product of lines is determined by the characters of finite sums (`pi_law`).
Integral identities for conditional means admit bounded factors (`CE.mul`). Centred Gaussian
variables with small variance are small in probability (`small_of_char`). -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_2Fin

open N21_2 (cis_add cis_int continuous_cis chiFun continuous_chiFun proj measurable_proj
  ext_of_restrict ext_of_chi)

theorem pi_law {ι : Type} {μ ν : Measure (ι → ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (J : Finset ι) (u : J → ℝ), (∫ x, cis (∑ j, u j * x j) ∂μ) = ∫ x, cis (∑ j, u j * x j) ∂ν) : μ = ν := by
  let c : (ι → ℝ) → (ι → ℝ) × AddCircle (1 : ℝ) := fun g => (g, 0)
  have hc : Measurable c := measurable_id.prodMk measurable_const
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have he : μ.map c = ν.map c := by
    refine ext_of_restrict fun J => ?_
    apply ext_of_chi
    intro u n
    have hj := measurable_proj (T := (1 : ℝ)) J
    rw [Measure.map_map hj hc, Measure.map_map hj hc,
      integral_map (hj.comp hc).aemeasurable (continuous_chiFun u n).aestronglyMeasurable,
      integral_map (hj.comp hc).aemeasurable (continuous_chiFun u n).aestronglyMeasurable]
    have hk : ∀ g : ι → ℝ, chiFun u n ((proj J ∘ c) g) = cis (∑ j, u j * g j) := by
      intro g
      simp only [chiFun, proj, c, Function.comp_apply]
      rw [show fourier n (0 : AddCircle (1 : ℝ)) = 1 by simp, mul_one]
      rfl
    simp only [hk]
    exact h _ _
  have h2 := congrArg (Measure.map Prod.fst) he
  rwa [Measure.map_map measurable_fst hc, Measure.map_map measurable_fst hc,
    show Prod.fst ∘ c = id from rfl, Measure.map_id, Measure.map_id] at h2

section CE

variable {Ω X : Type} [mΩ : MeasurableSpace Ω] [MeasurableSpace X]

/-- Bounded factors which are read from the observation. -/
theorem CE.mul {P : Measure Ω} [IsFiniteMeasure P] {H : Ω → X} (hH : AEMeasurable H P)
    {f : Ω → ℂ} (hf : Integrable f P) {g : X → ℂ} (hg : Measurable g)
    (hgi : Integrable (fun x => g (H x)) P) (h : CE P H f g) {c : X → ℂ} (hc : Measurable c) (hcb : ∀ x, ‖c x‖ ≤ 1) :
    ∫ x, c (H x) * f x ∂P = ∫ x, c (H x) * g (H x) ∂P := by
  have h1 := h.condExp hH hf hg hgi
  have hm : AEStronglyMeasurable[readSigma P H] (fun x => c (H x)) P := by
    refine ⟨fun x => c (hH.mk H x), ?_, hH.ae_eq_mk.mono fun x hx => by simp only [hx]⟩
    refine Measurable.stronglyMeasurable fun B hB => ?_
    refine N21_2FinK.mem_readSigma.2 ⟨(hc.comp hH.measurable_mk) hB, c ⁻¹' B, hc hB, ?_⟩
    filter_upwards [hH.ae_eq_mk] with y hy
    show c (hH.mk H y) ∈ B ↔ c (H y) ∈ B
    rw [hy]
  have h2 := condExp_aestronglyMeasurable_bilin_of_bound (ContinuousLinearMap.mul ℝ ℂ) (N21_3.readSigma_le P H)
    hm hf 1 (Eventually.of_forall fun x => hcb _)
  have h3 := integral_condExp (μ := P) (f := fun x => (ContinuousLinearMap.mul ℝ ℂ) (c (H x)) (f x))
    (N21_3.readSigma_le P H)
  simp only [ContinuousLinearMap.mul_apply'] at h2 h3
  rw [← h3, integral_congr_ae h2]
  refine integral_congr_ae ?_
  filter_upwards [h1] with x hx
  rw [hx]

end CE

/-- A variable with the characters of a centred Gaussian variable has its Chebyshev bound. -/
theorem small_of_char {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) {c : ℝ} (h : ∀ t : ℝ, ∫ x, cis (t * X x) ∂P = charGaussian 0 (t ^ 2 * c))
    {ε : ℝ} (hε : 0 < ε) : P {x | ε ≤ |X x|} ≤ ENNReal.ofReal (c / ε ^ 2) := by
  have hc : 0 ≤ c := by
    have h1 := norm_integral_le_of_norm_le_const (μ := P) (f := fun x => cis (1 * X x)) (C := 1)
      (Eventually.of_forall fun x => (by unfold cis; exact (Complex.norm_exp_ofReal_mul_I _).le))
    have h2 : ‖charGaussian 0 ((1 : ℝ) ^ 2 * c)‖ = Real.exp (-c / 2) := by
      unfold charGaussian
      rw [Complex.norm_exp]
      congr 1
      simp
      ring
    rw [h, h2, probReal_univ, mul_one, Real.exp_le_one_iff] at h1
    linarith
  have hmap : P.map X = gaussianReal 0 c.toNNReal := by
    have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX).2 inferInstance
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [charFun_apply_real, integral_map hX (by fun_prop), charFun_gaussianReal]
    have h1 := h t
    unfold cis charGaussian at h1
    push_cast at h1
    rw [h1, Real.coe_toNNReal _ hc]
    congr 1
    push_cast; ring
  have h3 := meas_ge_le_variance_div_sq (μ := gaussianReal 0 c.toNNReal) (X := id) (memLp_id_gaussianReal 2) hε
  rw [variance_id_gaussianReal] at h3
  simp only [id_eq, integral_id_gaussianReal, sub_zero, Real.coe_toNNReal _ hc] at h3
  rw [← hmap, Measure.map_apply_of_aemeasurable hX (measurableSet_le measurable_const (continuous_abs.measurable))] at h3
  exact h3

end IGBlueprint.Lib.N21_2Fin
