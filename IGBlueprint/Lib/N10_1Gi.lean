import IGBlueprint.Lib.N10_1Stop

/-!
# Node 10.1: integrability of the Itô drift along a path

The comparison `integral_stopped_le_two` asked for the interval integrability of
`s ↦ itoGen Φ (Λ_s, B_s) λ_s` on `[0, σ]`. It holds whenever `Φ` is `C³` on an open `U`, the path
stays in `U`, `Λ = Λ₀ + ∫ λ` with `λ` integrable and `B` is continuous: `∂_Λ Φ` and `∂²_y Φ` are
continuous along the (continuous) path, `∂_Λ Φ · λ` is integrable (Leo's
`Ito.intervalIntegrable_clm_apply`) and `∂²_y Φ` is continuous.

* `intervalIntegrable_itoGen`;
* `integral_stopped_le_two'`: the comparison without the hypothesis `hgi`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_1

section Gi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The Itô drift is integrable along a path in the domain.** -/
theorem intervalIntegrable_itoGen {U : Set (E × ℝ)} (hU : IsOpen U) {Φ : E × ℝ → ℝ}
    (hΦ : ContDiffOn ℝ 3 Φ U) {T : ℝ≥0} {Λ : ℝ≥0 → E} {β : ℝ≥0 → ℝ} {lam : ℝ → E}
    (hβ : Continuous β) (hlam : IntervalIntegrable lam volume 0 T)
    (hΛ : ∀ t : ℝ≥0, t ≤ T → Λ t = Λ 0 + ∫ s in (0 : ℝ)..t, lam s)
    (hK : ∀ t : ℝ≥0, t ≤ T → (Λ t, β t) ∈ U) :
    IntervalIntegrable
      (fun s => InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal, β s.toNNReal) (lam s)) volume 0 T := by
  have hT : (0 : ℝ) ≤ T := T.coe_nonneg
  have hint : IntegrableOn lam (Icc (0 : ℝ) T) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).1 hlam
  have hprim : ContinuousOn (fun s => ∫ x in (0 : ℝ)..s, lam x) (Icc (0 : ℝ) T) := by
    have h := intervalIntegral.continuousOn_primitive_interval (a := (0 : ℝ)) (b := (T : ℝ))
      (μ := volume) (by rw [uIcc_of_le hT]; exact hint)
    rwa [uIcc_of_le hT] at h
  have hΛc : ContinuousOn (fun s : ℝ => Λ s.toNNReal) (Icc (0 : ℝ) T) := by
    refine ((continuousOn_const (c := Λ 0)).add hprim).congr fun s hs => ?_
    have hsT : s.toNNReal ≤ T := Real.toNNReal_le_iff_le_coe.2 hs.2
    show Λ s.toNNReal = Λ 0 + ∫ x in (0 : ℝ)..s, lam x
    rw [hΛ _ hsT, Real.coe_toNNReal _ hs.1]
  have hγ : ContinuousOn (fun s : ℝ => (Λ s.toNNReal, β s.toNNReal)) (Icc (0 : ℝ) T) :=
    hΛc.prodMk (hβ.comp continuous_real_toNNReal).continuousOn
  have hmaps : MapsTo (fun s : ℝ => (Λ s.toNNReal, β s.toNNReal)) (Icc (0 : ℝ) T) U :=
    fun s hs => hK _ (Real.toNNReal_le_iff_le_coe.2 hs.2)
  have hF1 : ContinuousOn (fun p => InteractingSLE.Ito.partialFst Φ p) U := by
    show ContinuousOn (fun p => (fderiv ℝ Φ p).comp (ContinuousLinearMap.inl ℝ E ℝ)) U
    exact (hΦ.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_comp continuousOn_const
  have hF2 : ContinuousOn (fun p => InteractingSLE.Ito.partialSndSnd Φ p) U := by
    have h2 := (hΦ.fderiv_of_isOpen hU (m := 2) (by norm_num)).continuousOn_fderiv_of_isOpen hU
      (by norm_num)
    show ContinuousOn (fun p => fderiv ℝ (fderiv ℝ Φ) p ((0 : E), (1 : ℝ)) ((0 : E), (1 : ℝ))) U
    exact (h2.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hc : ContinuousOn
      (fun s : ℝ => InteractingSLE.Ito.partialFst Φ (Λ s.toNNReal, β s.toNNReal))
      (uIcc (0 : ℝ) T) := by
    rw [uIcc_of_le hT]
    exact hF1.comp hγ hmaps
  have hd : ContinuousOn
      (fun s : ℝ => InteractingSLE.Ito.partialSndSnd Φ (Λ s.toNNReal, β s.toNNReal))
      (uIcc (0 : ℝ) T) := by
    rw [uIcc_of_le hT]
    exact hF2.comp hγ hmaps
  unfold InteractingSLE.Ito.itoGen
  exact (InteractingSLE.Ito.intervalIntegrable_clm_apply hc hlam).add
    (hd.intervalIntegrable.const_mul (1 / 2))

end Gi

section Two

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓖 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Optional stopping between two stopping times**, without an integrability hypothesis on
the drift. -/
theorem integral_stopped_le_two'
    (hB : InteractingSLE.IsFilteredBrownianReal 𝓖 B P) (hBc : ∀ ω, Continuous (B · ω))
    {U : Set (E × ℝ)} (hU : IsOpen U) {Φ : E × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ U)
    {Kc : Set (E × ℝ)} (hKc : IsCompact Kc) (hKU : Kc ⊆ U)
    {σ₀ σ : Ω → ℝ≥0} (hσ₀ : IsStoppingTime 𝓖 fun ω => (σ₀ ω : WithTop ℝ≥0))
    (hσ : IsStoppingTime 𝓖 fun ω => (σ ω : WithTop ℝ≥0)) (hσ₀σ : ∀ ω, σ₀ ω ≤ σ ω) {N : ℝ≥0}
    (hσN : ∀ ω, σ ω ≤ N)
    {Λ : ℝ≥0 → Ω → E} {lam : ℝ → Ω → E}
    (hΛm₀ : ∀ t, Measurable[𝓖 t] fun ω => Λ (min t (σ₀ ω)) ω)
    (hΛm : ∀ t, Measurable[𝓖 t] fun ω => Λ (min t (σ ω)) ω)
    (hlam : ∀ ω, IntervalIntegrable (lam · ω) volume 0 (σ ω))
    (hΛ : ∀ ω (t : ℝ≥0), t ≤ σ ω → Λ t ω = Λ 0 ω + ∫ s in (0 : ℝ)..t, lam s ω)
    {Kb : ℝ} (hKb : ∀ ω, ∫ s in (0 : ℝ)..(σ ω), ‖lam s ω‖ ≤ Kb)
    (hK : ∀ ω (t : ℝ≥0), t ≤ σ ω → (Λ t ω, B t ω) ∈ Kc)
    {z₀ : E × ℝ} (h0 : ∀ ω, (Λ 0 ω, B 0 ω) = z₀)
    (hgen : ∀ ω, ∀ᵐ s ∂(volume.restrict (Icc ((σ₀ ω : ℝ≥0) : ℝ) (σ ω))),
      InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω) ≤ 0)
    (hmeas₀ : Measurable fun ω => Φ (Λ (σ₀ ω) ω, B (σ₀ ω) ω))
    (hmeas : Measurable fun ω => Φ (Λ (σ ω) ω, B (σ ω) ω)) :
    ∫ ω, Φ (Λ (σ ω) ω, B (σ ω) ω) ∂P ≤ ∫ ω, Φ (Λ (σ₀ ω) ω, B (σ₀ ω) ω) ∂P :=
  integral_stopped_le_two hB hBc hU hΦ hKc hKU hσ₀ hσ hσ₀σ hσN hΛm₀ hΛm hlam hΛ hKb hK h0
    (fun ω => intervalIntegrable_itoGen hU hΦ (hBc ω) (hlam ω) (hΛ ω)
      (fun t ht => hKU (hK ω t ht)))
    hgen hmeas₀ hmeas

end Two

end IGBlueprint.Lib.N10_1
