import IGBlueprint.Lib.N7_2FinIto

/-!
# Node 7.2: the expectations of the density and of its logarithm

For an evolution with weights `ρ` up to the bounded stopping time `τ` (`Sample`), with
`lgM = pot (acc τ) (state τ)`:

* `ito_exp`: `E exp(lgM) = exp(lg0)`,
* `ito_log`: `E (lgM + ½ ∫₀^τ A²) = lg0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open InteractingSLE (IsFilteredBrownianReal)
open InteractingSLE.Ito (itoGen)
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N7_2Fin

open IGBlueprint

variable {ι : Type} [Fintype ι]

/-- The logarithm of the density along a path. -/
def lgM (k : ℝ) (ρ ρ' : ι → ℝ) (W : ℝ≥0 → ℝ) (V : ι → ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ :=
  pot k ρ ρ' (acc ρ ρ' W V t) (st W V t)

theorem lgM_symm (k : ℝ) (ρ ρ' : ι → ℝ) (W : ℝ≥0 → ℝ) (V : ι → ℝ≥0 → ℝ) (t : ℝ≥0) :
    lgM k ρ' ρ W V t = -lgM k ρ ρ' W V t := by
  rw [lgM, pot_symm, acc_symm]; rfl

/-- The initial value. -/
def lg0 (k : ℝ) (ρ ρ' x : ι → ℝ) : ℝ := pot k ρ ρ' 0 (0, x)

theorem Sample.obs_eq {k : ℝ} {ρ x : ι → ℝ} (ρ' : ι → ℝ) {K : Set (ℝ × (ι → ℝ))} {W : ℝ≥0 → ℝ}
    {V : ι → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {τ : ℝ≥0} (h : Sample k ρ x K W V b τ) {t : ℝ≥0} (ht : t ≤ τ) :
    obs k ρ ρ' (cst ρ x) ((fun i => V i t, acc ρ ρ' W V t), b t) = lgM k ρ ρ' W V t := by
  unfold obs lgM st
  simp only
  rw [h.wOf_eq ht]

theorem obs_zero (k : ℝ) (ρ ρ' x : ι → ℝ) :
    obs k ρ ρ' (cst ρ x) ((x, 0), 0) = lg0 k ρ ρ' x := by
  unfold obs lg0
  have e : wOf k ρ (cst ρ x) x 0 = 0 := by simp [wOf, cst]
  simp only [e]

section Ito2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {k : ℝ} {ρ ρ' x : ι → ℝ} {K : Set (ℝ × (ι → ℝ))}
  {W : ℝ≥0 → Ω → ℝ} {V : ι → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {τ : Ω → ℝ≥0} {T : ℝ≥0}

/-- At almost every time up to `τ` the state is in the domain with the driver off the marks. -/
theorem Sample.ae_dom {W : ℝ≥0 → ℝ} {V : ι → ℝ≥0 → ℝ} {b : ℝ≥0 → ℝ} {τ : ℝ≥0}
    (hKU : K ⊆ Reg ρ ρ') (h : Sample k ρ x K W V b τ) :
    ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Ioc (0 : ℝ) τ →
      ((fun i => V i s.toNNReal, acc ρ ρ' W V s.toNNReal), b s.toNNReal) ∈ Dom k ρ ρ' (cst ρ x) ∧
      wOf k ρ (cst ρ x) (fun i => V i s.toNNReal) (b s.toNNReal) = W s.toNNReal ∧
      ∀ i, W s.toNNReal ≠ V i s.toNNReal := by
  filter_upwards [ae_all_iff.2 h.off] with s hs hsm
  have hle : s.toNNReal ≤ τ := Real.toNNReal_le_iff_le_coe.2 hsm.2
  refine ⟨?_, h.wOf_eq hle, fun i => hs i hsm⟩
  show (wOf k ρ (cst ρ x) (fun i => V i s.toNNReal) (b s.toNNReal), fun i => V i s.toNNReal) ∈ Reg ρ ρ'
  rw [h.wOf_eq hle]
  exact hKU (h.mem _ hle)

/-- **The density has expectation one** (from its initial value). -/
theorem ito_exp [IsProbabilityMeasure P] (hk : 0 < k) (hB : IsFilteredBrownianReal 𝓕 B P)
    (hK : IsCompact K) (hKU : K ⊆ Reg ρ ρ')
    (hWc : ∀ ω, Continuous (W · ω)) (hVc : ∀ i ω, Continuous (V i · ω))
    (hWm : ∀ t, Measurable[𝓕 t] (W t)) (hVm : ∀ i t, Measurable[𝓕 t] (V i t))
    (hV0 : ∀ i ω, V i 0 ω = x i)
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) (hτT : ∀ ω, τ ω ≤ T)
    (hS : ∀ᵐ ω ∂P, Sample k ρ x K (W · ω) (fun i => (V i · ω)) (B · ω) (τ ω) ∧ W 0 ω = 0) :
    Integrable (fun ω => Real.exp (lgM k ρ ρ' (W · ω) (fun i => (V i · ω)) (τ ω))) P ∧
    ∫ ω, Real.exp (lgM k ρ ρ' (W · ω) (fun i => (V i · ω)) (τ ω)) ∂P =
      Real.exp (lg0 k ρ ρ' x) := by
  have h := ito_gen (g := fun _ => 0) hk hB hK hKU hWc hVc hWm hVm hV0 hτ hτT hS
    (Φ := fun p => Real.exp (obs k ρ ρ' (cst ρ x) p))
    (fun p hp => (contDiffAt_obs k ρ ρ' _ hp).exp.contDiffWithinAt) (by
      filter_upwards [hS] with ω hω
      rw [intervalIntegral.integral_of_le (τ ω).coe_nonneg]
      refine (setIntegral_eq_zero_of_ae_eq_zero ?_).symm
      filter_upwards [hω.1.ae_dom hKU] with s hs hsm
      obtain ⟨h1, h2, h3⟩ := hs hsm
      have h4 := itoGen_exp_obs hk ρ ρ' (cst ρ x) h1 (fun i => by rw [h2]; exact h3 i)
      simp only [h2] at h4
      exact h4)
  simp only [sub_zero, obs_zero] at h
  have hae : (fun ω => Real.exp (obs k ρ ρ' (cst ρ x) ((fun i => V i (τ ω) ω,
      acc ρ ρ' (W · ω) (fun i => (V i · ω)) (τ ω)), B (τ ω) ω))) =ᵐ[P]
      fun ω => Real.exp (lgM k ρ ρ' (W · ω) (fun i => (V i · ω)) (τ ω)) := by
    filter_upwards [hS] with ω hω
    rw [← hω.1.obs_eq ρ' le_rfl]
  exact ⟨h.1.congr hae, (integral_congr_ae hae).symm.trans h.2⟩

/-- **The mean of the logarithm of the density.** -/
theorem ito_log [IsProbabilityMeasure P] (hk : 0 < k) (hB : IsFilteredBrownianReal 𝓕 B P)
    (hK : IsCompact K) (hKU : K ⊆ Reg ρ ρ')
    (hWc : ∀ ω, Continuous (W · ω)) (hVc : ∀ i ω, Continuous (V i · ω))
    (hWm : ∀ t, Measurable[𝓕 t] (W t)) (hVm : ∀ i t, Measurable[𝓕 t] (V i t))
    (hV0 : ∀ i ω, V i 0 ω = x i)
    (hτ : IsStoppingTime 𝓕 fun ω => (τ ω : WithTop ℝ≥0)) (hτT : ∀ ω, τ ω ≤ T)
    (hS : ∀ᵐ ω ∂P, Sample k ρ x K (W · ω) (fun i => (V i · ω)) (B · ω) (τ ω) ∧ W 0 ω = 0) :
    Integrable (fun ω => lgM k ρ ρ' (W · ω) (fun i => (V i · ω)) (τ ω) +
      1 / 2 * ∫ s in (0 : ℝ)..τ ω, coefA k ρ ρ' (st (W · ω) (fun i => (V i · ω)) s.toNNReal) ^ 2) P ∧
    ∫ ω, (lgM k ρ ρ' (W · ω) (fun i => (V i · ω)) (τ ω) +
      1 / 2 * ∫ s in (0 : ℝ)..τ ω,
        coefA k ρ ρ' (st (W · ω) (fun i => (V i · ω)) s.toNNReal) ^ 2) ∂P = lg0 k ρ ρ' x := by
  have h := ito_gen (g := fun ω => -(1 / 2 * ∫ s in (0 : ℝ)..τ ω,
        coefA k ρ ρ' (st (W · ω) (fun i => (V i · ω)) s.toNNReal) ^ 2))
    hk hB hK hKU hWc hVc hWm hVm hV0 hτ hτT hS
    (Φ := obs k ρ ρ' (cst ρ x))
    (fun p hp => (contDiffAt_obs k ρ ρ' _ hp).contDiffWithinAt) (by
      filter_upwards [hS] with ω hω
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hω.1.ae_dom hKU] with s hs hsm
      rw [uIoc_of_le (τ ω).coe_nonneg] at hsm
      obtain ⟨h1, h2, h3⟩ := hs hsm
      have h4 := itoGen_obs hk ρ ρ' (cst ρ x) h1 (fun i => by rw [h2]; exact h3 i)
      simp only [h2] at h4
      exact h4.symm)
  simp only [sub_neg_eq_add, obs_zero] at h
  have hae : (fun ω => obs k ρ ρ' (cst ρ x) ((fun i => V i (τ ω) ω,
      acc ρ ρ' (W · ω) (fun i => (V i · ω)) (τ ω)), B (τ ω) ω) + 1 / 2 * ∫ s in (0 : ℝ)..τ ω,
        coefA k ρ ρ' (st (W · ω) (fun i => (V i · ω)) s.toNNReal) ^ 2) =ᵐ[P]
      fun ω => lgM k ρ ρ' (W · ω) (fun i => (V i · ω)) (τ ω) + 1 / 2 * ∫ s in (0 : ℝ)..τ ω,
        coefA k ρ ρ' (st (W · ω) (fun i => (V i · ω)) s.toNNReal) ^ 2 := by
    filter_upwards [hS] with ω hω
    rw [← hω.1.obs_eq ρ' le_rfl]
  exact ⟨h.1.congr hae, (integral_congr_ae hae).symm.trans h.2⟩

end Ito2

end IGBlueprint.Lib.N7_2Fin
