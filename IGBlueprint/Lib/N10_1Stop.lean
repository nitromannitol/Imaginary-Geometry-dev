import IGBlueprint.Lib.N2_6Loc

/-!
# Node 10.1: optional stopping between two stopping times

IG.tex 3640-3642. The drift of the observable of 9.2 and 10.1 is nonpositive only after the time
`σ₀` at which the clock `s = -log H` passes `s₀`. This file compares the stopped observable at two
bounded stopping times `σ₀ ≤ σ`:

`E[Φ(Λ_σ, B_σ)] ≤ E[Φ(Λ_{σ₀}, B_{σ₀})]`

when the Itô drift is nonpositive for almost every time in `[σ₀, σ]`. No optional sampling theorem
is needed: Leo's localized Itô formula (`InteractingSLE.Ito.martingale_itoLocalized`) is applied
twice, at `σ` and at `σ₀`, both from the deterministic start at time `0`, and the two identities
are subtracted.

* `stopped_identity`: `Φ z₀ = E[Φ(stopped)] - E[∫₀^τ itoGen]` at one bounded stopping time.
* `integral_stopped_le_two`: the comparison.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N10_1

section Two

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  [IsProbabilityMeasure P] {𝓖 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **The stopped identity** at one bounded stopping time. -/
theorem stopped_identity
    (hB : InteractingSLE.IsFilteredBrownianReal 𝓖 B P) (hBc : ∀ ω, Continuous (B · ω))
    {U : Set (E × ℝ)} (hU : IsOpen U) {Φ : E × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ U)
    {Kc : Set (E × ℝ)} (hKc : IsCompact Kc) (hKU : Kc ⊆ U)
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime 𝓖 fun ω => (τ ω : WithTop ℝ≥0)) {N : ℝ≥0}
    (hτN : ∀ ω, τ ω ≤ N)
    {Λ : ℝ≥0 → Ω → E} {lam : ℝ → Ω → E}
    (hΛm : ∀ t, Measurable[𝓖 t] fun ω => Λ (min t (τ ω)) ω)
    (hlam : ∀ ω, IntervalIntegrable (lam · ω) volume 0 (τ ω))
    (hΛ : ∀ ω (t : ℝ≥0), t ≤ τ ω → Λ t ω = Λ 0 ω + ∫ s in (0 : ℝ)..t, lam s ω)
    {Kb : ℝ} (hKb : ∀ ω, ∫ s in (0 : ℝ)..(τ ω), ‖lam s ω‖ ≤ Kb)
    (hK : ∀ ω (t : ℝ≥0), t ≤ τ ω → (Λ t ω, B t ω) ∈ Kc)
    {z₀ : E × ℝ} (h0 : ∀ ω, (Λ 0 ω, B 0 ω) = z₀)
    (hmeas : Measurable fun ω => Φ (Λ (τ ω) ω, B (τ ω) ω)) :
    Integrable (fun ω => Φ (Λ (τ ω) ω, B (τ ω) ω)) P ∧
      Integrable (fun ω => ∫ s in (0 : ℝ)..((τ ω : ℝ≥0) : ℝ),
        InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω)) P ∧
      Φ z₀ = (∫ ω, Φ (Λ (τ ω) ω, B (τ ω) ω) ∂P) -
        ∫ ω, (∫ s in (0 : ℝ)..((τ ω : ℝ≥0) : ℝ),
          InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω)) ∂P := by
  have hM := InteractingSLE.Ito.martingale_itoLocalized hB hBc hU hΦ hKc hKU hτ hΛm hlam hΛ
    hKb hK
  have hsi := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ N) MeasurableSet.univ
  simp only [setIntegral_univ] at hsi
  have h0' : ∀ ω, Φ (Λ (min 0 (τ ω)) ω, B (min 0 (τ ω)) ω) -
      ∫ s in (0 : ℝ)..((min 0 (τ ω) : ℝ≥0) : ℝ),
        InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω) = Φ z₀ :=
    fun ω => by
      rw [min_eq_left zero_le, h0]
      simp
  simp only [h0'] at hsi
  rw [integral_const] at hsi
  simp only [probReal_univ, one_smul] at hsi
  have hminN : ∀ ω, min N (τ ω) = τ ω := fun ω => min_eq_right (hτN ω)
  simp only [hminN] at hsi
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hΦ.continuousOn.mono hKU)
  have hFint : Integrable (fun ω => Φ (Λ (τ ω) ω, B (τ ω) ω)) P :=
    Integrable.of_bound hmeas.aestronglyMeasurable C
      (Eventually.of_forall fun ω => hC _ (hK ω _ le_rfl))
  have hMN := hM.integrable N
  simp only [hminN] at hMN
  set I : Ω → ℝ := fun ω => ∫ s in (0 : ℝ)..((τ ω : ℝ≥0) : ℝ),
    InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω) with hIdef
  have hIint : Integrable I P := by
    refine (hFint.sub hMN).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply, hIdef]
    ring
  have hsplit : ∫ ω, (Φ (Λ (τ ω) ω, B (τ ω) ω) - I ω) ∂P =
      (∫ ω, Φ (Λ (τ ω) ω, B (τ ω) ω) ∂P) - ∫ ω, I ω ∂P := integral_sub hFint hIint
  refine ⟨hFint, hIint, ?_⟩
  rw [hsi, ← hsplit]

/-- **Optional stopping between two stopping times.** If `σ₀ ≤ σ ≤ N` are stopping times, the
path stays in the compact `Kc` up to `σ` and the Itô drift is nonpositive for almost every time of
`[σ₀, σ]`, then `E[Φ(Λ_σ, B_σ)] ≤ E[Φ(Λ_{σ₀}, B_{σ₀})]`. -/
theorem integral_stopped_le_two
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
    (hgi : ∀ ω, IntervalIntegrable
      (fun s => InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω))
      volume 0 (σ ω))
    (hgen : ∀ ω, ∀ᵐ s ∂(volume.restrict (Icc ((σ₀ ω : ℝ≥0) : ℝ) (σ ω))),
      InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω) ≤ 0)
    (hmeas₀ : Measurable fun ω => Φ (Λ (σ₀ ω) ω, B (σ₀ ω) ω))
    (hmeas : Measurable fun ω => Φ (Λ (σ ω) ω, B (σ ω) ω)) :
    ∫ ω, Φ (Λ (σ ω) ω, B (σ ω) ω) ∂P ≤ ∫ ω, Φ (Λ (σ₀ ω) ω, B (σ₀ ω) ω) ∂P := by
  have hle : ∀ ω, ((σ₀ ω : ℝ≥0) : ℝ) ≤ σ ω := fun ω => NNReal.coe_le_coe.2 (hσ₀σ ω)
  have hsub : ∀ ω, uIcc (0 : ℝ) (σ₀ ω) ⊆ uIcc (0 : ℝ) (σ ω) := fun ω => by
    rw [uIcc_of_le (σ₀ ω).coe_nonneg, uIcc_of_le (σ ω).coe_nonneg]
    exact Icc_subset_Icc le_rfl (hle ω)
  obtain ⟨-, hI, hid⟩ := stopped_identity hB hBc hU hΦ hKc hKU hσ hσN hΛm hlam hΛ hKb hK h0 hmeas
  obtain ⟨-, hI₀, hid₀⟩ := stopped_identity hB hBc hU hΦ hKc hKU hσ₀
    (fun ω => (hσ₀σ ω).trans (hσN ω)) hΛm₀ (fun ω => (hlam ω).mono_set (hsub ω))
    (fun ω t ht => hΛ ω t (ht.trans (hσ₀σ ω)))
    (fun ω => le_trans (intervalIntegral.integral_mono_interval le_rfl (σ₀ ω).coe_nonneg
      (hle ω) (Eventually.of_forall fun _ => norm_nonneg _) (hlam ω).norm) (hKb ω))
    (fun ω t ht => hK ω t (ht.trans (hσ₀σ ω))) h0 hmeas₀
  have hdiff : ∀ ω, (∫ s in (0 : ℝ)..((σ ω : ℝ≥0) : ℝ),
        InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω)) -
      (∫ s in (0 : ℝ)..((σ₀ ω : ℝ≥0) : ℝ),
        InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω)) ≤ 0 := by
    intro ω
    rw [intervalIntegral.integral_interval_sub_left (hgi ω) ((hgi ω).mono_set (hsub ω))]
    have h := intervalIntegral.integral_nonneg_of_ae_restrict (hle ω)
      (f := fun s => -InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω))
      (μ := volume) (by
        filter_upwards [hgen ω] with s hs
        simp only [Pi.zero_apply]
        linarith)
    rw [intervalIntegral.integral_neg] at h
    linarith
  have hD : ∫ ω, ((∫ s in (0 : ℝ)..((σ ω : ℝ≥0) : ℝ),
        InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω)) -
      (∫ s in (0 : ℝ)..((σ₀ ω : ℝ≥0) : ℝ),
        InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω))) ∂P ≤ 0 :=
    integral_nonpos hdiff
  rw [integral_sub hI hI₀] at hD
  linarith

end Two

end IGBlueprint.Lib.N10_1
