import InteractingSLE.Spec.Ito.Localize

/-!
# Node 2.6: optional stopping for the localized Itô formula

`integral_stopped_le_of_drift`: under the hypotheses of `Ito.martingale_itoLocalized`, a bounded
stopping time, a deterministic start and an Itô drift that is nonpositive for almost every time
before the stopping time, the stopped observable has expectation at most its starting value.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N2_6

/-- **Optional stopping with nonpositive drift.** -/
theorem integral_stopped_le_of_drift {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {𝓖 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (hB : InteractingSLE.IsFilteredBrownianReal 𝓖 B P) (hBc : ∀ ω, Continuous (B · ω))
    {U : Set (E × ℝ)} (hU : IsOpen U) {Φ : E × ℝ → ℝ} (hΦ : ContDiffOn ℝ 3 Φ U)
    {Kc : Set (E × ℝ)} (hKc : IsCompact Kc) (hKU : Kc ⊆ U)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime 𝓖 fun ω => (σ ω : WithTop ℝ≥0)) {N : ℝ≥0}
    (hσN : ∀ ω, σ ω ≤ N)
    {Λ : ℝ≥0 → Ω → E} {lam : ℝ → Ω → E}
    (hΛm : ∀ t, Measurable[𝓖 t] fun ω => Λ (min t (σ ω)) ω)
    (hlam : ∀ ω, IntervalIntegrable (lam · ω) volume 0 (σ ω))
    (hΛ : ∀ ω (t : ℝ≥0), t ≤ σ ω → Λ t ω = Λ 0 ω + ∫ s in (0 : ℝ)..t, lam s ω)
    {Kb : ℝ} (hKb : ∀ ω, ∫ s in (0 : ℝ)..(σ ω), ‖lam s ω‖ ≤ Kb)
    (hK : ∀ ω (t : ℝ≥0), t ≤ σ ω → (Λ t ω, B t ω) ∈ Kc)
    {z₀ : E × ℝ} (h0 : ∀ ω, (Λ 0 ω, B 0 ω) = z₀)
    (hgen : ∀ ω, ∀ᵐ s ∂(volume.restrict (Icc (0 : ℝ) (σ ω))),
      InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω) ≤ 0)
    (hmeas : Measurable fun ω => Φ (Λ (σ ω) ω, B (σ ω) ω)) :
    ∫ ω, Φ (Λ (σ ω) ω, B (σ ω) ω) ∂P ≤ Φ z₀ := by
  have hM := InteractingSLE.Ito.martingale_itoLocalized hB hBc hU hΦ hKc hKU hσ hΛm hlam hΛ
    hKb hK
  have hsi := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ N) MeasurableSet.univ
  simp only [setIntegral_univ] at hsi
  have h0' : ∀ ω, Φ (Λ (min 0 (σ ω)) ω, B (min 0 (σ ω)) ω) -
      ∫ s in (0 : ℝ)..((min 0 (σ ω) : ℝ≥0) : ℝ),
        InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω) = Φ z₀ :=
    fun ω => by
      rw [min_eq_left zero_le, h0]
      simp
  simp only [h0'] at hsi
  rw [integral_const] at hsi
  simp only [probReal_univ, one_smul] at hsi
  have hminN : ∀ ω, min N (σ ω) = σ ω := fun ω => min_eq_right (hσN ω)
  simp only [hminN] at hsi
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hΦ.continuousOn.mono hKU)
  have hFint : Integrable (fun ω => Φ (Λ (σ ω) ω, B (σ ω) ω)) P :=
    Integrable.of_bound hmeas.aestronglyMeasurable C
      (Eventually.of_forall fun ω => hC _ (hK ω _ le_rfl))
  have hMN := hM.integrable N
  simp only [hminN] at hMN
  set I : Ω → ℝ := fun ω => ∫ s in (0 : ℝ)..((σ ω : ℝ≥0) : ℝ),
    InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω) with hIdef
  have hIint : Integrable I P := by
    refine (hFint.sub hMN).congr (Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply, hIdef]
    ring
  have hIle : ∀ ω, I ω ≤ 0 := by
    intro ω
    have h := intervalIntegral.integral_nonneg_of_ae_restrict (σ ω).coe_nonneg
      (f := fun s => -InteractingSLE.Ito.itoGen Φ (Λ s.toNNReal ω, B s.toNNReal ω) (lam s ω))
      (μ := volume) (by
        filter_upwards [hgen ω] with s hs
        simp only [Pi.zero_apply]
        linarith)
    rw [intervalIntegral.integral_neg] at h
    simp only [hIdef]
    linarith
  have hsplit : ∫ ω, (Φ (Λ (σ ω) ω, B (σ ω) ω) - I ω) ∂P =
      (∫ ω, Φ (Λ (σ ω) ω, B (σ ω) ω) ∂P) - ∫ ω, I ω ∂P := integral_sub hFint hIint
  have hIn : ∫ ω, I ω ∂P ≤ 0 := integral_nonpos hIle
  have hkey : Φ z₀ = (∫ ω, Φ (Λ (σ ω) ω, B (σ ω) ω) ∂P) - ∫ ω, I ω ∂P := by
    rw [hsi, ← hsplit]
  linarith

end IGBlueprint.Lib.N2_6
