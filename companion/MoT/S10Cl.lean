import MoT.S10Ck

/-!
# S10, comparison, part l: vague convergence of `lenSeq` for a free field
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (qBoundaryMeasure IsVagueLimitR)
open QuantumZipper.BdryVague (bump testFam)
open MoT.S03F1 (kerH IsFree)
open scoped NNReal ENNReal Real

namespace MoT.S10

/-- Convergence on the countable family gives vague convergence. -/
theorem vague_of_fam {νs : ℕ → Measure ℝ} (hfin : ∀ k, IsFiniteMeasureOnCompacts (νs k)) {ν : Measure ℝ}
    [IsLocallyFiniteMeasure ν]
    (h1 : ∀ N m, Tendsto (fun k => ∫ x, testFam N m x ∂νs k) atTop (𝓝 (∫ x, testFam N m x ∂ν)))
    (h2 : ∀ N, Tendsto (fun k => ∫ x, bump N x ∂νs k) atTop (𝓝 (∫ x, bump N x ∂ν))) : IsVagueLimitR νs ν := by
  obtain ⟨ν', h3, h4⟩ := QuantumZipper.BdryVague.exists_isVagueLimitR_of_testFam hfin (fun N m => ⟨_, h1 N m⟩)
    fun N => ⟨_, h2 N⟩
  have cb := QuantumZipper.BdryVague.continuous_bump
  have sb := QuantumZipper.BdryVague.hasCompactSupport_bump
  have ct := QuantumZipper.BdryVague.continuous_testFam
  have st := QuantumZipper.BdryVague.hasCompactSupport_testFam
  have e1 : ∀ N m, ∫ x, testFam N m x ∂ν' = ∫ x, testFam N m x ∂ν := fun N m =>
    tendsto_nhds_unique (h4 _ (ct N m) (st N m)) (h1 N m)
  have e2 : ∀ N, ∫ x, bump N x ∂ν' = ∫ x, bump N x ∂ν := fun N =>
    tendsto_nhds_unique (h4 _ (cb N) (sb N)) (h2 N)
  refine ⟨inferInstance, fun f hf hcs => ?_⟩
  have key : ∫ x, f x ∂ν' = ∫ x, f x ∂ν := by
    obtain ⟨N, hN⟩ := QuantumZipper.BdryVague.exists_testFam_approx hf hcs
    set b := ∫ x, bump N x ∂ν with hb
    have hb0 : 0 ≤ b := integral_nonneg (QuantumZipper.BdryVague.bump_nonneg N)
    have hd : ∀ (μ : Measure ℝ) [IsLocallyFiniteMeasure μ] (ε : ℝ) (m : ℕ),
        (∀ x, |f x - testFam N m x| ≤ ε * bump N x) →
        |∫ x, f x ∂μ - ∫ x, testFam N m x ∂μ| ≤ ε * ∫ x, bump N x ∂μ := by
      intro μ _ ε m h
      have i1 := hf.integrable_of_hasCompactSupport (μ := μ) hcs
      have i2 := (ct N m).integrable_of_hasCompactSupport (μ := μ) (st N m)
      have i3 := (cb N).integrable_of_hasCompactSupport (μ := μ) (sb N)
      rw [← integral_sub i1 i2, ← integral_const_mul]
      exact abs_integral_le_integral_abs.trans (integral_mono (i1.sub i2).abs (i3.const_mul ε) h)
    refine eq_of_forall_dist_le fun δ hδ => ?_
    rw [Real.dist_eq]
    obtain ⟨m, hm⟩ := hN (δ / (2 * (b + 1))) (by positivity)
    have h5 := hd ν' _ m hm
    have h6 := hd ν _ m hm
    rw [e1, e2, ← hb] at h5
    rw [← hb] at h6
    have h7 : δ / (2 * (b + 1)) * b ≤ δ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    rw [abs_le] at h5 h6 ⊢
    constructor <;> linarith [h5.1, h5.2, h6.1, h6.2]
  rw [← key]; exact h4 f hf hcs

theorem lenSeq_locfin (γ : ℝ) (h : HField) (j : ℕ) : IsLocallyFiniteMeasure (lenSeq γ h j) := by
  have h1 : Continuous (Function.uncurry fun (x s : ℝ) => lenDens γ h s x) :=
    (continuous_lenDens γ h).comp continuous_swap
  have hc : Continuous fun x => ((2 ^ j : ℕ) : ℝ)⁻¹ *
      ∫ s in ((2 ^ j : ℕ) : ℝ)..(2 * (2 ^ j : ℕ) : ℝ), lenDens γ h s x :=
    continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h1 _ _)
  exact IsLocallyFiniteMeasure.withDensity_ofReal hc

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField}

/-- **The boundary length of a free field in our normalization is that of its sample**, as a vague limit. -/
theorem ae_vague (hG : IsFree hWin kerH P G) (hm : Measurable G) {γ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 2) :
    ∀ᵐ ω ∂P, IsVagueLimitR (lenSeq γ (G ω)) (ENNReal.ofReal (cL γ) • qBoundaryMeasure γ (smp (G ω))) := by
  have := hG.prob
  have hX := smp_free hG hm
  have h1 := fun N m => ae_len_one hG hm hγ hγ2 (QuantumZipper.BdryVague.continuous_testFam N m)
    (QuantumZipper.BdryVague.hasCompactSupport_testFam N m)
  have h2 := fun N => ae_len_one hG hm hγ hγ2 (QuantumZipper.BdryVague.continuous_bump N)
    (QuantumZipper.BdryVague.hasCompactSupport_bump N)
  have hc : 0 ≤ cL γ := (Real.exp_pos _).le
  filter_upwards [ae_all_iff.2 fun N => ae_all_iff.2 (h1 N), ae_all_iff.2 h2,
    QuantumZipper.BdryExist.ae_isVagueLimitR_qBoundaryMeasure hX hγ hγ2] with ω k1 k2 k3
  have := k3.1
  have hl : IsLocallyFiniteMeasure (ENNReal.ofReal (cL γ) • qBoundaryMeasure γ (smp (G ω))) :=
    (QuantumZipper.BdryVague.IsVagueLimitR.const_smul k3 (c := ENNReal.ofReal (cL γ)) ENNReal.ofReal_ne_top).1
  refine vague_of_fam (fun k => ?_) (fun N m => ?_) fun N => ?_
  · have := lenSeq_locfin γ (G ω) k; infer_instance
  · rw [integral_smul_measure, ENNReal.toReal_ofReal hc]; exact k1 N m
  · rw [integral_smul_measure, ENNReal.toReal_ofReal hc]; exact k2 N

end MoT.S10
