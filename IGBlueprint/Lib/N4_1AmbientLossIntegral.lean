import IGBlueprint.Lib.N4_1AmbientAnnouncingIntegral

/-! The corrected innovation is frozen at the common loss of a point.
Its integral at a later observation has the same value as at loss. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open N2_2Ito
variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} [Approximable F P] {B : ℝ≥0 → Ω → ℝ}

theorem ambient_integral_frozen_at_loss (hB : Martingale B F P) (hBc : ∀ ω, Continuous (B · ω))
    {g : Ω → ℝ → ℝ} {K : ℝ} (hg : IsIntegrand F g K)
    {τ σ : Ω → ℝ≥0∞} (hτ : IsStoppingTime F τ) (hσ : IsStoppingTime F σ) (hle : τ ≤ σ)
    (hz : ∀ᵐ ω ∂P, ∀ᵐ u ∂(volume.restrict (below σ ω ∩ Ioi 0)),
      u ∉ below τ ω → g ω u = 0)
    (hX : IsSqMart F P (stoppedProcess B τ) (clockA τ))
    (hY : IsSqMart F P (stoppedProcess B σ) (clockA σ))
    {I J : Ω → ℝ} (hI : MemLp I 2 P) (hJ : MemLp J 2 P)
    (hIL : Tendsto (fun k => eLpNorm (predSum (stoppedProcess B τ) g k-I) 2 P) atTop (𝓝 0))
    (hJL : Tendsto (fun k => eLpNorm (predSum (stoppedProcess B σ) g k-J) 2 P) atTop (𝓝 0)) :
    I =ᵐ[P] J := by
  have hc := ambient_integral_condExp hB hBc hg hτ hσ hle hI hJ
    (fun k => hX.memLp_elemSum (hg.adapted k) (hg.abs_coef_le k))
    (fun k => hY.memLp_elemSum (hg.adapted k) (hg.abs_coef_le k)) hIL hJL
  have hdiff := ambient_integral_sq_difference hτ.measurableSpace_le hI hJ hc
  rw [integral_sq_ilim hY hσ.measurable' hg hJL hJ,
    integral_sq_ilim hX hτ.measurable' hg hIL hI] at hdiff
  have henergy : (∫ ω, (∫ u in below σ ω ∩ Ioi 0,g ω u^2) ∂P) =
      ∫ ω, (∫ u in below τ ω ∩ Ioi 0,g ω u^2) ∂P := by
    apply integral_congr_ae
    filter_upwards [hz] with ω hω
    have he : (fun u => g ω u^2) =ᵐ[volume.restrict (below σ ω ∩ Ioi 0)]
        (below τ ω).indicator (fun u => g ω u^2) := by
      filter_upwards [hω] with u hu
      by_cases h : u ∈ below τ ω
      · simp [indicator_of_mem h]
      · rw [indicator_of_notMem h,hu h,zero_pow two_ne_zero]
    rw [integral_congr_ae he,setIntegral_indicator (measurableSet_below τ ω)]
    have hsub : below τ ω ⊆ below σ ω := fun u hu => hu.trans_le (hle ω)
    have hset : (below σ ω ∩ Ioi 0) ∩ below τ ω = below τ ω ∩ Ioi 0 := by
      ext u
      simp only [mem_inter_iff]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hsub h.1,h.2⟩,h.1⟩⟩
    rw [hset]
  rw [henergy,sub_self] at hdiff
  have he := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (J ω-I ω)) (hJ.sub hI).integrable_sq).1 hdiff
  exact he.mono fun ω hω => (sub_eq_zero.1 (by simpa using hω)).symm

end IGBlueprint.Lib.N4_1
