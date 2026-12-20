import IGBlueprint.Lib.N2_2Act

/-! The finite variation correction of the actual block-average
predictable sums converges to the tested drift integral, using the
Green-energy time L² bound. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1

open N2_2Ito N2_2Avg

/-- The deterministic moving-average approximation to the stopped
finite-variation integral. Both integrands need only be time L²
on their respective domains. -/
theorem ambient_drift_read_limit {Ω : Type*} (g θ : Ω → ℝ → ℝ) (τ : Ω → ℝ≥0∞)
    (ω : Ω) (hg : MemLp (g ω) 2 (volume.restrict (Ioi 0)))
    (hθ : ∀ b, IntegrableOn (θ ω) (Ioc 0 b))
    (hθ₂ : MemLp (θ ω) 2 (volume.restrict (below τ ω ∩ Ioi 0))) :
    Tendsto (fun n => predSum (driftT θ τ) g n ω) atTop
      (𝓝 (∫ u in below τ ω ∩ Ioi 0, g ω u * θ ω u)) := by
  let S := below τ ω ∩ Ioi 0
  have he (n : ℕ) : predSum (driftT θ τ) g n ω = ∫ u in S, stepF n (g ω) u * θ ω u := by
    unfold predSum elemSum
    rw [← setIntegral_stepC_mul_eq hθ]
    exact stepF_restrict_eq n (g ω) _ (measurableSet_below τ ω) (θ ω)
  simp_rw [he]
  have hgS := memLp_restrict_Ioi hg (below τ ω)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun n => Real.sqrt (∫ u in Ioi 0, (stepF n (g ω) u - g ω u)^2) *
      Real.sqrt (∫ u in S, θ ω u ^ 2)) atTop (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto _).comp (tendsto_stepF hg)).mul_const
      (Real.sqrt (∫ u in S, θ ω u^2))
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb
  have h1 : Integrable (fun u => stepF n (g ω) u * θ ω u) (volume.restrict S) :=
    (memLp_stepF n (g ω) S).integrable_mul hθ₂
  have h2 : Integrable (fun u => g ω u * θ ω u) (volume.restrict S) := hgS.integrable_mul hθ₂
  change ‖(∫ u in S, stepF n (g ω) u * θ ω u) - ∫ u in S, g ω u * θ ω u‖ ≤ _
  rw [Real.norm_eq_abs, ← integral_sub h1 h2]
  have heq : (fun u => stepF n (g ω) u * θ ω u - g ω u * θ ω u) =
      fun u => (stepF n (g ω)-g ω) u * θ ω u := by
    funext u
    simp only [Pi.sub_apply]
    ring
  rw [heq]
  exact (abs_integral_mul_le ((memLp_stepF n (g ω) S).sub hgS) hθ₂).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (setIntegral_sq_sub_le_Ioi n hg (below τ ω)))
      (Real.sqrt_nonneg _))

end IGBlueprint.Lib.N4_1
