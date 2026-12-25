import MoT.S03F4A
import MoT.S10Cc

/-!
# S10, slit field, part e: adding a function to the field, off the point `0`

If `lenSeq γ h` converges vaguely to `ν`, then `lenSeq γ (h + m)` converges on `ℝ \ {0}` to `e^{γ m/2} ν`, for
`m` continuous off `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper (qBoundaryMeasure IsVagueLimitR IsVagueLimitOnR)
open MoT.S03F1 (kerH IsFree)
open scoped NNReal ENNReal Real

namespace MoT.S10

theorem edT_zero {s t : ℝ} {y : ℂ} (hy : y ∉ edK s t) : edT s t y = 0 := by rw [edT_coe]; exact atScale_off hy

theorem edT_integral (s t : ℝ) : ∫ y, edT s t y = 1 := by
  have h := dens_mass (edT s t)
  rw [dens_neg (edT_nonneg s t)] at h
  have h1 : (dens (edT s t)) univ = 1 := (eta_prob s t).measure_univ
  rw [h, h1]; simp

/-- The edge average of a function near its value. -/
theorem ed_mean {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) {s t δ : ℝ}
    (h : ∀ z ∈ edK s t, |m z - m t| ≤ δ) : |(∫ z, m z * edT s t z) - m t| ≤ δ := by
  have i1 := S03F4.integrable_mul_test hm (edT s t)
  have i2 : ∀ c : ℝ, Integrable fun z => c * edT s t z := fun c =>
    (S03F4.integrable_mul_test (continuous_const.locallyIntegrable.locallyIntegrableOn _) (edT s t))
  have i3 : ∀ c : ℝ, ∫ z, c * edT s t z = c := fun c => by
    rw [integral_const_mul, edT_integral, mul_one]
  have a1 : ∫ z, m z * edT s t z ≤ ∫ z, (m t + δ) * edT s t z := by
    refine integral_mono i1 (i2 _) fun z => ?_
    by_cases hz : z ∈ edK s t
    · exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (h z hz)).2]) (edT_nonneg s t z)
    · show m z * edT s t z ≤ _ * edT s t z
      rw [edT_zero hz, mul_zero, mul_zero]
  have a2 : ∫ z, (m t - δ) * edT s t z ≤ ∫ z, m z * edT s t z := by
    refine integral_mono (i2 _) i1 fun z => ?_
    by_cases hz : z ∈ edK s t
    · exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.1 (h z hz)).1]) (edT_nonneg s t z)
    · show _ * edT s t z ≤ m z * edT s t z
      rw [edT_zero hz, mul_zero, mul_zero]
  rw [i3] at a1 a2
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Uniform convergence of the edge averages on compact sets off `0`. -/
theorem ed_unif {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) (hc : ContinuousOn m {z | z ≠ 0})
    {S : Set ℝ} (hS : IsCompact S) (h0 : (0 : ℝ) ∉ S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s₀ : ℝ, ∀ s ≥ s₀, ∀ t ∈ S, |(∫ z, m z * edT s t z) - m t| ≤ δ := by
  have hSc : IsCompact ((fun t : ℝ => (t : ℂ)) '' S) := hS.image Complex.continuous_ofReal
  have hca : ∀ a ∈ (fun t : ℝ => (t : ℂ)) '' S, ContinuousAt m a := by
    rintro _ ⟨t, ht, rfl⟩
    refine hc.continuousAt (isOpen_ne.mem_nhds ?_)
    intro h; exact h0 (by rwa [Complex.ofReal_eq_zero.1 h] at ht)
  have hu := hSc.uniformContinuousAt_of_continuousAt m hca (Metric.dist_mem_uniformity hδ)
  obtain ⟨η, hη, hu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨s₀, hs₀⟩ := exists_nat_gt (1 / η)
  refine ⟨s₀, fun s hs t ht => ed_mean hm fun z hz => ?_⟩
  have h1 : dist (t : ℂ) z < η := by
    rw [dist_comm, dist_eq_norm]
    refine lt_of_le_of_lt (edK_norm hz) ?_
    have hs' : 1 / η < s := lt_of_lt_of_le hs₀ hs
    have h2 : s < Real.exp s := lt_of_lt_of_le (by linarith) (Real.add_one_le_exp s)
    have h3 : Real.exp (-s) < η := by
      rw [Real.exp_neg]
      refine inv_lt_of_inv_lt₀ hη ?_
      rw [← one_div]; exact hs'.trans h2
    linarith [Real.exp_pos (-s)]
  have h2 := hu h1 (mem_image_of_mem _ ht)
  have h3 : dist (m t) (m z) < δ := h2
  rw [dist_comm, Real.dist_eq] at h3
  exact h3.le

theorem lenDens_add {m : ℂ → ℝ} (hm : LocallyIntegrableOn m (points hWin)) (γ : ℝ) (h : HField) (s t : ℝ) :
    lenDens γ (h + regular hWin m) s t = Real.exp (γ / 2 * m t) * lenDens γ h s t *
      Real.exp (γ / 2 * ((∫ z, m z * edT s t z) - m t)) := by
  have e : ∀ g : HField, lenDens γ g s t = Real.exp (-(γ ^ 2 / 4) * (s + logEnergy (evenPart edgeBump))) *
    Real.exp (γ / 2 * g (edT s t)) := fun _ => rfl
  have e2 : (h + regular hWin m) (edT s t) = h (edT s t) + ∫ z, m z * edT s t z := by
    rw [← Lib.N25_2.regular_apply hm]; rfl
  rw [e, e, e2, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
  congr 1; ring

theorem exp_close {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ u : ℝ, |u| ≤ δ → |Real.exp u - 1| ≤ ε := by
  have h := Real.continuous_exp.continuousAt (x := 0)
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 h ε hε
  refine ⟨δ / 2, by positivity, fun u hu => ?_⟩
  have h1 := h (x := u) (by rw [Real.dist_eq, sub_zero]; linarith)
  rw [Real.dist_eq, Real.exp_zero] at h1
  exact h1.le

end MoT.S10
