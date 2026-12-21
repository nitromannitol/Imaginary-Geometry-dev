import IGBlueprint.Lib.N21_1DiskSimultMean
import IGBlueprint.Lib.N21_1DiskPoissonHarm

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

/-- A predictable sum is zero if the path's test integrand has vanished
through the observation time. The moving averages look backward. -/
theorem predictableSum_zero_before {Ω : Type} {p : Ω → ℝ≥0 → ℝ} {B : ℝ≥0 → Ω → ℝ}
    (τ : Ω → ℝ≥0∞) (ω : Ω) (t : ℝ≥0) (hτ : τ ω=(t:ℝ≥0∞))
    (hp : ∀ s≤t,p ω s=0) (n : ℕ) : predictableSum p B τ n ω=0 := by
  unfold predictableSum
  apply Finset.sum_eq_zero
  intro i hi
  dsimp only
  by_cases hti : (t:ℝ)≤(i:ℝ)*((n:ℝ)+1)⁻¹
  · have hti' : (t:ℝ)≤((i+1:ℕ):ℝ)*((n:ℝ)+1)⁻¹ := by
      apply hti.trans
      gcongr
      exact Nat.le_succ i
    have hlo : t≤((i:ℝ)*((n:ℝ)+1)⁻¹).toNNReal := by
      exact_mod_cast hti.trans (Real.le_coe_toNNReal _)
    have hhi : t≤(((i+1:ℕ):ℝ)*((n:ℝ)+1)⁻¹).toNNReal := by
      exact_mod_cast hti'.trans (Real.le_coe_toNNReal _)
    rw [hτ,min_eq_left (ENNReal.coe_le_coe.2 hhi),min_eq_left (ENNReal.coe_le_coe.2 hlo),sub_self,mul_zero]
  · have hb : (i:ℝ)*((n:ℝ)+1)⁻¹≤(t:ℝ) := le_of_not_ge hti
    have hle : ((i-1:ℕ):ℝ)*((n:ℝ)+1)⁻¹≤(i:ℝ)*((n:ℝ)+1)⁻¹ := by
      gcongr
      exact Nat.sub_le i 1
    have he : (∫ u in ((i-1:ℕ):ℝ)*((n:ℝ)+1)⁻¹..(i:ℝ)*((n:ℝ)+1)⁻¹,p ω u.toNNReal)=0 := by
      rw [← intervalIntegral.integral_zero]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le hle] at hu
      exact hp _ (by exact_mod_cast (Real.toNNReal_le_iff_le_coe).2 (hu.2.trans hb))
    rw [he,zero_div,zero_mul]

/-- On every live path where a fixed test is supported in the residual,
all predictable sums of its negative Laplacian vanish. -/
theorem radial_predictableSum_dirTest_zero {r : Radial} (hc : Continuous r.W) (hv : r.valid)
    {t : ℝ≥0} (ht : (t:ℝ≥0∞)<r.life) (φ : DiskTest) (hφ : tsupport φ⊆r.residual t) (q b : ℝ) (a : CircleWord) (n : ℕ) :
    predictableSum (fun r t => against (r.poisson t) (dirTest φ)) (fun t r => r.innovation a q b t)
      (fun _ : Radial => (t:ℝ≥0∞)) n r=0 := by
  exact predictableSum_zero_before (p := fun r t => against (r.poisson t) (dirTest φ))
    (B := fun t r => r.innovation a q b t) (fun _ : Radial => (t:ℝ≥0∞)) r t rfl
    (fun s hs => radial_poisson_dirTest_zero_before hc hv hs ht φ hφ) n

end IGBlueprint.Lib.N21_1Pair
