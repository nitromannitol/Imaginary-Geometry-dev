import IGBlueprint.Lib.N3_2ZhanGapUnique

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N3_2

/-- Translate the actual additive integral equation at a deterministic
positive time. The translated driver is the exact Brownian increment. -/
theorem translate_integral_equation {f X B : ℝ → ℝ} {T a t σ : ℝ}
    (ha : 0≤a) (ht : 0≤t) (hat : a+t≤T)
    (hI : IntervalIntegrable f volume 0 T)
    (hEq : ∀ s∈Icc (0:ℝ) T,X s=X 0+σ*B s+∫ u in (0:ℝ)..s,f u) :
    X (a+t)=X a+σ*(B (a+t)-B a)+∫ u in (0:ℝ)..t,f (a+u) := by
  have hI₁ : IntervalIntegrable f volume 0 a := hI.mono_set (by rw [uIcc_of_le ha,uIcc_of_le (ha.trans (le_trans (le_add_of_nonneg_right ht) hat))]; exact Icc_subset_Icc_right (le_trans (le_add_of_nonneg_right ht) hat))
  have hI₂ : IntervalIntegrable f volume a (a+t) := hI.mono_set (by
    rw [uIcc_of_le (le_add_of_nonneg_right ht),uIcc_of_le (ha.trans (le_trans (le_add_of_nonneg_right ht) hat))]
    exact Icc_subset_Icc ha hat)
  rw [intervalIntegral.integral_comp_add_left,add_zero]
  rw [hEq _ ⟨by positivity,hat⟩,hEq a ⟨ha,by linarith⟩,
    ←intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂]
  ring

/-- The translated solution retains the integral equation on the longer
interval when it agrees with the original prefix at the splice time. -/
theorem splice_integral_equation {f X B : ℝ → ℝ} {a t σ : ℝ}
    (ha : 0≤a) (ht : a≤t)
    (hI₁ : IntervalIntegrable f volume 0 a) (hI₂ : IntervalIntegrable f volume a t)
    (hprefix : X a=X 0+σ*B a+∫ u in (0:ℝ)..a,f u)
    (hsuffix : X t=X a+σ*(B t-B a)+∫ u in (0:ℝ)..(t-a),f (a+u)) :
    X t=X 0+σ*B t+∫ u in (0:ℝ)..t,f u := by
  rw [intervalIntegral.integral_comp_add_left,add_zero,show a+(t-a)=t by ring,hprefix] at hsuffix
  rw [hsuffix,←intervalIntegral.integral_add_adjacent_intervals hI₁ hI₂]
  ring

end IGBlueprint.Lib.N3_2
