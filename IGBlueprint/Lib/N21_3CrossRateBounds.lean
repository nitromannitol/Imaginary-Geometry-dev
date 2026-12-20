import IGBlueprint.Lib.N21_3CenterCrossRate

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N21_3
open IGBlueprint IGBlueprint.Lib QuantumZipper.CA.Koebe

theorem centerCross_rate_bound {e : PlaneRay} (he : e.admissible) {T : ℝ} (hT : 0 ≤ T)
    {b ψ : LQGMetric.TestOn puncPlane} {trg : ℝ → ℝ} (htrg : ∀ x,|trg x| ≤ 1) (htrgc : Continuous trg)
    {c : ℝ} (hEq : ∀ u ∈ Icc 0 T,planeCross e 0 b ψ-planeCross e u b ψ=
      ∫ v in (0:ℝ)..u,centerCrossDens trg c e v)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) :
    |planeCross e s b ψ-planeCross e t b ψ| ≤ Real.exp T*|c| *(t-s) := by
  have hI : ∀ u ∈ Icc 0 T,IntervalIntegrable (centerCrossDens trg c e) volume 0 u := fun u hu=>
    ((continuousOn_centerCrossDens htrgc c he hT).mono (Icc_subset_Icc le_rfl hu.2)).intervalIntegrable_of_Icc hu.1
  have heq : planeCross e s b ψ-planeCross e t b ψ=∫ v in s..t,centerCrossDens trg c e v := by
    rw [← intervalIntegral.integral_interval_sub_left (hI t ⟨hs.trans hst,ht⟩) (hI s ⟨hs,hst.trans ht⟩),
      ← hEq _ ⟨hs,hst.trans ht⟩,← hEq _ ⟨hs.trans hst,ht⟩]
    ring
  rw [heq,← Real.norm_eq_abs]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=s) (b:=t) (C:=Real.exp T*|c|) (f:=centerCrossDens trg c e) (fun u hu=>by
    rw [uIoc_of_le hst] at hu
    simpa [Real.norm_eq_abs] using centerCrossDens_abs htrg c e (hu.2.trans ht))
  simpa [abs_of_nonneg (sub_nonneg.2 hst)] using h

theorem centerCross_initial_bound {e : PlaneRay} (he : e.admissible) {T : ℝ} (hT : 0 ≤ T)
    {b ψ : LQGMetric.TestOn puncPlane} {trg : ℝ → ℝ} (htrg : ∀ x,|trg x| ≤ 1) (htrgc : Continuous trg)
    {c : ℝ} (hEq : ∀ u ∈ Icc 0 T,planeCross e 0 b ψ-planeCross e u b ψ=
      ∫ v in (0:ℝ)..u,centerCrossDens trg c e v)
    {K : ℝ} (hK : |planeCross e 0 b ψ| ≤ K) {u : ℝ} (hu : u ∈ Icc 0 T) :
    |planeCross e u b ψ| ≤ K+Real.exp T*|c| *T := by
  have h := centerCross_rate_bound he hT htrg htrgc hEq le_rfl hu.1 hu.2
  rw [sub_zero] at h
  calc
    |planeCross e u b ψ|  ≤  |planeCross e 0 b ψ|+|planeCross e 0 b ψ-planeCross e u b ψ| := by
      have h' := abs_sub (planeCross e 0 b ψ) (planeCross e 0 b ψ-planeCross e u b ψ)
      rw [sub_sub_cancel] at h'
      exact h'
    _  ≤  _ := add_le_add hK (h.trans (mul_le_mul_of_nonneg_left hu.2 (by positivity)))

end IGBlueprint.Lib.N21_3
