import IGBlueprint.Lib.N4_1ItoTime

/-! The error in freezing the derivative squared at the start of a
time cell is controlled by its oscillation times the bracket increment. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
open scoped NNReal
namespace IGBlueprint.Lib.N4_1

theorem image_clock_error {u v : ℝ≥0} {α : ℝ → ℝ} {D : ℝ≥0 → ℝ}
    {e : ℝ} (huv : u ≤ v) (ha : IntervalIntegrable α volume u v)
    (hn : ∀ t, 0 ≤ α t) (hd : IntervalIntegrable
      (fun t : ℝ => D t.toNNReal ^ 2 * α t) volume u v)
    (he : ∀ t ∈ Icc u v, |D u ^ 2 - D t ^ 2| ≤ e) :
    |D u ^ 2 * (∫ t in (u:ℝ)..v, α t) - (∫ t in (u:ℝ)..v, D t.toNNReal ^ 2 * α t)| ≤
      e * (∫ t in (u:ℝ)..v, α t) := by
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_sub (ha.const_mul _) hd,
    ← Real.norm_eq_abs,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.norm_integral_le_of_norm_le (NNReal.coe_le_coe.2 huv) ?_ (ha.const_mul e)
  refine ae_of_all _ fun t ht => ?_
  have h : t.toNNReal ∈ Icc u v := by
    rw [mem_Icc,← NNReal.coe_le_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _
      (u.coe_nonneg.trans ht.1.le)]
    exact ⟨ht.1.le,ht.2⟩
  rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg (hn t)]
  exact mul_le_mul_of_nonneg_right (he _ h) (hn _)

theorem slow_clock_freeze {A I D : ℝ≥0 → ℝ} {α : ℝ → ℝ}
    (ha : ∀ u v : ℝ≥0, IntervalIntegrable α volume u v)
    (hn : ∀ t, 0 ≤ α t)
    (hd : ∀ u v : ℝ≥0, IntervalIntegrable (fun t : ℝ => D t.toNNReal ^ 2 * α t) volume u v)
    (hc : UniformContinuous (fun t => D t ^ 2))
    (hA : ∀ u v, A v - A u = ∫ t in (u:ℝ)..v, α t)
    (hI : ∀ u v, I v - I u = ∫ t in (u:ℝ)..v, D t.toNNReal ^ 2 * α t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u v : ℝ≥0, u ≤ v → (v : ℝ)-u ≤ δ →
      |D u ^ 2 * (A v-A u) - (I v-I u)| ≤ ε * (A v-A u) := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuous_iff.1 hc ε hε
  refine ⟨δ/2,by positivity,?_⟩
  intro u v huv ht
  rw [hA u v,hI u v]
  refine image_clock_error huv (ha u v) hn (hd u v) fun t h' => ?_
  rw [← Real.dist_eq]
  apply le_of_lt
  apply h
  rw [NNReal.dist_eq,abs_of_nonpos (sub_nonpos.2 (NNReal.coe_le_coe.2 h'.1))]
  linarith [NNReal.coe_le_coe.2 h'.2]

end IGBlueprint.Lib.N4_1
