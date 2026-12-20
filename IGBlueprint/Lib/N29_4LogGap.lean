import IGBlueprint.Lib.N29_4RatioSums

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open MathFin

/-- Logarithmic clock identity for a positive continuous gap with
integrable time derivative. The two endpoint-weight sums squeeze the
log increment, so only absolute continuity of the primitive is used. -/
theorem integral_log_gap {D θ : ℝ≥0 → ℝ} {d : ℝ → ℝ} (hθ : Continuous θ)
    {s t : ℝ≥0} (hst : s ≤ t) (hd : IntervalIntegrable d volume s t)
    (hD : ∀ u ∈ Icc s t, ∀ v ∈ Icc s t, u ≤ v → D v-D u = ∫ r in (u:ℝ)..(v:ℝ), d r)
    (hpos : ∀ u ∈ Icc s t, 0 < D u) (hinv : ∀ u ∈ Icc s t, θ u = (D u)⁻¹) :
    (∫ r in (s:ℝ)..(t:ℝ), θ r.toNNReal*d r) = Real.log (D t)-Real.log (D s) := by
  have hL := tendsto_weighted_primitive_sum (hθ.comp continuous_fst) hst hd
  have hR := tendsto_weighted_primitive_sum (hθ.comp continuous_snd) hst hd
  have help (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      b⁻¹*(b-a) ≤ Real.log b-Real.log a ∧ Real.log b-Real.log a ≤ a⁻¹*(b-a) := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne'] at h1
    have h2 := Real.log_le_sub_one_of_pos (div_pos ha hb)
    rw [Real.log_div ha.ne' hb.ne'] at h2
    constructor
    · calc
        _ = -(a/b-1) := by field_simp; ring
        _ ≤ _ := by linarith
    · calc
        _ ≤ b/a-1 := h1
        _ = _ := by field_simp
  have hb : ∀ᶠ n : ℕ in atTop,
      (∑ k ∈ range n, θ (unifPartIcc s t n (k+1))*(∫ r in (unifPartIcc s t n k:ℝ≥0)..(unifPartIcc s t n (k+1):ℝ≥0), d r)) ≤
          Real.log (D t)-Real.log (D s) ∧
      Real.log (D t)-Real.log (D s) ≤ (∑ k ∈ range n, θ (unifPartIcc s t n k)*
        (∫ r in (unifPartIcc s t n k:ℝ≥0)..(unifPartIcc s t n (k+1):ℝ≥0), d r)) := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    let π := unifPartIcc s t n
    have hπ : Monotone π := unifPartIcc_mono s t n
    have h0 : π 0 = s := unifPartIcc_zero s t n
    have hlast : π n = t := unifPartIcc_self hst hn
    have hmem (k : ℕ) (hk : k ≤ n) : π k ∈ Icc s t := ⟨h0 ▸ hπ (Nat.zero_le k),(hπ hk).trans_eq hlast⟩
    have hsum : (∑ k ∈ range n, (Real.log (D (π (k+1)))-Real.log (D (π k)))) = Real.log (D t)-Real.log (D s) := by
      rw [sum_range_sub (fun k => Real.log (D (π k))) n,h0,hlast]
    constructor
    · rw [←hsum]
      apply sum_le_sum
      intro k hk
      have hk' := mem_range.1 hk
      rw [hinv _ (hmem (k+1) hk'),←hD _ (hmem k hk'.le) _ (hmem (k+1) hk') (hπ (Nat.le_succ k))]
      exact (help _ _ (hpos _ (hmem k hk'.le)) (hpos _ (hmem (k+1) hk'))).1
    · rw [←hsum]
      apply sum_le_sum
      intro k hk
      have hk' := mem_range.1 hk
      rw [hinv _ (hmem k hk'.le),←hD _ (hmem k hk'.le) _ (hmem (k+1) hk') (hπ (Nat.le_succ k))]
      exact (help _ _ (hpos _ (hmem k hk'.le)) (hpos _ (hmem (k+1) hk'))).2
  exact le_antisymm (le_of_tendsto hR (hb.mono fun _ hn => hn.1)) (ge_of_tendsto hL (hb.mono fun _ hn => hn.2))

end IGBlueprint.Lib.N29_4
