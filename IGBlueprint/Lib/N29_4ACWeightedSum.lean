import IGBlueprint.Lib.N29_4WeightedStieltjes

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N29_4
open MathFin

/-- Continuous weights applied to the increments of an absolutely
continuous primitive converge to the corresponding weighted integral. -/
theorem tendsto_weighted_primitive_sum {f : ℝ → ℝ} {g : ℝ≥0 × ℝ≥0 → ℝ} (hg : Continuous g)
    {s t : ℝ≥0} (hst : s ≤ t) (hf : IntervalIntegrable f volume s t) :
    Tendsto (fun n : ℕ => ∑ k ∈ range n,
      g (unifPartIcc s t n k,unifPartIcc s t n (k+1)) *
        ∫ u in ((unifPartIcc s t n k : ℝ≥0) : ℝ)..(unifPartIcc s t n (k+1) : ℝ≥0), f u) atTop
      (𝓝 (∫ u in (s:ℝ)..(t:ℝ), g (u.toNNReal,u.toNNReal)*f u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let D := ∫ u in (s:ℝ)..(t:ℝ), ‖f u‖
  have hD : 0 ≤ D := intervalIntegral.integral_nonneg (by exact_mod_cast hst) fun _ _ => norm_nonneg _
  let η := ε/(D+1)
  have hη : 0 < η := div_pos hε (by linarith)
  have hηD : η*D < ε := by dsimp [η]; rw [div_mul_eq_mul_div,div_lt_iff₀ (by linarith : 0 < D+1)]; nlinarith
  obtain ⟨δ,hδ,hosc⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg.continuousOn) η hη
  obtain ⟨N,hN⟩ := exists_nat_gt (((t:ℝ)-s)/δ)
  refine ⟨N+1,fun n hn => ?_⟩
  have hn0 : 0 < n := (Nat.succ_pos N).trans_le hn
  have hnR : (0:ℝ) < n := by exact_mod_cast hn0
  have hmesh : ((t:ℝ)-s)/n < δ := by
    rw [div_lt_iff₀ hnR]
    rw [div_lt_iff₀ hδ] at hN
    have hh : (N:ℝ) < n := by exact_mod_cast Nat.lt_of_succ_le hn
    nlinarith
  let π := unifPartIcc s t n
  have hπ : Monotone π := unifPartIcc_mono s t n
  have h0 : π 0 = s := unifPartIcc_zero s t n
  have hlast : π n = t := unifPartIcc_self hst hn0.ne'
  have hmem (k : ℕ) (hk : k ≤ n) : π k ∈ Icc s t :=
    ⟨h0 ▸ hπ (Nat.zero_le k),(hπ hk).trans_eq hlast⟩
  have hcell (k : ℕ) (hk : k < n) {u : ℝ} (hu : u ∈ Icc (π k:ℝ) (π (k+1):ℝ)) :
      |g (π k,π (k+1))-g (u.toNNReal,u.toNNReal)| ≤ η := by
    have hu0 : 0 ≤ u := (π k).coe_nonneg.trans hu.1
    have hum : u.toNNReal ∈ Icc (π k) (π (k+1)) := by
      refine ⟨?_,Real.toNNReal_le_iff_le_coe.2 hu.2⟩
      exact_mod_cast (show (π k : ℝ) ≤ u.toNNReal from by rw [Real.coe_toNNReal _ hu0]; exact hu.1)
    have hu' : u.toNNReal ∈ Icc s t := ⟨(hmem k hk.le).1.trans hum.1,hum.2.trans (hmem (k+1) hk).2⟩
    apply le_of_lt
    rw [←Real.dist_eq]
    apply hosc (π k,π (k+1)) ⟨hmem k hk.le,hmem (k+1) hk⟩ (u.toNNReal,u.toNNReal) ⟨hu',hu'⟩
    rw [Prod.dist_eq, max_lt_iff, NNReal.dist_eq,NNReal.dist_eq,Real.coe_toNNReal _ hu0]
    have hstep := unifPartIcc_succ_sub hst n k
    change ((π (k+1):ℝ)-(π k:ℝ)) = _ at hstep
    constructor
    · rw [abs_of_nonpos (sub_nonpos.2 hu.1)]; linarith [hu.1,hu.2]
    · rw [abs_of_nonneg (sub_nonneg.2 hu.2)]; linarith [hu.1,hu.2]
  have hsT : (s:ℝ) ≤ t := by exact_mod_cast hst
  have hi {k : ℕ} (hk : k < n) : IntervalIntegrable f volume (π k:ℝ) (π (k+1):ℝ) := by
    apply hf.mono_set
    rw [Set.uIcc_of_le hsT,Set.uIcc_of_le (by exact_mod_cast hπ (Nat.le_succ k))]
    exact Icc_subset_Icc (by exact_mod_cast (hmem k hk.le).1) (by exact_mod_cast (hmem (k+1) hk).2)
  have hgi : IntervalIntegrable (fun u : ℝ => g (u.toNNReal,u.toNNReal)*f u) volume s t :=
    hf.continuousOn_mul (hg.comp (continuous_real_toNNReal.prodMk continuous_real_toNNReal)).continuousOn
  have hi' {k : ℕ} (hk : k < n) : IntervalIntegrable (fun u : ℝ => g (u.toNNReal,u.toNNReal)*f u) volume (π k:ℝ) (π (k+1):ℝ) :=
    (hi hk).continuousOn_mul (hg.comp (continuous_real_toNNReal.prodMk continuous_real_toNNReal)).continuousOn
  have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (π k:ℝ)) (n := n) (fun k hk => hi' hk)
  have hsumD := intervalIntegral.sum_integral_adjacent_intervals (a := fun k => (π k:ℝ)) (n := n) (fun k hk => (hi hk).norm)
  rw [h0,hlast] at hsum hsumD
  change dist (∑ k ∈ range n, g (π k,π (k+1))*∫ u in (π k:ℝ)..(π (k+1):ℝ), f u) _ < ε
  rw [Real.dist_eq,←hsum,←sum_sub_distrib]
  refine lt_of_le_of_lt ((abs_sum_le_sum_abs _ _).trans ?_) hηD
  calc
    (∑ k ∈ range n, |g (π k,π (k+1))*(∫ u in (π k:ℝ)..(π (k+1):ℝ), f u)-
      ∫ u in (π k:ℝ)..(π (k+1):ℝ), g (u.toNNReal,u.toNNReal)*f u|) ≤
      ∑ k ∈ range n, η*(∫ u in (π k:ℝ)..(π (k+1):ℝ), ‖f u‖) := by
        apply sum_le_sum
        intro k hk
        have hk' := mem_range.1 hk
        rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_sub ((hi hk').const_mul _) (hi' hk')]
        rw [←Real.norm_eq_abs,←intervalIntegral.integral_const_mul]
        apply intervalIntegral.norm_integral_le_of_norm_le (by exact_mod_cast hπ (Nat.le_succ k))
        · refine ae_of_all _ fun u hu => ?_
          rw [←sub_mul,Real.norm_eq_abs,abs_mul]
          exact mul_le_mul_of_nonneg_right (hcell k hk' ⟨hu.1.le,hu.2⟩) (abs_nonneg _)
        · exact (hi hk').norm.const_mul η
    _ = η*D := by rw [←mul_sum,hsumD]

end IGBlueprint.Lib.N29_4
