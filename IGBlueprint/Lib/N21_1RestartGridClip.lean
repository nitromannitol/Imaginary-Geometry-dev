import IGBlueprint.Lib.N21_1RestartGridAdapted

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N21_1Pair

open IGBlueprint.Lib.N2_2Ito IGBlueprint.Lib.N2_2Avg

/-- Clipping both endpoints to the deterministic grid horizon preserves
all coefficients on that grid. -/
theorem restartGridCoeff_clip {s t : ℝ≥0} (n i : ℕ) (hi : i < (n+1)^2) :
    (s ≤ gridT n i  ∧  gridT n i < t)  ↔ 
      min s (gridT n ((n+1)^2)) ≤ gridT n i  ∧  gridT n i < min t (gridT n ((n+1)^2)) := by
  have h : gridT n i < gridT n ((n+1)^2) := (NNReal.coe_lt_coe).1 (grid_strictMono n hi)
  simp only [min_le_iff,lt_min_iff]
  exact ⟨fun h' => ⟨Or.inl h'.1,h'.2,h⟩,fun h' => ⟨h'.1.resolve_right (not_le_of_gt h),h'.2.1⟩⟩

/-- Exact shape of each truncated random interval step function. -/
theorem stepC_gridInterval_clip {s t : ℝ≥0} (hst : s ≤ t) (n : ℕ) (c u : ℝ) :
    stepC n (fun i => if s ≤ gridT n i  ∧  gridT n i < t then c else 0) u=
      (Ioc (grid n (restartGridIndex n (min s (gridT n ((n+1)^2)))))
        (grid n (restartGridIndex n (min t (gridT n ((n+1)^2)))))).indicator (fun _ => c) u := by
  have h := stepC_gridInterval (min_le_min_right (gridT n ((n+1)^2)) hst) n (min_le_right _ _) c u
  rw [← h]
  unfold stepC
  apply Finset.sum_congr rfl
  intro i hi
  simp only [restartGridCoeff_clip n i (Finset.mem_range.1 hi) (s := s) (t := t)]

/-- The rounded step for one finite interval converges in time almost
everywhere to its actual interval indicator. -/
theorem ae_tendsto_gridInterval {s t : ℝ≥0} (hst : s ≤ t) (c : ℝ) :
    ∀ᵐ u ∂volume, Tendsto (fun n => stepC n (fun i => if s ≤ gridT n i  ∧  gridT n i < t then c else 0) u) atTop
      (𝓝 ((Ioc (s:ℝ) t).indicator (fun _ => c) u)) := by
  have ht : ∀ᶠ n in atTop,t ≤ gridT n ((n+1)^2) := by
    have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    filter_upwards [h.eventually_ge_atTop (t:ℝ)] with n hn
    exact_mod_cast (by rwa [coe_gridT,grid_sq] : (t:ℝ) ≤ (gridT n ((n+1)^2):ℝ))
  have hs0 : ∀ᵐ u ∂(volume : Measure ℝ),u≠(s:ℝ) := by simp [ae_iff]
  have ht0 : ∀ᵐ u ∂(volume : Measure ℝ),u≠(t:ℝ) := by simp [ae_iff]
  have hsr : Tendsto (fun n => grid n (restartGridIndex n s)) atTop (𝓝 (s:ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_restartGrid s)
  have htr : Tendsto (fun n => grid n (restartGridIndex n t)) atTop (𝓝 (t:ℝ)) :=
    NNReal.continuous_coe.continuousAt.tendsto.comp (tendsto_restartGrid t)
  filter_upwards [hs0,ht0] with u huS huT
  apply tendsto_const_nhds.congr'
  by_cases hu : u∈Ioc (s:ℝ) t
  · have hh : u < (t:ℝ) := lt_of_le_of_ne hu.2 huT
    filter_upwards [ht,hsr.eventually_lt_const hu.1,htr.eventually_const_lt hh] with n hn hs' ht'
    rw [stepC_gridInterval hst n hn,indicator_of_mem (show u∈Ioc (grid n (restartGridIndex n s)) (grid n (restartGridIndex n t)) from ⟨hs',ht'.le⟩),indicator_of_mem hu]
  · by_cases h : u ≤ (s:ℝ)
    · have h' := lt_of_le_of_ne h huS
      filter_upwards [ht,hsr.eventually_const_lt h'] with n hn hs'
      rw [stepC_gridInterval hst n hn,indicator_of_notMem (show u∉Ioc (grid n (restartGridIndex n s)) (grid n (restartGridIndex n t)) from fun h => (not_lt_of_ge hs'.le) h.1),indicator_of_notMem hu]
    · have h' : (t:ℝ) < u := lt_of_not_ge fun hh => hu ⟨lt_of_not_ge h,hh⟩
      filter_upwards [ht,htr.eventually_lt_const h'] with n hn ht'
      rw [stepC_gridInterval hst n hn,indicator_of_notMem (show u∉Ioc (grid n (restartGridIndex n s)) (grid n (restartGridIndex n t)) from fun h => (not_lt_of_ge h.2) ht'),indicator_of_notMem hu]

end IGBlueprint.Lib.N21_1Pair
