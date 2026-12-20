import IGBlueprint.Lib.LbFinB
import IGBlueprint.Lib.N20_1G

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N20_1

private theorem tendsto_level_tail {C c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => C * Real.exp (-c * t)) atTop (𝓝 0) := by
  have hmul := (tendsto_id.const_mul_atTop hc : Tendsto (fun t : ℝ => c * t) atTop atTop)
  have hneg : Tendsto (fun t : ℝ => -c * t) atTop atBot := by
    have h := tendsto_neg_atTop_atBot.comp hmul
    change Tendsto (fun t => -(c * t)) atTop atBot at h
    simpa only [neg_mul] using h
  simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_atBot.comp hneg).const_mul C

/-- Without a visit before `T`, the frozen level delay is at least `T`. -/
theorem le_delay_of_no_visit {X : Angle} {b : ℝ} {T : ℝ≥0}
    (h : ¬ ∃ t : ℝ≥0, t < T ∧ X t = b) : (T : ℝ≥0∞) ≤ delay X b := by
  unfold delay
  apply le_sInf
  rintro t ⟨u, hu, rfl⟩
  exact ENNReal.coe_le_coe.2 (le_of_not_gt fun ht => h ⟨u, ht, hu⟩)

/-- There is a deterministic time by which the gap visits any fixed interior level with
probability as close to one as desired, uniformly in the initial driver and sided gap. -/
theorem exists_time_level_visit {q ρ μ b : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hb : b ∈ Ioo 0 (2 * π)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ≥0, ∀ w x, x ∈ Icc (0 : ℝ) (2 * π) →
      1 - δ ≤ (OneRadial q ρ μ w x).real {r | ∃ t : ℝ≥0, t < T ∧ r.oneGap t = b} := by
  obtain ⟨C, c, hC, hc, htail⟩ := LbFin.levelBounds_tail (μ := μ) hq hρ hb
  have hlim := tendsto_level_tail (C := C) hc
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim.eventually (Iio_mem_nhds hδ))
  let T := M.toNNReal
  have hsmall : C * Real.exp (-c * (T : ℝ)) ≤ δ := (hM T (Real.le_coe_toNNReal M)).le
  refine ⟨T, fun w x hx => ?_⟩
  let P := OneRadial q ρ μ w x
  let S := {r : Radial | ∃ t : ℝ≥0, t < T ∧ r.oneGap t = b}
  haveI : IsProbabilityMeasure P := N20_1G.prob hρ hx
  have hs : P.real Sᶜ ≤ δ := by
    have hincl : Sᶜ ⊆ {r : Radial | (T : ℝ≥0∞) ≤ delay r.oneGap b} :=
      fun _ hr => le_delay_of_no_visit hr
    exact (measureReal_mono hincl (measure_ne_top P _)).trans ((htail x hx w T).trans hsmall)
  have hunion : P univ ≤ P S + P Sᶜ := by
    rw [← Set.union_compl_self S]
    exact measure_union_le S Sᶜ
  have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨measure_ne_top P S, measure_ne_top P Sᶜ⟩) hunion
  rw [ENNReal.toReal_add (measure_ne_top P S) (measure_ne_top P Sᶜ), measure_univ, ENNReal.toReal_one] at hreal
  change 1 - δ ≤ P.real S
  change 1 ≤ P.real S + P.real Sᶜ at hreal
  linarith

/-- Every radial one-force path visits its antipodal gap almost surely. -/
theorem ae_visits_pi {q ρ μ w x : ℝ} (hq : 0 < q) (hρ : -2 < ρ)
    (hx : x ∈ Icc (0 : ℝ) (2 * π)) :
    ∀ᵐ r ∂OneRadial q ρ μ w x, ∃ t : ℝ≥0, r.oneGap t = π := by
  let P := OneRadial q ρ μ w x
  let S := {r : Radial | ¬ ∃ t : ℝ≥0, r.oneGap t = π}
  haveI : IsProbabilityMeasure P := N20_1G.prob hρ hx
  have hb : π ∈ Ioo 0 (2 * π) := ⟨Real.pi_pos, by linarith [Real.pi_pos]⟩
  obtain ⟨C, c, hC, hc, htail⟩ := LbFin.levelBounds_tail (μ := μ) hq hρ hb
  have hlim := tendsto_level_tail (C := C) hc
  have hs : P.real S ≤ 0 := by
    refine ge_of_tendsto hlim (eventually_atTop.2 ⟨0, fun t ht => ?_⟩)
    have hincl : S ⊆ {r : Radial | (t.toNNReal : ℝ≥0∞) ≤ delay r.oneGap π} :=
      fun _ hr => le_delay_of_no_visit fun ⟨u, _, hu⟩ => hr ⟨u, hu⟩
    have hbound := (measureReal_mono hincl (measure_ne_top P _)).trans (htail x hx w t.toNNReal)
    rwa [Real.coe_toNNReal _ ht] at hbound
  have hzero : P S = 0 := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top P S)]
    exact ENNReal.ofReal_eq_zero.2 hs
  exact (measure_eq_zero_iff_ae_notMem.1 hzero).mono fun _ h => not_not.1 h

end IGBlueprint.Lib.N20_1
