import IGBlueprint.Lib.PrintedR4AEndNest

/-!
# The limit of the drifts, whether or not the intervals stay bounded
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Classical NNReal ENNReal

namespace IGBlueprint.PrintedIV.EndFamily

open IGBlueprint.PrintedIV.EndSigma

/-- As the limit of drifts, without a bound on the intervals. -/
theorem exists_limit_drift' {θ : ℕ → ℝ → ℝ} {c : ℕ → ℝ} {C : ℕ → ℝ} {E : ℝ}
    (hm : ∀ n, StronglyMeasurable (θ n)) (hb : ∀ n r, |θ n r| ≤ C n)
    (hc : Monotone c) (hc0 : ∀ n, 0 ≤ c n)
    (hag : ∀ m k, m ≤ k → ∀ r ∈ Icc 0 (c m), θ k r = θ m r) (h0 : ∀ n r, c n < r → θ n r = 0)
    (hE : ∀ n t, 0 ≤ t → ∫ r in (0 : ℝ)..t, θ n r ^ 2 ≤ E) :
    ∃ F : ℝ → ℝ, Continuous F ∧
      ∀ t, 0 ≤ t → Tendsto (fun n => ∫ r in (0 : ℝ)..t, θ n r) atTop (𝓝 (F t)) := by
  by_cases hcB : BddAbove (range c)
  · exact exists_limit_drift hm hb hc hc0 hcB hag h0 hE
  have hex : ∀ t : ℝ, ∃ m, t ≤ c m := fun t => by
    obtain ⟨x, ⟨m, rfl⟩, h⟩ := not_bddAbove_iff.1 hcB t
    exact ⟨m, h.le⟩
  choose m hmc using hex
  have hsame : ∀ (j k : ℕ) (t : ℝ), 0 ≤ t → t ≤ c j → t ≤ c k →
      ∫ r in (0 : ℝ)..t, θ j r = ∫ r in (0 : ℝ)..t, θ k r := by
    intro j k t ht hj hk
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le ht] at hr
    rcases le_total j k with h | h
    · exact (hag j k h r ⟨hr.1, hr.2.trans hj⟩).symm
    · exact hag k j h r ⟨hr.1, hr.2.trans hk⟩
  have hint : ∀ n (a b : ℝ), IntervalIntegrable (θ n) volume a b := fun n a b => by
    refine (intervalIntegrable_const (c := C n)).mono_fun' (hm n).aestronglyMeasurable
      (ae_of_all _ fun r => ?_)
    show ‖θ n r‖ ≤ C n
    rw [Real.norm_eq_abs]
    exact hb n r
  set F : ℝ → ℝ := fun t => ∫ r in (0 : ℝ)..max t 0, θ (m (max t 0)) r with hF
  refine ⟨F, continuous_iff_continuousAt.2 fun t => ?_, fun t ht => ?_⟩
  · set M := m (max t 0 + 1) with hM
    have hprim : Continuous fun s : ℝ => ∫ r in (0 : ℝ)..max s 0, θ M r :=
      (intervalIntegral.continuous_primitive (hint M) 0).comp (continuous_id.max continuous_const)
    refine hprim.continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds (show t < max t 0 + 1 by
      linarith [le_max_left t 0])] with s hs
    have h1 : max s 0 ≤ c M :=
      le_trans (max_le hs.le (by linarith [le_max_right t 0])) (hmc (max t 0 + 1))
    exact (hsame (m (max s 0)) M (max s 0) (le_max_right _ _) (hmc _) h1).symm
  · have he : F t = ∫ r in (0 : ℝ)..t, θ (m t) r := by
      simp only [hF, max_eq_left ht]
    rw [he]
    refine tendsto_atTop_of_eventually_const (i₀ := m t) fun k hk => ?_
    exact hsame _ _ _ ht ((hmc t).trans (hc hk)) (hmc t)

end IGBlueprint.PrintedIV.EndFamily
