import IGBlueprint.Chordal
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Helpers for node 1.2

Quadratic-variation facts for a stage law whose driver vanishes almost surely. The body of
`IGBlueprint.QuadraticVariation` (defined in `S01`, which imports this file) is written out
in full, so that these lemmas apply to it by unfolding.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N1_2

open IGBlueprint

/-- A driver vanishing almost surely has quadratic variation zero along every partition
sequence (the body of `QuadraticVariation ν 0`). -/
theorem qv_zero_of_W_zero {ν : Measure Stage} (h : ∀ᵐ a ∂ν, ∀ t, a.W t = 0) :
    ∀ (T : ℝ≥0) (m : ℕ → ℕ) (u : ℕ → ℕ → ℝ≥0),
      (∀ n, Monotone (u n) ∧ u n 0 = 0 ∧ u n (m n) = T) →
      (∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, ∀ i < m n, u n (i+1) - u n i ≤ ε) →
      TendstoInMeasure ν
        (fun n a => ∑ i ∈ Finset.range (m n), (a.W (u n (i+1)) - a.W (u n i))^2)
        atTop (fun _ => (0 : ℝ) * T) := by
  intro T m u _ _ ε hε
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  symm
  refine measure_mono_null (fun a ha => ?_) (ae_iff.1 h)
  simp only [Set.mem_ofPred_eq] at ha ⊢
  intro hW
  have hs : (∑ i ∈ Finset.range (m n), (a.W (u n (i+1)) - a.W (u n i))^2) = 0 := by
    simp [hW]
  rw [hs, zero_mul, edist_self] at ha
  exact (not_le.2 hε) ha

/-- A standard partition sequence of `[0,1]` with mesh tending to zero. -/
theorem exists_partition : ∃ u : ℕ → ℕ → ℝ≥0,
    (∀ n, Monotone (u n) ∧ u n 0 = 0 ∧ u n (n+1) = 1) ∧
    (∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, ∀ i < n+1, u n (i+1) - u n i ≤ ε) := by
  refine ⟨fun n i => ((min i (n+1) : ℕ) : ℝ≥0) / ((n+1 : ℕ) : ℝ≥0),
    fun n => ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    dsimp only
    gcongr ?_ / _
    exact Nat.cast_le.2 (by omega)
  · simp
  · dsimp only
    rw [min_self]
    exact div_self (by positivity)
  · intro ε hε
    have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε')]
      with n hn i hi
    show ((min (i+1) (n+1) : ℕ) : ℝ≥0) / ((n+1 : ℕ) : ℝ≥0) -
      ((min i (n+1) : ℕ) : ℝ≥0) / ((n+1 : ℕ) : ℝ≥0) ≤ ε
    rw [min_eq_left (by omega : i + 1 ≤ n + 1), min_eq_left (by omega : i ≤ n + 1),
      tsub_le_iff_left, ← NNReal.coe_le_coe]
    push_cast
    rw [add_div]
    linarith

/-- A driver vanishing almost surely under a probability law cannot have strictly positive
quadratic variation (the negation of the body of `QuadraticVariation ν q`, `0 < q`). -/
theorem not_qv_pos_of_W_zero {ν : Measure Stage} [IsProbabilityMeasure ν]
    (h : ∀ᵐ a ∂ν, ∀ t, a.W t = 0) {q : ℝ} (hq : 0 < q)
    (hQ : ∀ (T : ℝ≥0) (m : ℕ → ℕ) (u : ℕ → ℕ → ℝ≥0),
      (∀ n, Monotone (u n) ∧ u n 0 = 0 ∧ u n (m n) = T) →
      (∀ ε : ℝ≥0, 0 < ε → ∀ᶠ n in atTop, ∀ i < m n, u n (i+1) - u n i ≤ ε) →
      TendstoInMeasure ν
        (fun n a => ∑ i ∈ Finset.range (m n), (a.W (u n (i+1)) - a.W (u n i))^2)
        atTop (fun _ => q * T)) : False := by
  obtain ⟨u, hu1, hu2⟩ := exists_partition
  have hT := hQ 1 (fun n => n + 1) u hu1 hu2 (ENNReal.ofReal (q / 2))
    (ENNReal.ofReal_pos.2 (by positivity))
  have h1 : ∀ n : ℕ, (1 : ℝ≥0∞) ≤ ν {a | ENNReal.ofReal (q / 2) ≤ edist
      (∑ i ∈ Finset.range (n+1), (a.W (u n (i+1)) - a.W (u n i))^2) (q * ((1 : ℝ≥0) : ℝ))} := by
    intro n
    set S := {a : Stage | ENNReal.ofReal (q / 2) ≤ edist
      (∑ i ∈ Finset.range (n+1), (a.W (u n (i+1)) - a.W (u n i))^2) (q * ((1 : ℝ≥0) : ℝ))}
    have hc : ν Sᶜ = 0 := by
      refine measure_mono_null (fun a ha => ?_) (ae_iff.1 h)
      simp only [S, Set.mem_compl_iff, Set.mem_ofPred_eq] at ha ⊢
      intro hW
      apply ha
      have hs : (∑ i ∈ Finset.range (n+1), (a.W (u n (i+1)) - a.W (u n i))^2) = 0 := by
        simp [hW]
      rw [hs, NNReal.coe_one, mul_one, edist_dist, dist_comm, Real.dist_eq, sub_zero,
        abs_of_pos hq]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc (1 : ℝ≥0∞) = ν univ := measure_univ.symm
      _ = ν (S ∪ Sᶜ) := by rw [union_compl_self]
      _ ≤ ν S + ν Sᶜ := measure_union_le _ _
      _ = ν S := by rw [hc, add_zero]
  have := ge_of_tendsto' hT h1
  exact absurd this (by simp)

end IGBlueprint.Lib.N1_2
