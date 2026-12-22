import IGBlueprint.Lib.ExtBeffaraMass

/-!
# Miller–Wu, intersection dimension: weighted points with bounded energy near a compact set
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.ExtMillerWu

/-- **Mass distribution by finite approximations.** -/
theorem dimH_ge_of_mass {S : Set ℂ} (hS : IsCompact S) {a c L : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hL : 0 ≤ L)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (T : Finset ℕ) (q : ℕ → ℂ) (m : ℕ → ℝ), (∀ i ∈ T, 0 < m i) ∧
      (∀ i ∈ T, ∃ s ∈ S, dist (q i) s < ε) ∧ (∀ i ∈ T, ∀ j ∈ T, i ≠ j → q i ≠ q j) ∧
      c ≤ ∑ i ∈ T, m i ∧
      ∑ i ∈ T, ∑ j ∈ T, (if i = j then 0 else m i * m j * ‖q i - q j‖ ^ (-a)) ≤ L ∧
      ∑ i ∈ T, m i ^ 2 ≤ ε) :
    ENNReal.ofReal a ≤ dimH S := by
  classical
  by_contra hlt
  push Not at hlt
  have h0 : μH[a] S = 0 := by
    have h := hausdorffMeasure_of_dimH_lt (d := a.toNNReal) hlt
    rwa [Real.coe_toNNReal _ ha.le] at h
  set ε₀ := c ^ 2 / (4 * (L + 1)) with hε
  have hε0 : 0 < ε₀ := by positivity
  obtain ⟨F, U, d, hUo, hd0, hUd, hcov, hsum⟩ := ExtBeffara.exists_open_cover hS ha h0 hε0
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric (c := fun i : {i // i ∈ F} => U i) hS
    (fun i => hUo i) (by
      intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hcov hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hxi⟩)
  -- a common upper bound for the inverse powers
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ k ∈ F, d k ^ (-a) ≤ M := by
    refine ⟨1 + ∑ k ∈ F, d k ^ (-a), ?_, fun k hk => ?_⟩
    · have : 0 ≤ ∑ k ∈ F, d k ^ (-a) := Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hd0 k).le _
      linarith
    · have := Finset.single_le_sum (f := fun k => d k ^ (-a))
        (fun k _ => Real.rpow_nonneg (hd0 k).le _) hk
      linarith [this]
  obtain ⟨T, q, m, hm, hqS, hq, hmass, hen, hsq⟩ := h (min η (1 / M)) (by positivity)
  have hcl : ∀ i : ℕ, ∃ k, i ∈ T → k ∈ F ∧ q i ∈ U k := fun i => by
    by_cases hi : i ∈ T
    · obtain ⟨s, hs, hds⟩ := hqS i hi
      obtain ⟨k, hk⟩ := hleb s hs
      exact ⟨k.1, fun _ => ⟨k.2, hk (mem_ball.2 (hds.trans_le (min_le_left _ _)))⟩⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose cls hcls using hcl
  set s : ℕ → ℝ := fun k => ∑ i ∈ T with cls i = k, m i with hs
  have e1 : ∑ i ∈ T, m i = ∑ k ∈ F, s k :=
    (Finset.sum_fiberwise_of_maps_to (fun i hi => (hcls i hi).1) _).symm
  have hdp : ∀ k, 0 < d k ^ a := fun k => Real.rpow_pos_of_pos (hd0 k) _
  have cs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul F (r := s) (f := fun k => d k ^ a)
    (g := fun k => d k ^ (-a) * s k ^ 2) (fun k _ => (hdp k).le)
    (fun k _ => mul_nonneg (Real.rpow_nonneg (hd0 k).le _) (sq_nonneg _)) (fun k _ => by
      rw [← mul_assoc, ← Real.rpow_add (hd0 k), add_neg_cancel, Real.rpow_zero, one_mul])
  have e2 : ∑ k ∈ F, d k ^ (-a) * s k ^ 2 ≤ L + 1 := by
    have b1 : ∀ k ∈ F, d k ^ (-a) * s k ^ 2 ≤ ∑ i ∈ T with cls i = k, ∑ j ∈ T,
        ((if i = j then 0 else m i * m j * ‖q i - q j‖ ^ (-a)) + (if i = j then M * m i ^ 2 else 0)) := by
      intro k hk
      rw [hs, sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      rw [Finset.mul_sum]
      obtain ⟨hiT, hik⟩ := Finset.mem_filter.1 hi
      have hnn : ∀ j ∈ T, 0 ≤ (if i = j then 0 else m i * m j * ‖q i - q j‖ ^ (-a)) +
          (if i = j then M * m i ^ 2 else 0) := fun j hj => by
        have := hm i hiT
        have := hm j hj
        split_ifs <;> positivity
      refine le_trans (Finset.sum_le_sum fun j hj => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ T) fun j hj _ => hnn j hj)
      obtain ⟨hjT, hjk⟩ := Finset.mem_filter.1 hj
      by_cases hij : i = j
      · subst hij
        simp only [ite_true, zero_add]
        have := mul_le_mul_of_nonneg_right (hM k hk) (sq_nonneg (m i))
        linarith
      · simp only [hij, ite_false, add_zero]
        have hpos : 0 < ‖q i - q j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hq i hiT j hjT hij))
        have hle : ‖q i - q j‖ ≤ d k := by
          rw [← dist_eq_norm]
          exact hUd k _ (hik ▸ (hcls i hiT).2) _ (hjk ▸ (hcls j hjT).2)
        have := Real.rpow_le_rpow_of_nonpos hpos hle (neg_nonpos.2 ha.le)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left this (mul_pos (hm i hiT) (hm j hjT)).le
    refine (Finset.sum_le_sum b1).trans ?_
    rw [Finset.sum_fiberwise_of_maps_to (fun i hi => (hcls i hi).1)
      (fun i => ∑ j ∈ T, ((if i = j then 0 else m i * m j * ‖q i - q j‖ ^ (-a)) +
        (if i = j then M * m i ^ 2 else 0)))]
    simp only [Finset.sum_add_distrib]
    refine add_le_add hen ?_
    have : ∑ i ∈ T, ∑ j ∈ T, (if i = j then M * m i ^ 2 else 0) = M * ∑ i ∈ T, m i ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi => by rw [Finset.sum_ite_eq, ite_eq_left hi]
    rw [this]
    calc M * ∑ i ∈ T, m i ^ 2 ≤ M * (1 / M) :=
          mul_le_mul_of_nonneg_left (hsq.trans (min_le_right _ _)) hM0.le
      _ = 1 := by field_simp
  have e3 : c ^ 2 ≤ ε₀ * (L + 1) := by
    refine (pow_le_pow_left₀ hc.le hmass 2).trans ?_
    rw [e1]
    refine cs.trans (mul_le_mul hsum e2 (Finset.sum_nonneg fun k _ =>
      mul_nonneg (Real.rpow_nonneg (hd0 k).le _) (sq_nonneg _)) hε0.le)
  have e4 : ε₀ * (L + 1) = c ^ 2 / 4 := by rw [hε]; field_simp
  have : 0 < c ^ 2 := by positivity
  linarith

end IGBlueprint.Lib.ExtMillerWu
