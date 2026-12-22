import IGBlueprint.Lib.N25_1FinCount
import IGBlueprint.Lib.N25_1FinBridge

/-!
# Node 25.1: the residual field of the germ

`res F A φ n` is the part of the pairing with `φ` carried by the complement of the `n`-th grid
neighbourhood of the wall. Its limit `N φ` is conditionally centred Gaussian given the germ, with
the Green variance of the unseen set, and is linear in `φ` (`exists_residual`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace Bornology
open scoped Real ENNReal

namespace IGBlueprint.Lib.N25_1Fin

open LQGMetric N22_1Fin

section Abstract

variable {Ω : Type} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem exists_summable_subseq' [IsFiniteMeasure P] {v : ℕ → Ω → ℝ}
    (hm : ∀ n, AEMeasurable (v n) P)
    (h : ∀ᵐ x ∂P, Tendsto (fun n => v n x) atTop (𝓝 0)) : ∃ k : ℕ → ℕ, StrictMono k ∧
      ∀ᵐ x ∂P, ∑' j, ENNReal.ofReal ((2 ^ j) ^ 2 * v (k j) x) < ⊤ := by
  have h1 := tendstoInMeasure_of_tendsto_ae (f := v) (g := fun _ => (0 : ℝ))
    (fun n => (hm n).aestronglyMeasurable) h
  have h2 : ∀ j : ℕ, ∀ᶠ n in atTop, P {x | (1 / 8 : ℝ) ^ j ≤ |v n x|} ≤ (1 / 2 : ℝ≥0∞) ^ j := by
    intro j
    have h3 := h1 (ENNReal.ofReal ((1 / 8 : ℝ) ^ j)) (by positivity)
    have h4 := h3.eventually (Iic_mem_nhds (show (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) ^ j by
      exact ENNReal.pow_pos (by simp) j))
    filter_upwards [h4] with n hn
    refine le_trans (measure_mono fun x hx => ?_) hn
    show ENNReal.ofReal _ ≤ edist (v n x) 0
    rw [edist_dist, Real.dist_eq, sub_zero]
    exact ENNReal.ofReal_le_ofReal hx
  obtain ⟨k, hk, hkP⟩ := extraction_forall_of_eventually h2
  refine ⟨k, hk, ?_⟩
  have hs : ∑' j : ℕ, (1 / 2 : ℝ≥0∞) ^ j ≠ ⊤ := by
    rw [ENNReal.tsum_geometric]; simp
  have hBC := ae_eventually_notMem (ne_top_of_le_ne_top hs (ENNReal.tsum_le_tsum hkP))
  filter_upwards [hBC] with x hx
  have hsm : Summable fun j => max ((2 ^ j) ^ 2 * v (k j) x) 0 := by
    refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
    filter_upwards [hx] with j hj
    have h3 : |v (k j) x| < (1 / 8 : ℝ) ^ j := not_le.1 hj
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    refine max_le ?_ (by positivity)
    have h4 : ((2 : ℝ) ^ j) ^ 2 * (1 / 8 : ℝ) ^ j = (1 / 2 : ℝ) ^ j := by
      rw [← pow_mul, mul_comm j 2, pow_mul, ← mul_pow]; norm_num
    rw [← h4]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans h3.le) (by positivity)
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) hsm.tsum_ofReal_lt_top
  exact ENNReal.ofReal_le_ofReal (le_max_left _ _)

/-- **The limit of a sequence with conditionally Gaussian increments.** -/
theorem CG.exists_limit (hG : G ≤ mΩ) {Y w : ℕ → Ω → ℝ} {g : Ω → ℝ} (hY : ∀ n, CG P G (Y n) (w n))
    (hd : ∀ n m, n ≤ m → CG P G (fun x => Y m x - Y n x) fun x => w m x - w n x)
    (hw : ∀ᵐ x ∂P, Tendsto (fun n => w n x) atTop (𝓝 (g x)))
    (hmono : ∀ᵐ x ∂P, Monotone fun n => w n x) :
    ∃ N : Ω → ℝ, CG P G N g ∧ ∀ n, CG P G (fun x => N x - Y n x) fun x => g x - w n x := by
  have hwm : ∀ n, AEMeasurable (w n) P := fun n => (hY n).vm' hG
  have hgm : AEMeasurable g P := aemeasurable_of_tendsto_metrizable_ae _ hwm hw
  obtain ⟨k, hk, hs⟩ := exists_summable_subseq' (P := P) (v := fun n x => g x - w n x)
    (fun n => hgm.sub (hwm n)) (hw.mono fun x hx => by
      simpa using (tendsto_const_nhds (x := g x)).sub hx)
  have h1 : ∀ j, CG P G (fun x => 2 ^ j * (Y (k (j + 1)) x - Y (k j) x)) fun x =>
      (2 ^ j) ^ 2 * (w (k (j + 1)) x - w (k j) x) := fun j =>
    (hd _ _ (hk.monotone j.le_succ)).smul (2 ^ j)
  have h2 := CG.tendsto_zero hG h1 (by
    filter_upwards [hs, hw, hmono] with x hx hwx hmx
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal ?_) hx
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right (hmx.ge_of_tendsto hwx _) _) (by positivity))
  let N : Ω → ℝ := fun x => limUnder atTop fun j => Y (k j) x
  have hN : ∀ᵐ x ∂P, Tendsto (fun j => Y (k j) x) atTop (𝓝 (N x)) := by
    filter_upwards [h2] with x hx
    have h3 : Summable fun j => Y (k (j + 1)) x - Y (k j) x := by
      refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
      filter_upwards [hx.eventually (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with j hj
      have h4 : |2 ^ j * (Y (k (j + 1)) x - Y (k j) x)| < 1 := by
        have := mem_ball_zero_iff.1 hj; rwa [Real.norm_eq_abs] at this
      have h5 : (0 : ℝ) < 2 ^ j := by positivity
      rw [abs_mul, abs_of_pos h5] at h4
      rw [Real.norm_eq_abs, one_div, inv_pow, inv_eq_one_div, le_div_iff₀ h5, mul_comm]
      exact h4.le
    have h6 := h3.hasSum.tendsto_sum_nat
    simp only [Finset.sum_range_sub (fun j => Y (k j) x)] at h6
    have h7 : Tendsto (fun j => Y (k j) x) atTop
        (𝓝 ((∑' j, (Y (k (j + 1)) x - Y (k j) x)) + Y (k 0) x)) :=
      (h6.add_const (Y (k 0) x)).congr fun j => by ring
    exact tendsto_nhds_limUnder ⟨_, h7⟩
  refine ⟨N, CG.lim hG (fun j => hY (k j)) hN (hw.mono fun x hx => hx.comp hk.tendsto_atTop),
    fun n => ?_⟩
  have hkn : ∀ j, n ≤ k (j + n) := fun j => (Nat.le_add_left n j).trans hk.le_apply
  refine CG.lim hG (fun j => hd n (k (j + n)) (hkn j)) ?_ ?_
  · filter_upwards [hN] with x hx
    exact ((tendsto_add_atTop_iff_nat n).2 hx).sub_const _
  · filter_upwards [hw] with x hx
    exact ((tendsto_add_atTop_iff_nat n).2 (hx.comp hk.tendsto_atTop)).sub_const _

/-- Finitely many conditionally Gaussian sequences with vanishing variances tend to zero along a
common subsequence. -/
theorem CG.common (hG : G ≤ mΩ) {ι : Type} [Fintype ι] {R t : ι → ℕ → Ω → ℝ}
    (h : ∀ i n, CG P G (R i n) (t i n)) (ht : ∀ i, ∀ᵐ x ∂P, Tendsto (fun n => t i n x) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ x ∂P, ∀ i, Tendsto (fun j => R i (k j) x) atTop (𝓝 0) := by
  obtain ⟨k, hk, hs⟩ := exists_summable_subseq (P := P) (v := fun n x => ∑ i, t i n x)
    (fun n => Finset.aemeasurable_fun_sum _ fun i _ => (h i n).vm' hG) (by
      filter_upwards [ae_all_iff.2 ht] with x hx
      simpa using tendsto_finsetSum Finset.univ fun i _ => hx i)
  refine ⟨k, hk, ae_all_iff.2 fun i => CG.tendsto_zero hG (fun j => h i (k j)) ?_⟩
  have h0 : ∀ᵐ x ∂P, ∀ i n, 0 ≤ t i n x := ae_all_iff.2 fun i => ae_all_iff.2 fun n => (h i n).nn
  filter_upwards [hs, h0] with x hx h0x
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ENNReal.ofReal_le_ofReal ?_) hx
  exact Finset.single_le_sum (f := fun i => t i (k j) x) (fun i _ => h0x i _) (Finset.mem_univ i)

end Abstract

end IGBlueprint.Lib.N25_1Fin
