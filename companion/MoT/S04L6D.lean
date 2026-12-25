import MoT.S04L6B
import MoT.S03A5B

/-!
# 4.L6, part D: from summable moments of the bands to finite mass
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S04L6

open MoT.Anc MoT.S03F1 MoT.S03F3 MoT.S03S2

variable {γ α : ℝ}

/-! ## Finiteness -/

/-- A small order for which the exponents are negative. -/
theorem small_order {lam d w m : ℝ} (hl : 0 < lam) (hd : 0 < d) (hw : 0 ≤ w) (hm : 0 < m) :
    ∃ p : ℝ, 0 < p ∧ p < m ∧ -(p * lam * d) + p ^ 2 * w < 0 := by
  have hq : 0 < lam * d / (w + 1) := by positivity
  refine ⟨min (m / 2) (lam * d / (w + 1)), lt_min (by positivity) hq, (min_le_left _ _).trans_lt (by linarith), ?_⟩
  set p := min (m / 2) (lam * d / (w + 1))
  have h0 : 0 < p := lt_min (by positivity) hq
  have h1 : p * (w + 1) ≤ lam * d := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  nlinarith

/-- Summable moments of the bands near `0` and finite moments of the others make the mass of every ball finite. -/
theorem ae_finite {E H : Type} [NormedAddCommGroup E] [MeasurableSpace E] [MeasurableSpace H] {P : Measure H} {M : H → Measure E}
    {B : ℝ → Set E} (hM : ∀ x, Measurable fun h => M h (B x)) {p C θ : ℝ} (hp : 0 < p) (hp' : p ≤ 1) (hθ : θ < 0) (hC : 0 ≤ C)
    (h1 : ∀ j : ℕ, ∫⁻ h, M h (B (-(j + 1))) ^ p ∂P ≤ ENNReal.ofReal (C * Real.exp (θ * j)))
    (h2 : ∀ j : ℕ, ∫⁻ h, M h (B j) ^ p ∂P < ⊤) :
    ∀ᵐ h ∂P, ∀ S : Set E, ∀ N : ℕ, S ⊆ (⋃ j : ℕ, B (-(j + 1))) ∪ ⋃ j ∈ Finset.range N, B j → M h S < ⊤ := by
  have a1 : ∀ᵐ h ∂P, ∑' j : ℕ, M h (B (-(j + 1))) ^ p < ⊤ := by
    refine ae_lt_top (Measurable.tsum fun j => (hM _).pow_const p) ?_
    rw [lintegral_tsum fun j => ((hM _).pow_const p).aemeasurable]
    refine ((ENNReal.tsum_le_tsum h1).trans_lt ?_).ne
    have hs : Summable fun j : ℕ => C * Real.exp (θ * j) := by
      refine Summable.mul_left _ ?_
      have := summable_geometric_of_lt_one (Real.exp_pos θ).le (Real.exp_lt_one_iff.2 hθ)
      refine this.congr fun j => ?_
      rw [← Real.exp_nat_mul, mul_comm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs]
    exact ENNReal.ofReal_lt_top
  have a2 : ∀ᵐ h ∂P, ∀ j : ℕ, M h (B j) ^ p < ⊤ := ae_all_iff.2 fun j => ae_lt_top ((hM _).pow_const p) (h2 j).ne
  filter_upwards [a1, a2] with h b1 b2 S N hS
  have c1 : ∑' j : ℕ, M h (B (-(j + 1))) < ⊤ := by
    have := (S03A5.tsum_rpow_le hp hp' fun j : ℕ => M h (B (-(j + 1)))).trans_lt b1
    exact (ENNReal.rpow_lt_top_iff_of_pos hp).1 this
  refine (measure_mono hS).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨(measure_iUnion_le _).trans_lt c1, ?_⟩))
  refine (measure_biUnion_finset_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun j _ => ?_)
  exact (ENNReal.rpow_lt_top_iff_of_pos hp).1 (b2 j)

/-- Every point off `0` lies in a band. -/
theorem cover {E : Type} [NormedAddCommGroup E] (R : ℝ) : ∃ N : ℕ, ∀ z : E, z ≠ 0 → ‖z‖ < R →
    (∃ j : ℕ, z ∈ bnd E (-(j + 1))) ∨ ∃ j ∈ Finset.range N, z ∈ bnd E (j : ℕ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt R
  refine ⟨N, fun z hz hzR => ?_⟩
  have h0 := norm_pos_iff.2 hz
  have key : ∀ x : ℝ, x ≤ Real.log ‖z‖ → Real.log ‖z‖ ≤ x + 1 → z ∈ bnd E x := fun x a b =>
    ⟨(Real.le_log_iff_exp_le h0).1 a, (Real.log_le_iff_le_exp h0).1 b⟩
  have l1 := Int.floor_le (Real.log ‖z‖)
  have l2 := (Int.lt_floor_add_one (Real.log ‖z‖)).le
  rcases lt_or_ge ⌊Real.log ‖z‖⌋ 0 with h | h
  · obtain ⟨j, hj⟩ := Int.eq_negSucc_of_lt_zero h
    refine Or.inl ⟨j, ?_⟩
    rw [hj] at l1 l2
    rw [Int.cast_negSucc] at l1 l2
    push_cast at l1 l2
    exact key _ (by linarith) (by linarith)
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h
    rw [hj] at l1 l2
    refine Or.inr ⟨j, Finset.mem_range.2 ?_, key _ (by exact_mod_cast l1) (by exact_mod_cast l2)⟩
    have h3 : Real.log ‖z‖ < N := by
      have := Real.log_le_sub_one_of_pos h0
      linarith
    have h4 : ((j : ℤ) : ℝ) < N := l1.trans_lt h3
    exact_mod_cast h4

end MoT.S04L6
