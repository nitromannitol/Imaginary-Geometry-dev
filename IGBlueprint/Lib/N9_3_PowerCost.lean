import IGBlueprint.Bands
import IGBlueprint.Lib.N9_2
import IGBlueprint.Lib.N10_1Tail
import IGBlueprint.Lib.N10_1MarkedTail
import IGBlueprint.Lib.N10_2Ext
import IGBlueprint.Lib.N5_4Mirror
import IGBlueprint.Lib.N25_1ZeroOnly
import IGBlueprint.Lib.N25_2Dual
import IGBlueprint.Lib.N17_2Chart

/-! 9.3/19. A small cost gives a power. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_3

open IGBlueprint IGBlueprint.Lib

theorem PowerCost {K c : ℝ} (hK : 0 < K) (hc : 0 < c) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧
    ∀ v r P : ℝ, 0 < v → v < r/4 → P ≤ 1 →
    let E := 256 * π / Real.log (r/(2*v))
    (E ≤ 1 → P ≤ K * Real.exp (-c/E)) → P ≤ C * (v/r)^a := by
  have hπ := Real.pi_pos
  set A : ℝ := 256 * π with hA
  have hA0 : 0 < A := by positivity
  set a := c / A with ha
  have ha0 : 0 < a := div_pos hc hA0
  set M := max K (Real.exp c) with hM
  have hM0 : 0 < M := lt_of_lt_of_le hK (le_max_left _ _)
  refine ⟨2^a * M, a, mul_pos (Real.rpow_pos_of_pos two_pos _) hM0, ha0, ?_⟩
  intro v r P hv hvr hP E hE
  have hr : 0 < r := by linarith
  set u := 2*v/r with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u < 1 := by rw [hu, div_lt_one hr]; linarith
  set L := Real.log (r/(2*v)) with hL
  have hLu : L = -Real.log u := by
    rw [hL, hu, ← Real.log_inv, inv_div]
  have hL0 : 0 < L := by
    rw [hLu]; exact neg_pos.2 (Real.log_neg hu0 hu1)
  have hEL : E = A / L := rfl
  have hexp : Real.exp (-c / E) = u^a := by
    rw [Real.rpow_def_of_pos hu0]
    congr 1
    have e : Real.log u = -L := by rw [hLu, neg_neg]
    rw [e, hEL, ha]
    field_simp
  have hua : 0 ≤ u^a := Real.rpow_nonneg hu0.le _
  have key : P ≤ M * u^a := by
    by_cases h : E ≤ 1
    · refine (hE h).trans ?_
      rw [hexp]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) hua
    · rw [not_le, hEL, one_lt_div hL0] at h
      have haL : a * L ≤ c := by
        rw [ha, div_mul_eq_mul_div, div_le_iff₀ hA0]
        exact mul_le_mul_of_nonneg_left h.le hc.le
      have h1 : 1 ≤ Real.exp c * u^a := by
        rw [Real.rpow_def_of_pos hu0, ← Real.exp_add]
        refine Real.one_le_exp ?_
        have e : Real.log u * a = -(a * L) := by rw [hLu]; ring
        rw [e]; linarith
      exact hP.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hua))
  have e : u^a = 2^a * (v/r)^a := by
    rw [← Real.mul_rpow two_pos.le (by positivity), hu, mul_div_assoc]
  rw [e] at key
  calc P ≤ M * (2^a * (v/r)^a) := key
    _ = 2^a * M * (v/r)^a := by ring

end IGBlueprint.Lib.N9_3
