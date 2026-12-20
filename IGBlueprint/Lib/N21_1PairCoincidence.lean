import IGBlueprint.Lib.N21_1PairForcedCompare

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N21_1Pair

/-- For any two labelled forces supplied with the same driver, the
absolute difference of their lifted gaps cannot increase, including
admissible contacts. The forces may come from different solutions. -/
theorem radial_force_distance {q μ : ℝ} {a a' : CircleWord} {R S : Radial} {B B' : Angle}
    (hR : R.solves q μ a B) (hS : S.solves q μ a' B')
    {T : ℝ≥0} (hRT : (T:ℝ≥0∞) ≤ R.life) (hST : (T:ℝ≥0∞) ≤ S.life)
    (hW : ∀ t ≤ T, R.W t = S.W t) (i : a.Idx) (j : a'.Idx) :
    ∀ t ≤ T, |R.gap a i t-S.gap a' j t| ≤ |a.gap i-a'.gap j+(a.w-a'.w)| := by
  have hRc : Continuous (R.gap a i) := ((hR.1.2.1 _).add continuous_const).sub hR.1.1
  have hSc : Continuous (S.gap a' j) := ((hS.1.2.1 _).add continuous_const).sub hS.1.1
  have hnR := ((hR.2 T hRT).2.2.1 i).1
  have hnS := ((hS.2 T hST).2.2.1 j).1
  have heR (t : ℝ≥0) (ht : t ≤ T) : R.gap a i t = (a.v i+a.offset i)+(-R.W t)+
      1 * cotInt (R.gap a i) t + ∫ u in (0:ℝ)..t, (0:ℝ) := by
    have h := ((hR.2 t ((ENNReal.coe_le_coe.2 ht).trans hRT)).2.2.1 i).2
    simp only [Radial.gap,one_mul,intervalIntegral.integral_zero,add_zero]
    rw [h]
    ring
  have heS (t : ℝ≥0) (ht : t ≤ T) : S.gap a' j t = (a'.v j+a'.offset j)+(-R.W t)+
      1 * cotInt (S.gap a' j) t + ∫ u in (0:ℝ)..t, (0:ℝ) := by
    have h := ((hS.2 t ((ENNReal.coe_le_coe.2 ht).trans hST)).2.2.1 j).2
    simp only [Radial.gap,one_mul,intervalIntegral.integral_zero,add_zero]
    rw [h,← hW t ht]
    ring
  have h := forced_gap_comparison (p := 1) (B := fun t => -R.W t)
    (A₁ := fun _ => 0) (A₂ := fun _ => 0) zero_le_one hRc hSc continuous_const continuous_const hnR hnS heR heS
  intro t ht
  have he : a.v i+a.offset i-(a'.v j+a'.offset j) = a.gap i-a'.gap j+(a.w-a'.w) := by
    unfold CircleWord.gap; ring
  simpa only [sub_self,abs_zero,intervalIntegral.integral_zero,add_zero,he] using h t ht

/-- Labels initially at the same cut gap remain at the same cut gap
throughout the entire lifetime, even if their weights differ. -/
theorem radial_same_gap_persist {q μ : ℝ} {a : CircleWord} {R : Radial} {B : Angle}
    (hR : R.solves q μ a B) {i j : a.Idx} (hij : a.gap i = a.gap j)
    (t : ℝ≥0) (ht : (t:ℝ≥0∞) ≤ R.life) : R.gap a i t = R.gap a j t := by
  have h := radial_force_distance hR hR ht ht (fun _ _ => rfl) i j t le_rfl
  simp only [hij,sub_self,add_zero,abs_zero] at h
  exact sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h (abs_nonneg _)))

/-- All labelled raw angles of solutions of the same frozen word agree
whenever the drivers agree up through the common observation time. -/
theorem radial_force_eq_of_driver_eq {q μ : ℝ} {a : CircleWord} {R S : Radial} {B B' : Angle}
    (hR : R.solves q μ a B) (hS : S.solves q μ a B')
    {T : ℝ≥0} (hRT : (T:ℝ≥0∞) ≤ R.life) (hST : (T:ℝ≥0∞) ≤ S.life)
    (hW : ∀ t ≤ T, R.W t = S.W t) : ∀ t ≤ T, ∀ i, R.V i t = S.V i t := by
  intro t ht i
  by_cases hi : i < a.data.length
  · let j : a.Idx := ⟨i,hi⟩
    have h := radial_force_distance hR hS hRT hST hW j j t ht
    simp only [sub_self,add_zero,abs_zero] at h
    have hj := sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h (abs_nonneg _)))
    unfold Radial.gap at hj
    change R.V i t + a.offset j - R.W t = S.V i t + a.offset j - S.W t at hj
    rw [hW t ht] at hj
    linarith
  · rw [hR.1.2.2.1 i (not_lt.1 hi),hS.1.2.2.1 i (not_lt.1 hi)]

end IGBlueprint.Lib.N21_1Pair
