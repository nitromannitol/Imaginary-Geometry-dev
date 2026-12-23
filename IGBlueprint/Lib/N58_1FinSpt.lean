import IGBlueprint.Lib.N58_1FinCut
import IGBlueprint.Lib.N58_1FinDefs

/-!
# Node 58.1, `MissStep`: the places of the marks in the window

`spot`: the place of a mark is increasing in its gap on each side of the pole. `avoids_last`, `avoids_front`: the outermost mark is missed.
`target_spot`: the place of a mark is the image of its circle point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N58_1Fin

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.RadialChordalSplit

theorem cot_lt {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < π) : Real.cot b < Real.cot a := by
  have h1 := Real.sin_pos_of_pos_of_lt_pi ha (hab.trans hb)
  have h2 := Real.sin_pos_of_pos_of_lt_pi (ha.trans hab) hb
  have h3 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 hab) (by linarith)
  rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, div_lt_div_iff₀ h2 h1]
  rw [Real.sin_sub] at h3
  linarith

theorem cot_pi (x : ℝ) : Real.cot (x + π) = Real.cot x := by
  have := RadialChordal.cot_add_int_mul_pi x 1
  rwa [Int.cast_one, one_mul] at this

variable {ε y g g' : ℝ}

/-- Below the pole the place is increasing. -/
theorem spot_lt_low (h : g < g') (h1 : g' < y) (hπ : y - g < 2 * π) : spot ε y g < spot ε y g' := by
  unfold spot
  have := cot_lt (a := (y - g') / 2) (b := (y - g) / 2) (by linarith) (by linarith) (by linarith)
  linarith

/-- Above the pole the place is increasing. -/
theorem spot_lt_high (hy : 0 < y) (h0 : y < g) (h : g < g') (h1 : g' ≤ 2 * π) : spot ε y g < spot ε y g' := by
  unfold spot
  have := cot_lt (a := (y - g') / 2 + π) (b := (y - g) / 2 + π) (by linarith) (by linarith) (by linarith)
  rw [cot_pi, cot_pi] at this
  linarith

theorem spot_zero (hε : 0 < ε) (hy : y ∈ Icc (4 * ε) (2 * π - 4 * ε)) : spot ε y 0 = 0 := by
  unfold spot
  rw [GapPath.gDrift_of_mem ⟨by linarith [hy.1], by linarith [hy.2]⟩]
  simp

theorem spot_full (hε : 0 < ε) (hy : y ∈ Icc (4 * ε) (2 * π - 4 * ε)) : spot ε y (2 * π) = 0 := by
  rw [← spot_zero hε hy]
  unfold spot
  rw [← cot_pi, show (y - 2 * π) / 2 + π = (y - 0) / 2 by ring]

section Word

variable {a : CircleWord} {q : ℝ} (ha : a.ordered) (hε : 0 < ε) (hy : y ∈ Icc (4 * ε) (2 * π - 4 * ε))
include ha hε hy

theorem mR_lt (i j : Fin (lowS a.gap y).card) :
    mR a ε y i < mR a ε y j ↔ a.gap (eR a.gap y i) < a.gap (eR a.gap y j) := by
  have hi := eR_mem (g0 := a.gap) (y := y) i
  have hj := eR_mem (g0 := a.gap) (y := y) j
  have key : ∀ i j : Fin (lowS a.gap y).card, a.gap (eR a.gap y i) < a.gap (eR a.gap y j) → mR a ε y i < mR a ε y j := fun i j h =>
    spot_lt_low h (eR_mem (g0 := a.gap) (y := y) j) (by linarith [hy.2, (ha.2 (eR a.gap y i)).1])
  refine ⟨fun h => ?_, key i j⟩
  by_contra h1
  rcases (not_lt.1 h1).lt_or_eq with h2 | h2
  · exact lt_asymm h (key j i h2)
  · unfold mR at h; rw [h2] at h; exact lt_irrefl _ h

theorem mL_lt (i j : Fin (highS a.gap y).card) :
    mL a ε y i < mL a ε y j ↔ a.gap (eL a.gap y i) < a.gap (eL a.gap y j) := by
  have key : ∀ i j : Fin (highS a.gap y).card, a.gap (eL a.gap y i) < a.gap (eL a.gap y j) → mL a ε y i < mL a ε y j := fun i j h =>
    spot_lt_high (by linarith [hy.1]) (eL_mem (g0 := a.gap) (y := y) i) h (ha.2 _).2
  refine ⟨fun h => ?_, key i j⟩
  by_contra h1
  rcases (not_lt.1 h1).lt_or_eq with h2 | h2
  · exact lt_asymm h (key j i h2)
  · unfold mL at h; rw [h2] at h; exact lt_irrefl _ h

/-- **The last mark is missed.** -/
theorem avoids_last (hq : 0 < q) {m : a.Idx} (hm : Last q a m) (hmy : a.gap m < y)
    (hO : IsOrderedForceWord (mL a ε y) (mR a ε y)) :
    Avoids q (mL a ε y) (mR a ε y) (fun i => a.ρ (eL a.gap y i)) (fun i => a.ρ (eR a.gap y i)) ((spot ε y (a.gap m) : ℝ) : ℂ) := by
  obtain ⟨m', rfl⟩ := mem_range_eR (g0 := a.gap) hmy
  obtain ⟨i, hi⟩ := hm.cov
  obtain ⟨i', rfl⟩ := mem_range_eR (g0 := a.gap) (hi.trans hmy)
  have e1 : ∀ f : a.Idx → ℝ, (∀ i, y ≤ a.gap i → f i = 0) → ∑ i, f (eR a.gap y i) = ∑ i, f i := fun f hf => by
    rw [sum_eR]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ h => hf i ?_
    by_contra h'
    exact h (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 h'⟩)
  refine avoids_right hq hO ?_ ?_ ⟨i', (mR_lt ha hε hy _ _).2 hi⟩ ?_
  · rw [← spot_zero hε hy]
    exact spot_lt_low hm.pos hmy (by linarith [hy.2])
  · refine hm.tot.trans_eq ?_
    rw [Finset.sum_filter, ← e1 _ fun i hi => ite_eq_right (not_le.2 (hmy.trans_le hi))]
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    rw [← not_lt, ← not_lt]
    exact not_congr (mR_lt ha hε hy _ _).symm
  · refine hm.low.trans_eq ?_
    rw [Finset.sum_filter, ← e1 _ fun i hi => ite_eq_right (not_lt.2 (hmy.le.trans hi))]
    exact Finset.sum_congr rfl fun i _ => if_congr (mR_lt ha hε hy _ _).symm rfl rfl

/-- **The first mark is missed on the other side.** -/
theorem avoids_front (hq : 0 < q) {m : a.Idx} (hm : Front q a m) (hmy : y < a.gap m)
    (hO : IsOrderedForceWord (mL a ε y) (mR a ε y)) :
    Avoids q (mL a ε y) (mR a ε y) (fun i => a.ρ (eL a.gap y i)) (fun i => a.ρ (eR a.gap y i)) ((spot ε y (a.gap m) : ℝ) : ℂ) := by
  obtain ⟨m', rfl⟩ := mem_range_eL (g0 := a.gap) hmy
  obtain ⟨i, hi⟩ := hm.cov
  obtain ⟨i', rfl⟩ := mem_range_eL (g0 := a.gap) (hmy.trans hi)
  have e1 : ∀ f : a.Idx → ℝ, (∀ i, a.gap i ≤ y → f i = 0) → ∑ i, f (eL a.gap y i) = ∑ i, f i := fun f hf => by
    rw [sum_eL]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ h => hf i ?_
    by_contra h'
    exact h (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_le.1 h'⟩)
  refine avoids_left hq hO ?_ ?_ ⟨i', (mL_lt ha hε hy _ _).2 hi⟩ ?_
  · rw [← spot_full hε hy]
    exact spot_lt_high (by linarith [hy.1]) hmy hm.pos le_rfl
  · refine hm.tot.trans_eq ?_
    rw [Finset.sum_filter, ← e1 _ fun i hi => ite_eq_right (not_le.2 (hi.trans_lt hmy))]
    refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
    rw [← not_lt, ← not_lt]
    exact not_congr (mL_lt ha hε hy _ _).symm
  · refine hm.low.trans_eq ?_
    rw [Finset.sum_filter, ← e1 _ fun i hi => ite_eq_right (not_lt.2 (hi.trans hmy.le))]
    exact Finset.sum_congr rfl fun i _ => if_congr (mL_lt ha hε hy _ _).symm rfl rfl

end Word

end IGBlueprint.Lib.N58_1Fin
