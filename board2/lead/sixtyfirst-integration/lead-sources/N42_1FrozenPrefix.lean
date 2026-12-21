import IGBlueprint.Lib.N2_3Stage

/-! The continuous frozen paths through a deterministic observation time
are Borel readings of the killed paths, including a positive finite
lifetime at or before the observation time. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1FrozenPrefix

/-- A positive-lifetime continuous frozen path retains its exact closed
prefix through the standard killed-coordinate reconstruction. -/
theorem closed_prefix_read {L : ℝ≥0∞} (hL : 0 < L) {f : ℝ≥0 → ℝ}
    (hf : Continuous f) (hfr : ∀ s : ℝ≥0, L ≤ (s:ℝ≥0∞) → f s = f L.toNNReal)
    (t : ℝ≥0) :
    StageLaw.frzPath 0 (if L ≤ (t:ℝ≥0∞) then L else ⊤)
      (fun s => if ((min s t : ℝ≥0):ℝ≥0∞) < L then f (min s t) else 0) =
      f ∘ min t := by
  by_cases h : L ≤ (t:ℝ≥0∞)
  · rw [if_pos h]
    have hne : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top h
    have hlt : L.toNNReal ≤ t := by
      exact_mod_cast (show (L.toNNReal:ℝ≥0∞) ≤ (t:ℝ≥0∞) from (ENNReal.coe_toNNReal hne).trans_le h)
    apply N2_3.frzPath_of_frozen (hf.comp (continuous_const.min continuous_id))
    · intro s hs
      have hs' : L ≤ ((min t s:ℝ≥0):ℝ≥0∞) := by
        rw [ENNReal.coe_min]
        exact le_min h hs
      change f (min t s) = f (min t L.toNNReal)
      rw [hfr _ hs',min_eq_right hlt]
    · exact fun h0 => (hL.ne' h0).elim
    · intro s hs
      have hs' : s ≤ t := by exact_mod_cast hs.le.trans h
      simp [min_eq_left hs',min_eq_right hs',hs]
  · rw [if_neg h]
    have ht : (t:ℝ≥0∞) < L := not_le.1 h
    apply N2_3.frzPath_of_frozen (hf.comp (continuous_const.min continuous_id))
    · intro s hs
      exact (ENNReal.not_top_le_coe hs).elim
    · simp
    · intro s hs
      have hs' : ((min s t : ℝ≥0):ℝ≥0∞) < L :=
        (ENNReal.coe_le_coe.2 (min_le_right _ _)).trans_lt ht
      rw [if_pos hs']
      change f (min s t) = f (min t s)
      rw [min_comm]

end IGBlueprint.Lib.N42_1FrozenPrefix

#print axioms IGBlueprint.Lib.N42_1FrozenPrefix.closed_prefix_read
