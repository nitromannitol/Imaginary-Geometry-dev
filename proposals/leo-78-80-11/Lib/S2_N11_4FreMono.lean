import IGBlueprint.Lib.S2_N11_4FreDefs

/-!
# Node 11.4: the clauses of the model are monotone in their constants

`N` and `B` may grow and `δ` may shrink, so the constants of the parts can be chosen one after the other.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Complex

namespace IGBlueprint
namespace Lib.N11_4Fre

open IGBlueprint.Lib.N11_4 IGBlueprint.Lib.N11_4R IGBlueprint.Lib.N11_4F

theorem clearW_anti {g : Gate} {d : ChordData} {δ δ' : ℝ} (h : clearW g d δ) (hd : δ' ≤ δ) : clearW g d δ' := by
  obtain ⟨h1, h2, h3, h4, a, ha, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, a, ⟨(min_le_min_right 1 hd).trans ha.1, ha.2⟩, h5, hd.trans h6⟩

theorem validW_anti {n : ℕ} {P : Partition n} {N : ℕ} {B δ δ' : ℝ} (h : Partition.validW P N B δ)
    (hd : δ' ≤ δ) : Partition.validW P N B δ' :=
  ⟨h.1, h.2.1, fun i => clearW_anti (h.2.2.1 i) hd, h.2.2.2⟩

theorem comparison_anti {n : ℕ} {C : Comparison n} {N : ℕ} {B δ δ' : ℝ} (h : Comparison.validW C N B δ)
    (hd : δ' ≤ δ) : Comparison.validW C N B δ' :=
  ⟨h.1, h.2.1, h.2.2.1, fun t => validW_anti (h.2.2.2.1 t) hd, h.2.2.2.2⟩

theorem room_anti {T : Tube} {d : ChordData} {r : Side → ℝ} {δ δ' : ℝ} (h : T.room d r δ) (hd : δ' ≤ δ) :
    T.room d r δ' := by
  obtain ⟨b, hb, h1, c, a, hc, ha, h2⟩ := h
  refine ⟨b, hb, fun s x hx => ⟨fun h => (h1 s x hx).1 (h.trans_le (mul_le_mul_of_nonneg_right hd hb.le)),
    fun h => (h1 s x hx).2 (h.trans_le (mul_le_mul_of_nonneg_right hd hx))⟩, c, a, hc, ha,
    fun i hi z hz => (h2 i hi z hz).mono_left ?_⟩
  exact inter_subset_inter_left _ fun y hy => lt_of_lt_of_le hy hd

theorem beyond_anti {T : Tube} {d : ChordData} {r : Side → ℝ} {δ δ' : ℝ} {c : Curve} (h : T.beyond d r δ c)
    (hd : δ' ≤ δ) : T.beyond d r δ' c := fun a t ha hc => room_anti (h a t ha hc) hd

/-- Every word is bounded. -/
theorem exists_bounded (d : ChordData) : ∃ (N : ℕ) (B : ℝ), 0 < B ∧ d.bounded N B := by
  have key : ∀ s, ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 0 ≤ r → |d.w.cum s r| ≤ B := by
    intro s
    refine ⟨∑ i : Fin (d.w.atSide s).length, |((d.w.atSide s).get i).2| + 1, ?_, fun r _ => ?_⟩
    · have : 0 ≤ ∑ i : Fin (d.w.atSide s).length, |((d.w.atSide s).get i).2| :=
        Finset.sum_nonneg fun i _ => abs_nonneg _
      linarith
    · unfold Word.cum
      refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans (le_add_of_nonneg_right zero_le_one)
      split_ifs
      · exact le_rfl
      · rw [abs_zero]; exact abs_nonneg _
  obtain ⟨Bl, hl, hl'⟩ := key .left
  obtain ⟨Br, hr, hr'⟩ := key .right
  refine ⟨max (d.w.atSide .left).length (d.w.atSide .right).length, max Bl Br, lt_max_of_lt_left hl, fun s => ?_⟩
  cases s
  · exact ⟨le_max_left _ _, fun r h => (hl' r h).trans (le_max_left _ _)⟩
  · exact ⟨le_max_right _ _, fun r h => (hr' r h).trans (le_max_right _ _)⟩

end Lib.N11_4Fre
end IGBlueprint
