import IGBlueprint.Lib.N19_4FinBand

/-!
# Node 71.6: exchange of shores at twelve

At `K = 12` the critical weight is `K/2 - 4 = 2`, so the word `(0; 2)` is in the band of 19.3 and is its own complement.
Hence 19.3 in the chart `id` is the first clause. The law of an adjacent chord determines its weights if they are not negative
(`N19_4Fin.adj_inj`), which is the second clause. Neither 71.1 nor 44.1 to 44.3 is used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set

namespace IGBlueprint.Lib.N71_6Fin

open IGBlueprint IGBlueprint.Lib

theorem crit_twelve : crit 12 = 2 := by norm_num [crit]

/-- The word `(0; 2)` is its own complement at twelve. -/
theorem compl_self : (Word.adjacent 0 2).complement 12 = Word.adjacent 0 2 := by
  rw [N19_4Fin.compl_adj, crit_twelve, sub_self, sub_zero]

theorem cum_eq (s : Side) {x : ℝ} (hx : 0 ≤ x) : (Word.adjacent 0 2).cum s x = s.select 0 2 := by
  cases s
  · exact N7_1.cum_adj_left _ _ hx
  · exact N7_1.cum_adj_right _ _ hx

theorem filling_twelve : (Word.adjacent 0 2).filling 12 := by
  refine ⟨N7_1.legal_adj (by norm_num) (by norm_num), fun s x hx => ?_⟩
  rw [cum_eq s hx, crit_twelve]
  cases s <;> norm_num [Side.select]

theorem nonneg_twelve : (Word.adjacent 0 2).nonneg := fun s x hx => by
  rw [cum_eq s hx]
  cases s <;> norm_num [Side.select]

/-- **The reversal keeps the weights** `(0; 2)`. -/
theorem reversal : backwards (chordal 12 (.adjacent 0 2)) = inChart exchange (chordal 12 (.adjacent 0 2)) := by
  have h := N19_3Fin.n19_3 12 (by norm_num) _ filling_twelve nonneg_twelve half (pt 0) pole id N17_2Close.stripChart_id
  rwa [compl_self, show chordIn id 12 (Word.adjacent 0 2) = chordal 12 (.adjacent 0 2) from N1_1.inChart_id _,
    Function.id_comp] at h

/-- **Node 71.6.** -/
theorem n71_6 :
    backwards (chordal 12 (.adjacent 0 2)) = inChart exchange (chordal 12 (.adjacent 0 2)) ∧
    chordal 12 (.adjacent 0 2) ≠ chordal 12 (.adjacent 2 0) :=
  ⟨reversal, fun h => two_ne_zero
    (N19_4Fin.adj_inj (by norm_num) le_rfl zero_le_two zero_le_two le_rfl h).2⟩

end IGBlueprint.Lib.N71_6Fin
