import IGBlueprint.Lib.N6_3Field
import IGBlueprint.Lib.N6_3Init
import IGBlueprint.Lib.N6_3Match
import IGBlueprint.Lib.N7_1All
import IGBlueprint.Lib.N7_1
import IGBlueprint.Profiles
import IGBlueprint.Lib.N7_2Algebra
import IGBlueprint.Lib.N9_1_PositiveBridges
import IGBlueprint.S06

/-!
# Node 9.1: the endpoint k = 4 and the assembly
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N9_1

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N6_3

theorem cum_check_zero (w : Word) (t : Side) : w.check.cum t.opp 0 = w.total t := by
  have e : w.check.atSide t.opp = w.checkSide t := by cases t <;> rfl
  rw [N6_3.cum_eq', e, N7_1K.cum_checkSide w t le_rfl, N7_1H.total_eq w t]
  congr 1
  refine List.map_congr_left fun m _ => ?_
  by_cases hm : m.1 = 0
  · simp [hm]
  · have hpos : 0 < |m.1|⁻¹ := inv_pos.2 (abs_pos.2 hm)
    simp [hm, hpos]

/-- Terminal germ identification for every legal word at `κ = 4`. -/
theorem termIdent_four (w : Word) (hw : w.legal) : TermIdent 4 w := by
  intro G hG
  have hk4 : (0 : ℝ) < 4 := by norm_num
  set G' : Set Curve := N1_1.cmap iso_exchange ⁻¹' G with hG'def
  have hG' : Germ stubSeq G' := germ_preimage_exchange hG
  have hGm : MeasurableSet G := germ_measurable (measurable_stub _) hG
  have hG'm : MeasurableSet G' := germ_measurable (measurable_stub _) hG'
  have hrev_eq : reverseLaw (chordal 4 w) G' = chordal 4 w (Curve.rev ⁻¹' G) := by
    rw [N7_1.reverseLaw_eq]
    unfold inChart
    rw [N1_1.map_eq_cmap' iso_exchange,
      Measure.map_apply (N1_1.measurable_cmap iso_exchange) hG'm,
      Measure.map_apply N17_2Rev.continuous_rev.measurable
        ((N1_1.measurable_cmap iso_exchange) hG'm)]
    congr 1
    ext c
    simp only [mem_preimage, hG'def]
    have hinv : N1_1.cmap iso_exchange (N1_1.cmap iso_exchange c.rev) = c.rev := by
      have h1 : N1_1.cmap iso_exchange (N1_1.cmap iso_exchange c.rev) =
          (c.rev.map exchange).map exchange := by
        rw [← N1_1.map_eq_cmap iso_exchange, ← N1_1.map_eq_cmap iso_exchange]
      rw [h1, N17_2Chart.map_map isCompact_univ isCompact_univ (subset_univ _)
        iso_exchange.continuous.continuousOn (mapsTo_univ _ _)
      iso_exchange.continuous.continuousOn]
      have hcomp : exchange ∘ exchange = id := funext N3_2.exchange_exchange
      rw [hcomp, N1_1.map_id]
    rw [hinv]
  have hwc : w.check.legal := N7_1K.legal_check hw
  have hinit := init_germ_pos hk4 hwc G' hG'
  have hL : w.check.cum .left 0 = w.total .right := by
    simpa [Side.opp] using cum_check_zero w .right
  have hR : w.check.cum .right 0 = w.total .left := by
    simpa [Side.opp] using cum_check_zero w .left
  rw [← hrev_eq, N7_1All.reversal_four w hw, hinit, hL, hR]
  unfold termRef inChart
  rw [N1_1.map_eq_cmap' iso_exchange, Measure.map_apply (N1_1.measurable_cmap iso_exchange) hGm]

/-- End triviality at `κ = 4` for every legal word `w`. -/
theorem endTrivial_four (w : Word) (hw : w.legal) : EndTrivial (chordal 4 w) :=
  (endTrivial_of_hid_pos (by norm_num : (0 : ℝ) < 4) hw termIdent_four).1

/-! ### 4. Main conditional assembly for Node 9.1 -/

/-- **Node 9.1 (`IGBlueprint.n9_1`)**, conditional on exact frozen `IGBlueprint.n6_3` for `0 < k < 4`
(and using `N7_1All.reversal_four`, sole reviewed external `WangWuLevel.level_line_reversal`, for `k = 4`). -/
theorem n9_1_of_n6_3
    (h63 : ∀ (k : ℝ) (w : Word), flowing k → w.legal →
      EndTrivial (chordal k w) ∧ CommonGerm (twoEnds (chordal k w)) (endReference k w))
    (k : ℝ) (p : Profile) (hk : ordinary k) (hp : p.valid) :
    EndTrivial (p.reference k) := by
  have hleg : (p.protectedWord k).legal := N7_2Algebra.Profile.protectedWord_legal hp hk.1
  rcases lt_or_eq_of_le hk.2 with hlt | rfl
  · exact (h63 k (p.protectedWord k) ⟨hk.1, hlt⟩ hleg).1
  · exact endTrivial_four (p.protectedWord 4) hleg

end IGBlueprint.Lib.N9_1
