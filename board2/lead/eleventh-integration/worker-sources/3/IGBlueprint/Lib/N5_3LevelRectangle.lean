import IGBlueprint.Lib.N5_3FieldShift
import IGBlueprint.Lib.N5_3PairOrder
import IGBlueprint.Lib.N5_3PocketField
import IGBlueprint.Lib.N5_3NormalizedHolder
import IGBlueprint.Lib.N7_1Field
import IGBlueprint.External.WangWuLevel

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal

namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- Wang--Wu's actual adjacent level-line coupling gives the holder rectangle
at four for raywise legal finite words. Uses the independently reviewed
External.WangWuLevel.two_level_lines carrier. -/
theorem level_rectangle {d : ℝ} (hd : 0 < d) {w v : Word}
    (hw : w.legal) (hv : v.legal) (hrw : Raywise w) (hrv : Raywise v)
    (h : DiffBy 4 d w v) {A B : Set Curve} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (∫⁻ c in A, holderDraw 4 v .right (d/lam 4-2) c B ∂chordal 4 w) =
      ∫⁻ c in B, holderDraw 4 w .left (d/lam 4-2) c A ∂chordal 4 v := by
  have hk : ordinary 4 := ⟨by norm_num,le_rfl⟩
  have hlam := lam_pos hk.1
  let a := lam 4*(1+w.cum .left 0)
  let b := lam 4*(1+w.cum .right 0)
  let W := Word.adjacent ((a-0)/lam 4-1) ((b+0)/lam 4-1)
  let V := Word.adjacent ((a-(-d))/lam 4-1) ((b+(-d))/lam 4-1)
  have hoW : W.ordered := N3_2.ordered_adj _ _
  have hoV : V.ordered := N3_2.ordered_adj _ _
  have hcW : ∀ s r, 0 ≤ r → W.cum s r = w.cum s r := by
    intro s r hr
    rw [hrw _ _ hr]
    change (Word.adjacent _ _).cum s r = _
    rw [N3_2.cum_adjacent_side _ _ _ hr]
    cases s <;> simp [Side.select,a,b] <;> field_simp [hlam.ne'] <;> ring
  have hcV : ∀ s r, 0 ≤ r → V.cum s r = v.cum s r := by
    intro s r hr
    rw [hrv _ _ hr]
    apply Eq.trans (N3_2.cum_adjacent_side _ _ _ hr)
    obtain ⟨hR,hL⟩ := cum_of_diffBy hk.1 hw.1 hv.1 h (r := 0) le_rfl
    cases s <;> simp [Side.select,a,b,hR,hL] <;> field_simp [hlam.ne'] <;> ring
  have hW : W.legal := ⟨hoW,fun s r hr => by rw [hcW s r hr]; exact hw.2 s r hr⟩
  have hV : V.legal := ⟨hoV,fun s r hr => by rw [hcV s r hr]; exact hv.2 s r hr⟩
  have hDiff : DiffBy 4 d W V := by
    intro x hx
    by_cases hneg : x < 0
    · rw [heights_left hoW 4 hneg (fun i he => hx (Or.inl (Or.inr (Or.inl ⟨i,he⟩)))),
        heights_left hoV 4 hneg (fun i he => hx (Or.inr (Or.inr (Or.inl ⟨i,he⟩))))]
      rw [hcW _ _ (abs_nonneg _),hcV _ _ (abs_nonneg _),
        (cum_of_diffBy hk.1 hw.1 hv.1 h (abs_nonneg x)).2]
      field_simp [hlam.ne']; ring
    · rw [heights_right hoW 4 (le_of_not_gt hneg),heights_right hoV 4 (le_of_not_gt hneg)]
      rw [hcW _ _ (le_of_not_gt hneg),hcV _ _ (le_of_not_gt hneg),
        (cum_of_diffBy hk.1 hw.1 hv.1 h (le_of_not_gt hneg)).1]
      field_simp [hlam.ne']; ring
  haveI := N7_1F.isProb_word 4 W
  let P := W.field 4
  let X := fun H : HField => graphPath 4 W H
  let Y := fun H : HField => graphPath 4 V (shift H (-d))
  have hX : PathOf 4 W P (fun H => shift H 0) X := by
    simp only [N25_2Pin.shift_zero]
    exact pathOf_graphPath hk.1 hoW ⟨aemeasurable_id,Measure.map_id⟩
  have hY : PathOf 4 V P (fun H => shift H (-d)) Y :=
    pathOf_graphPath hk.1 hoV ⟨(N25_2.measurable_add_fld _).aemeasurable,(field_shift_of_diffBy hDiff).symm⟩
  have hlo : -lam 4-b < -d := by
    have hR := (cum_of_diffBy hk.1 hw.1 hv.1 h (r := 0) le_rfl).1
    have hvR := hv.2 .right 0 le_rfl
    rw [hR] at hvR
    have hp := (div_lt_iff₀ hlam).1 (show d/lam 4 < w.cum .right 0+2 by linarith)
    dsimp [b]
    nlinarith
  have hhi : 0 < lam 4+a := by
    have hp := mul_pos hlam (show 0 < w.cum .left 0+2 by linarith [hw.2 .left 0 le_rfl])
    dsimp [a]
    nlinarith
  obtain ⟨hXY,hYX⟩ := External.WangWuLevel.two_level_lines P a b (-d) 0 (by linarith) hlo hhi id Y X hY hX
  have hxLaw : HasLawOn P X (chordal 4 W) := by
    refine ⟨measurable_fst.comp_aemeasurable hX.1,?_⟩
    rw [←N4_5ZT.paired_fst hk.1 hoW,←hX.2,AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hX.1]
    rfl
  have hyLaw : HasLawOn P Y (chordal 4 V) := by
    refine ⟨measurable_fst.comp_aemeasurable hY.1,?_⟩
    rw [←N4_5ZT.paired_fst hk.1 hoV,←hY.2,AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable hY.1]
    rfl
  have hb : -2 < d/lam 4-2 := by linarith [div_pos hd hlam]
  have he := rectangle_of_holder_conditionals hk hW hV hb hxLaw hyLaw
    (by simpa [V] using hXY)
    (by simpa [W] using hYX) hA hB
  have hcw := N14_1.chordal_eq_of_cum hk.1 hoW hw.1 hcW
  have hcv := N14_1.chordal_eq_of_cum hk.1 hoV hv.1 hcV
  have hdrawW (c : Curve) := holderDraw_congr hcW 4 .left (d/lam 4-2) c
  have hdrawV (c : Curve) := holderDraw_congr hcV 4 .right (d/lam 4-2) c
  simpa only [hcw,hcv,hdrawW,hdrawV] using he

end IGBlueprint.Lib.N5_3
