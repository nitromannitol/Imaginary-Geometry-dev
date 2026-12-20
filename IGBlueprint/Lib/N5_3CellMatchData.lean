import IGBlueprint.Lib.N5_3CellFiber
import IGBlueprint.Lib.N4_7

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

theorem secondPocketWord_reads {k d b : ℝ} (hk : 0 < k) {w v : Word} (hw : w.ordered)
    (hv : v.legal) (h : DiffBy k d w v) {c : Curve} {p : Pocket} (hp : p.ofChord c)
    (hb : -2 < b) : (secondPocketWord k d b w p).legal ∧ p.readsWord v (secondPocketWord k d b w p) b := by
  obtain ⟨hu,hcum,_,_⟩ := shifted_word_cum hk hw hv h
  obtain ⟨hU,hread⟩ := pocketWord_legal_reads hp (pocket_atReal_strictMono hp) hu hb
  refine ⟨hU,hread.1,hread.2.1,?_⟩
  intro x hx
  simpa [secondPocketWord,Pocket.read,hcum _ _ (abs_nonneg _)] using hread.2.2 x hx

theorem unshifted_gap_word {k b : ℝ} {c y : Curve} {p q : Pocket} {w u : Word}
    (hq : q.ofChord (p.branch y)) (hs : q.side = p.side.opp) (hread : p.readsWord w u b) :
    (pocketWord q u (-2)).field k = (gapWord q.side b).field k := by
  have hU := pocketWord_reads hq u (-2)
  apply word_field_eq_of_cum hU.1 (gapWord_ordered _ _)
  intro s r hr
  by_cases h : s = q.side
  · subst s
    have hpos (r : ℝ) (hr : 0 < r) : (pocketWord q u (-2)).cum q.side r = b := by
      rw [pocketWord_cum_pos hq (pocket_atReal_strictMono hq) u (-2) hr,hs]
      exact hread.2.1 _ (abs_nonneg _)
    have hval : (pocketWord q u (-2)).cum q.side r = b := by
      rcases hr.lt_or_eq with h | rfl
      · exact hpos r h
      · obtain ⟨t,he,ht⟩ := ((eventually_cum (pocketWord q u (-2)) q.side 0).and self_mem_nhdsWithin).exists
        exact he.symm.trans (hpos t ht)
    rw [hval]
    cases q.side <;> simp [gapWord,Side.select,N3_2.cum_adjacent_side _ _ _ hr]
  · have hs' : s = q.side.opp := by cases hq' : q.side <;> cases s <;> simp [hq',Side.opp] at h ⊢
    rw [hs',hU.2.1 _ hr]
    cases q.side <;> simp [gapWord,Side.select,Side.opp,N3_2.cum_adjacent_side _ _ _ hr]

theorem cell_read_passive_law {k d b : ℝ} {w : Word} {c y : Curve} {side : Side}
    {P : Measure HField} {l : CellLabels c y side} (hs : (allRepresentative l.1).side ≠ side)
    (h : P.map (cellRead k d l) = (cellWord k d b w l).field k) :
    P.map ((allRepresentative l.1).inPocket k) = (pocketWord (allRepresentative l.1) w (-2)).field k := by
  have he : cellRead k d l = (allRepresentative l.1).inPocket k := funext fun H => by simp [cellRead,innerCellRead,firstCellRead,hs]
  rw [he,cellWord,dif_neg hs] at h
  exact h

theorem cell_read_active_law {k d b : ℝ} {w : Word} {c y : Curve} {side : Side}
    {P : Measure HField} {l : CellLabels c y side} (hs : (allRepresentative l.1).side = side)
    (h : P.map (cellRead k d l) = (cellWord k d b w l).field k) :
    let p := allRepresentative l.1
    let q := allRepresentative (cellInner l.1 hs l.2)
    (P.map (fun H => shift H (-d))).map (coordField hWin (nestedCoord p q) (nestedArg p q) (chi k)) =
      (pocketWord q (secondPocketWord k d b w p) (-2)).field k := by
  intro p q
  have hp := (all_rep_info l.1).1
  have hq := (all_rep_info (cellInner l.1 hs l.2)).1
  obtain ⟨hfd,hfm,hfi,hfa,_⟩ := nested_coord_facts hp hq
  have hR : Measurable (coordField hWin (nestedCoord p q) (nestedArg p q) (chi k) : HField → HField) :=
    N4_1.measurable_pullAdd hfd hfi hfm
      (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn N1_1.isOpen_H hfd hfi hz)
      (continuousOn_const.mul hfa)
  rw [Measure.map_map hR (show Measurable (fun H : HField => shift H (-d)) from N25_2.measurable_add_fld _)]
  have he : coordField hWin (nestedCoord p q) (nestedArg p q) (chi k) ∘ (fun H => shift H (-d)) = cellRead k d l := by
    funext H
    rw [Function.comp_apply,←nested_field_eq hp hq]
    simp [cellRead,innerCellRead,firstCellRead,p,q,hs]
  rw [he]
  simpa [cellWord,hs,p,q] using h

/-- Restricting an ambient half-plane field commutes with its height shift. -/
theorem restrict_field_shift_H {V : Window} (hV : V ≤ hWin) (H : HField) (d : ℝ) :
    restrictField V (shift H d) = shift (restrictField V H) d := by
  refine N25_2Pin.fld_ext fun φ => ?_
  rw [N4_7.restrictField_apply hV,N25_2Pin.shift_apply,N25_2Pin.shift_apply,
    N4_7.restrictField_apply hV]
  have hm : mass (asTest hWin φ) = mass φ := by
    unfold mass
    apply integral_congr_ae
    exact ae_of_all _ fun z => N4_7.asTest_apply hV φ z
  rw [hm]

theorem shifted_measure_physical {U : Window} (hU : U ≤ hWin) (P : Measure HField) (d : ℝ) :
    (P.map (fun H => shift H d)).map (restrictField U) =
      (P.map (restrictField U)).map (fun T : Fld U => shift T d) := by
  rw [Measure.map_map (N25_2.measurable_restrictField hU) (show Measurable (fun H : HField => shift H d) from N25_2.measurable_add_fld _),
    Measure.map_map (show Measurable (fun T : Fld U => shift T d) from N25_2.measurable_add_fld _) (N25_2.measurable_restrictField hU)]
  congr 1
  funext H
  exact restrict_field_shift_H hU H d

theorem shifted_measure_cancel (P : Measure HField) (d : ℝ) :
    (P.map (fun H => shift H (-d))).map (fun H => shift H d) = P := by
  rw [Measure.map_map (show Measurable (fun H : HField => shift H d) from N25_2.measurable_add_fld _) (show Measurable (fun H : HField => shift H (-d)) from N25_2.measurable_add_fld _)]
  have he : (fun H : HField => shift H d) ∘ (fun H => shift H (-d)) = id := by
    funext H
    simp [Function.comp_apply,N25_2Pin.shift_shift,N25_2Pin.shift_zero]
  rw [he,Measure.map_id]

end IGBlueprint.Lib.N5_3
