import IGBlueprint.Lib.N5_3CellMatchData
import IGBlueprint.Lib.N5_3CellKinds

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Set Filter Topology MeasureTheory
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

theorem nested_read_shift_law {k d : ℝ} {c y : Curve} {p q : Pocket}
    (hp : p.ofChord c) (hq : q.ofChord (p.branch y)) (P : Measure HField) :
    (P.map (fun H => shift H d)).map (coordField hWin (nestedCoord p q) (nestedArg p q) (chi k)) =
      (P.map (coordField hWin (nestedCoord p q) (nestedArg p q) (chi k))).map (fun H => shift H d) := by
  obtain ⟨hd,hm,hi,ha,_⟩ := nested_coord_facts hp hq
  have hR : Measurable (coordField hWin (nestedCoord p q) (nestedArg p q) (chi k) : HField → HField) :=
    N4_1.measurable_pullAdd hd hi hm
      (fun z hz => QuantumZipper.CA.deriv_ne_zero_of_injOn N1_1.isOpen_H hd hi hz)
      (continuousOn_const.mul ha)
  have hm' : Measurable (fun H : HField => shift H d) := N25_2.measurable_add_fld _
  rw [Measure.map_map hR hm',Measure.map_map hm' hR]
  congr 1
  funext H
  simp only [Function.comp_apply,←nested_field_eq hp hq,N14_1.inPocket_shift hp,N14_1.inPocket_shift hq]

/-- The actual conditional physical restriction in each common cell has
the same law in the two sampling orders after the original height shift. -/
theorem matched_cell_restriction_law {k d : ℝ} (hk : 0 < k) {w v : Word}
    (hw : w.legal) (hv : v.legal) (hd : DiffBy k d w v) (hb : -2 < d/lam k-2)
    {c y : Curve} (hc : c.Simple ∧ halfChord c) (hy : y.Simple ∧ halfChord y)
    (hm : SideThin .right c) (hn : SideThin .left y)
    (hcy : Pasted c y .right) (hyc : Pasted y c .left)
    {P Q : Measure HField} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {l : CellLabels c y .right} {j : CellLabels y c .left}
    (hP : P.map (cellRead k d l) = (cellWord k d (d/lam k-2) w l).field k)
    (hQ : Q.map (cellRead k (-d) j) = (cellWord k (-d) (d/lam k-2) v j).field k)
    {U : Window} (hU : U ≤ hWin)
    (he : onSphere U = cellRegion l) (he' : onSphere U = cellRegion j) :
    P.map (restrictField U) = (Q.map (fun H => shift H d)).map (restrictField U) := by
  let T := P.map (fun H => shift H (-d))
  let S := Q.map (fun H => shift H d)
  let b := d/lam k-2
  have hmT : Measurable (fun H : HField => shift H (-d)) := N25_2.measurable_add_fld _
  have hmS : Measurable (fun H : HField => shift H d) := N25_2.measurable_add_fld _
  haveI : IsProbabilityMeasure T := (Measure.isProbabilityMeasure_map_iff hmT.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure S := (Measure.isProbabilityMeasure_map_iff hmS.aemeasurable).2 inferInstance
  have hd' : DiffBy k (-d) v w := by
    intro x hx
    have h := hd x (by rwa [union_comm])
    linarith
  let p := allRepresentative l.1
  let r := allRepresentative j.1
  have hp := (all_rep_info l.1).1
  have hr := (all_rep_info j.1).1
  by_cases hs : p.side = .right
  · let q := allRepresentative (cellInner l.1 hs l.2)
    have hq := (all_rep_info (cellInner l.1 hs l.2)).1
    have he1 : onSphere U = p.chart '' onSphere q.dom := by rw [he,cellRegion,dif_pos hs]
    have hT := cell_read_active_law hs hP
    obtain ⟨hu,hread⟩ := secondPocketWord_reads hk hw.1 hv hd hp hb
    by_cases ht : r.side = .left
    · let z := allRepresentative (cellInner j.1 ht j.2)
      have hz := (all_rep_info (cellInner j.1 ht j.2)).1
      have he2 : onSphere U = r.chart '' onSphere z.dom := by rw [he',cellRegion,dif_pos ht]
      have hS := cell_read_active_law ht hQ
      simp only [neg_neg] at hS
      change S.map (coordField hWin (nestedCoord r z) (nestedArg r z) (chi k)) =
        (pocketWord z (secondPocketWord k (-d) b v r) (-2)).field k at hS
      obtain ⟨hv',hread'⟩ := secondPocketWord_reads hk hv.1 hw hd' hr hb
      obtain ⟨hg,hg'⟩ := matched_active_gap hc.1 hy.1 hcy hyc hp hs hq hr ht hz (he1.symm.trans he2)
      have hT' : T.map (coordField hWin (nestedCoord p q) (nestedArg p q) (chi k)) = (gapWord .left b).field k := by
        change T.map (coordField hWin (nestedCoord p q) (nestedArg p q) (chi k)) = _
        rw [hT,unshifted_gap_word (c := c) hq hg hread,hg,hs]
        rfl
      have hS' : S.map (coordField hWin (nestedCoord r z) (nestedArg r z) (chi k)) = (gapWord .right b).field k := by
        rw [hS,unshifted_gap_word (c := y) hz hg' hread',hg',ht]
        rfl
      have hP' : P.map (coordField hWin (nestedCoord p q) (nestedArg p q) (chi k)) = (gapWord .right b).field k := by
        rw [←shifted_measure_cancel P d,nested_read_shift_law hp hq,hT']
        exact (gap_field_shift hk (d := d)).symm
      exact matched_gap_physical_law hk hc hy hm hn hcy hyc hp hs hq hg hr ht hz hg' hU he1 he2 hP' hS'
    · have he2 : onSphere U = onSphere r.dom := by rw [he',cellRegion,dif_neg ht]
      have hQ' := cell_read_passive_law ht hQ
      have hg := passive_active_genuine (side := .left) hyc hcy hr ht hp hs hq (he2.symm.trans he1)
      have heq : Q.map (restrictField U) = T.map (restrictField U) :=
        exterior_physical_law hk hv.1 hu.1 hy hc hyc hcy hr ht hp hs hq hg hread hU he2 he1 hQ' hT
      have hshift := congrArg (fun M : Measure (Fld U) => M.map (fun H => shift H d)) heq
      rw [←shifted_measure_physical hU,←shifted_measure_physical hU,shifted_measure_cancel P d] at hshift
      exact hshift.symm
  · have he1 : onSphere U = onSphere p.dom := by rw [he,cellRegion,dif_neg hs]
    have hP' := cell_read_passive_law hs hP
    by_cases ht : r.side = .left
    · let z := allRepresentative (cellInner j.1 ht j.2)
      have hz := (all_rep_info (cellInner j.1 ht j.2)).1
      have he2 : onSphere U = r.chart '' onSphere z.dom := by rw [he',cellRegion,dif_pos ht]
      have hS := cell_read_active_law ht hQ
      simp only [neg_neg] at hS
      obtain ⟨hu,hread⟩ := secondPocketWord_reads hk hv.1 hw hd' hr hb
      have hg := passive_active_genuine hcy hyc hp hs hr ht hz (he1.symm.trans he2)
      exact exterior_physical_law hk hw.1 hu.1 hc hy hcy hyc hp hs hr ht hz hg hread hU he1 he2 hP' hS
    · have he2 : onSphere U = onSphere r.dom := by rw [he',cellRegion,dif_neg ht]
      exact (passive_cells_distinct hcy hp hs hr ht (he1.symm.trans he2)).elim

end IGBlueprint.Lib.N5_3
