import IGBlueprint.Lib.N5_3CellLabels

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

def firstCellRead {c : Curve} (side : Side) (k d : ℝ) (i : AllDisks c) (H : HField) : HField :=
  (allRepresentative i).inPocket k (if (allRepresentative i).side = side then shift H (-d) else H)

def innerCellRead {c y : Curve} {side : Side} (k : ℝ) (i : AllDisks c) (j : CellParts y side i) (H : HField) : HField :=
  if hs : (allRepresentative i).side = side then (allRepresentative (cellInner i hs j)).inPocket k H else H

def cellRead {c y : Curve} {side : Side} (k d : ℝ) (l : CellLabels c y side) (H : HField) : HField :=
  innerCellRead k l.1 l.2 (firstCellRead side k d l.1 H)

def cellWord {c y : Curve} {side : Side} (k d b : ℝ) (w : Word) (l : CellLabels c y side) : Word :=
  if hs : (allRepresentative l.1).side = side then
    pocketWord (allRepresentative (cellInner l.1 hs l.2)) (secondPocketWord k d b w (allRepresentative l.1)) (-2)
  else pocketWord (allRepresentative l.1) w (-2)

/-- The local second-conditioning product gives independent readings of all
final normalized cells and their exact actual word fields. -/
theorem cell_read_law {k d b : ℝ} (hk : 0 < k) {w v : Word} (hw : w.legal) (hv : v.legal)
    (hd : DiffBy k d w v) {side : Side} {c y : Curve} (hc : c.Simple ∧ halfChord c)
    (hy : Pasted c y side) (hb : -2 < b)
    (hsep : side.sign*lam k-d = -side.sign*lam k*(1+b))
    {P Q : Measure HField} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hP : PocketFields k w c P)
    {K : AllDisks c → Measure HField} [∀ i, IsProbabilityMeasure (K i)]
    (hprod : Q.map (fun H i => firstCellRead side k d i H) = Measure.infinitePi K)
    (hactive : ∀ i, (allRepresentative i).side = side →
      PocketFields k (secondPocketWord k d b w (allRepresentative i)) ((allRepresentative i).branch y) (K i))
    (hpass : ∀ i, (allRepresentative i).side ≠ side → K i = P.map (firstCellRead side k d i)) :
    iIndepFun (cellRead (c := c) (y := y) (side := side) k d) Q ∧
      ∀ l : CellLabels c y side, Q.map (cellRead k d l) = (cellWord k d b w l).field k := by
  letI := countable_all_disks hc
  letI : ∀ i : AllDisks c, Countable (CellParts y side i) := countable_cell_parts hc.1 hy
  have hV (i : AllDisks c) : Measurable (firstCellRead side k d i) := by
    change Measurable (fun H => (allRepresentative i).inPocket k (if (allRepresentative i).side = side then shift H (-d) else H))
    by_cases hs : (allRepresentative i).side = side
    · simpa [hs,Function.comp_def] using (hP.1 _ ⟨(all_rep_info i).1,Or.inr (Or.inl hw)⟩).1.comp
        (show Measurable (fun H : HField => shift H (-d)) from N25_2.measurable_add_fld _)
    · simpa [hs] using (hP.1 _ ⟨(all_rep_info i).1,Or.inr (Or.inl hw)⟩).1
  have hU (i : AllDisks c) (hs : (allRepresentative i).side = side) :
      (secondPocketWord k d b w (allRepresentative i)).legal := by
    have hsep' : (allRepresentative i).side.sign*lam k-d = -(allRepresentative i).side.sign*lam k*(1+b) := by rw [hs]; exact hsep
    exact (shifted_pocket_fieldLaw_fixed hk hw hv hd (all_rep_info i).1 hb hsep' hP).1
  have hR (i : AllDisks c) (j : CellParts y side i) : Measurable (innerCellRead k i j) := by
    change Measurable (fun H => if hs : (allRepresentative i).side = side then (allRepresentative (cellInner i hs j)).inPocket k H else H)
    by_cases hs : (allRepresentative i).side = side
    · simp only [dif_pos hs]
      exact ((hactive i hs).1 _ ⟨(all_rep_info (cellInner i hs j)).1,Or.inr (Or.inl (hU i hs))⟩).1
    · simp only [dif_neg hs]
      exact measurable_id
  have hI (i : AllDisks c) : iIndepFun (innerCellRead (y := y) (side := side) k i) (K i) := by
    by_cases hs : (allRepresentative i).side = side
    · have h := independent_all_fields (hU i hs) (hactive i hs)
      have hi : Function.Injective (cellInner (y := y) i hs) := by
        intro j l he
        exact (Equiv.cast (if_pos hs)).injective he
      exact (h.precomp hi).congr (fun j => ae_of_all _ fun H => by simp [innerCellRead,hs])
    · letI : Subsingleton (CellParts y side i) := by rw [CellParts,if_neg hs]; infer_instance
      exact iIndepFun.of_subsingleton
  obtain ⟨hInd,hLaw⟩ := independent_nested_readings hV hprod hR hI
  refine ⟨hInd,?_⟩
  intro l
  have he := hLaw l.1 l.2
  change Q.map (cellRead k d l) = _ at he
  rw [he]
  by_cases hs : (allRepresentative l.1).side = side
  · rw [show innerCellRead k l.1 l.2 = (allRepresentative (cellInner l.1 hs l.2)).inPocket k from funext fun H => by simp [innerCellRead,hs],cellWord,dif_pos hs]
    exact (pocket_field_law_unshifted (hU l.1 hs) (all_rep_info (cellInner l.1 hs l.2)).1 (hactive l.1 hs)).2
  · rw [show innerCellRead k l.1 l.2 = id from funext fun H => by simp [innerCellRead,hs],Measure.map_id,hpass l.1 hs,cellWord,dif_neg hs]
    rw [show firstCellRead side k d l.1 = (allRepresentative l.1).inPocket k from funext fun H => by simp [firstCellRead,hs]]
    exact (pocket_field_law_unshifted hw (all_rep_info l.1).1 hP).2

end IGBlueprint.Lib.N5_3
