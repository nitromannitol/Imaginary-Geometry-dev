import IGBlueprint.Lib.N5_3CellFiber
import IGBlueprint.Lib.N5_3ComponentRestriction

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- The independent normalized observations determine the actual physical
restriction of every labeled cell by a measurable factor. -/
theorem cell_physical_factor {k d : ℝ} {c y : Curve} {side : Side}
    {U : Window} (hU : U ≤ hWin) (l : CellLabels c y side)
    (he : onSphere U = cellRegion l) (P : Measure HField) [IsFiniteMeasure P] :
    ∃ R : HField → Fld U, Measurable R ∧
      ∀ᵐ H ∂P, restrictField U H = R (cellRead k d l H) := by
  let p := allRepresentative l.1
  have hp := (all_rep_info l.1).1
  by_cases hs : p.side = side
  · let q := allRepresentative (cellInner l.1 hs l.2)
    have hq := (all_rep_info (cellInner l.1 hs l.2)).1
    have he' : onSphere U = p.chart '' onSphere q.dom := by
      rw [he,cellRegion,dif_pos hs]
    obtain ⟨hd,hm,hi,ha,_⟩ := nested_coord_facts hp hq
    obtain ⟨R,hR,hRe⟩ := physical_field_factor (V := hWin) hU hd hi (nested_coord_image hp hq he')
      (continuousOn_const.mul ha : ContinuousOn (fun z => -chi k*nestedArg p q z) H) P
    refine ⟨R ∘ (fun H => shift H d),hR.comp (N25_2.measurable_add_fld _),?_⟩
    filter_upwards [hRe] with H hH
    have hread : cellRead k d l H = q.inPocket k (p.inPocket k (shift H (-d))) := by simp [cellRead,innerCellRead,firstCellRead,p,q,hs]
    rw [hH,Function.comp_apply,hread,nested_shifted_field_eq hp hq]
    rfl
  · have he' : onSphere U = onSphere p.dom := by rw [he,cellRegion,dif_neg hs]
    obtain ⟨hd,hm,hi,himg,ha⟩ := N4_5J.pocket_facts hp
    have himg' : localCoord p.chart '' H = points U := by
      change localCoord p.chart '' QuantumZipper.H = points U
      rw [himg]
      exact Set.image_injective.mpr OnePoint.coe_injective he'.symm
    obtain ⟨R,hR,hRe⟩ := physical_field_factor (V := hWin) hU hd hi himg'
      (continuousOn_const.mul ha : ContinuousOn (fun z => -chi k*p.arg z) H) P
    refine ⟨R,hR,?_⟩
    filter_upwards [hRe] with H hH
    rw [hH]
    have hread : cellRead k d l H = p.inPocket k H := by simp [cellRead,innerCellRead,firstCellRead,p,hs]
    rw [hread,N4_5J.inPocket_eq]
    rfl

/-- All physical restrictions of the field outside the pair are independent
under the conditional law obtained from independent normalized cell fields. -/
theorem physical_cell_independent {k d : ℝ} {c y : Curve} {side : Side}
    (hc : c.Simple ∧ halfChord c) (hy : Pasted c y side)
    {P : Measure HField} [IsProbabilityMeasure P]
    (hI : iIndepFun (cellRead (c := c) (y := y) (side := side) k d) P) :
    iIndepFun (fun i : PairWindows c y side => restrictField i.val) P := by
  choose L hL using cellRegion_realizes hc hy
  have hi : Function.Injective L := by
    intro i j he
    apply Subtype.ext
    apply SetLike.coe_injective
    exact Set.image_injective.mpr OnePoint.coe_injective ((hL i).symm.trans (he ▸ hL j))
  have hU (i : PairWindows c y side) : i.val ≤ hWin := by
    intro z hz
    have h := (pair_window_le hc.1 hy i) hz
    change z ∈ points (pairWindow c y) at h
    rw [points_pairWindow] at h
    exact h.1
  choose R hR hRe using fun i => cell_physical_factor (k := k) (d := d) (hU i) (L i) (hL i).symm P
  exact ((hI.precomp hi).comp R hR).congr (fun i => (show restrictField i.val =ᵐ[P] R i ∘ cellRead k d (L i) from hRe i).symm)

end IGBlueprint.Lib.N5_3
