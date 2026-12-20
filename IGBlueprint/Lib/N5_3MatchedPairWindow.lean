import IGBlueprint.Lib.N5_3MatchedCellLaw
import IGBlueprint.Lib.N5_3CellPhysical
import IGBlueprint.Lib.N25_2Cut

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped Classical
namespace IGBlueprint.Lib.N5_3
open IGBlueprint

/-- The two full conditional field measures induce the same law on the
entire complement of the two observed paths. -/
theorem matched_pairWindow_law {k d : ℝ} (hk : 0 < k) {w v : Word}
    (hw : w.legal) (hv : v.legal) (hd : DiffBy k d w v) (hb : -2 < d/lam k-2)
    {c y : Curve} (hc : c.Simple ∧ halfChord c) (hy : y.Simple ∧ halfChord y)
    (hm : SideThin .right c) (hn : SideThin .left y)
    (hcy : Pasted c y .right) (hyc : Pasted y c .left)
    {P Q : Measure HField} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hIP : iIndepFun (cellRead (c := c) (y := y) (side := .right) k d) P)
    (hIQ : iIndepFun (cellRead (c := y) (y := c) (side := .left) k (-d)) Q)
    (hP : ∀ l : CellLabels c y .right, P.map (cellRead k d l) = (cellWord k d (d/lam k-2) w l).field k)
    (hQ : ∀ j : CellLabels y c .left, Q.map (cellRead k (-d) j) = (cellWord k (-d) (d/lam k-2) v j).field k) :
    P.map (restrictField (pairWindow c y)) = (Q.map (fun H => shift H d)).map (restrictField (pairWindow c y)) := by
  let S := Q.map (fun H => shift H d)
  let W := pairWindow c y
  let I := PairWindows c y .right
  let J := PairWindows y c .left
  let e := pairWindowsEquiv hc hy hcy hyc
  have hU (i : I) : i.val ≤ W := pair_window_le hc.1 hcy i
  have hW : W ≤ hWin := by intro z hz; change z ∈ points W at hz; rw [points_pairWindow] at hz; exact hz.1
  have hU' (i : I) : i.val ≤ hWin := (hU i).trans hW
  have hmS : Measurable (fun H : HField => shift H d) := N25_2.measurable_add_fld _
  haveI : IsProbabilityMeasure S := (Measure.isProbabilityMeasure_map_iff hmS.aemeasurable).2 inferInstance
  letI : Countable I := countable_pair_windows hc.1 hcy
  have hIndP : iIndepFun (fun i : I => restrictField i.val) P := physical_cell_independent hc hcy hIP
  have hIndQ : iIndepFun (fun i : I => restrictField i.val) Q :=
    by
      have h := (physical_cell_independent hy hyc hIQ).precomp (g := fun i : I => e i) e.injective
      exact h
  have hIndS : iIndepFun (fun i : I => restrictField i.val) S := by
    have h := hIndQ.comp (fun i T => shift T d) (fun _ => N25_2.measurable_add_fld _)
    have he : ∀ i : I, (fun H : HField => restrictField i.val (shift H d)) =
        fun H => shift (restrictField i.val H) d := fun i => funext fun H => restrict_field_shift_H (hU' i) H d
    have h' : iIndepFun (fun i : I => restrictField i.val ∘ (fun H : HField => shift H d)) Q :=
      h.congr (fun i => ae_of_all _ fun H => (congrFun (he i) H).symm)
    have hms (i : I) : Measurable (restrictField i.val : HField → Fld i.val) := N25_2.measurable_restrictField (hU' i)
    apply (iIndepFun_iff_map_fun_eq_infinitePi_map hms).2
    rw [show S = Q.map (fun H => shift H d) from rfl,Measure.map_map (measurable_pi_iff.2 hms) hmS]
    change Q.map (fun H : HField => fun i : I => (restrictField i.val ∘ (fun H : HField => shift H d)) H) = _
    rw [h'.map_fun_eq_infinitePi_map (fun i => (hms i).comp hmS)]
    congr 1
    funext i
    exact (Measure.map_map (hms i) hmS).symm
  have hMarg (i : I) : P.map (restrictField i.val) = S.map (restrictField i.val) := by
    obtain ⟨l,hl⟩ := cellRegion_realizes hc hcy i
    obtain ⟨j,hj⟩ := cellRegion_realizes hy hyc (e i)
    exact matched_cell_restriction_law hk hw hv hd hb hc hy hm hn hcy hyc (hP l) (hQ j) (hU' i) hl.symm hj.symm
  have hR (i : I) : Measurable (restrictField i.val : HField → Fld i.val) :=
    N25_2.measurable_restrictField (hU' i)
  have hJoint : P.map (fun (H : HField) (i : I) => restrictField i.val H) = S.map (fun (H : HField) (i : I) => restrictField i.val H) := by
    rw [hIndP.map_fun_eq_infinitePi_map hR,hIndS.map_fun_eq_infinitePi_map hR]
    congr 1
    exact funext hMarg
  apply law_eq_of_component_restrict hU (pair_windows_cover hc hcy) (pair_windows_disjoint hc.1 hcy)
    (pair_window_relclosed hc.1 hcy)
  have hRes : Measurable (fun T : Fld W => fun i : I => restrictField i.val T) :=
    measurable_pi_iff.2 fun i => N25_2.measurable_restrictField (hU i)
  have hResW : Measurable (restrictField W : HField → Fld W) := N25_2.measurable_restrictField hW
  have he : (fun T : Fld W => fun i : I => restrictField i.val T) ∘ (restrictField W : HField → Fld W) =
      fun (H : HField) (i : I) => restrictField i.val H := by
    funext H i
    change restrictField i.val (restrictField W H) = restrictField i.val H
    rw [N25_2.restrictField_eq (hU i),N25_2.restrictField_eq hW,N25_2.restrictField_eq (hU' i),
      N25_2.restrictDist_restrictDist (hU i) hW]
  rw [Measure.map_map hRes hResW,Measure.map_map hRes hResW,he]
  exact hJoint

end IGBlueprint.Lib.N5_3
