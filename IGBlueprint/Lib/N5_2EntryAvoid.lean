import IGBlueprint.Lib.N5_2PocketLanding
import IGBlueprint.Lib.N4_5ZE
import IGBlueprint.Lib.N4_1ClosedCurveMap
import InteractingSLE.Spec.Supplement.G12Low

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Topology Finset
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N5_2
open IGBlueprint InteractingSLE
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

/-- Every finite point of the generated curve is an available value
of its generating trace, including for killed stages. -/
theorem finite_point_of_stage_trace {a : Stage} (ha : a.generated) {z : ℂ} (hz : pt z∈a.path.trace) :
    ∃ t : ℝ≥0,(t:ℝ≥0∞) ≤ a.life ∧ a.η t=z := by
  obtain ⟨t,ht,he⟩ := N4_5ZE.exists_time ha hz (OnePoint.coe_ne_infty z)
  exact ⟨t,ht,OnePoint.coe_injective he⟩

/-- A covered positive mark whose weight exceeds the G12 threshold is
avoided by the chordal curve throughout the available lifetime. -/
theorem ae_chordal_avoid_right_mark {q : ℝ} (hq : flowing q) {w : Word} (hw : w.ordered)
    {R : ℝ} (hR : 0<R) (hcover : ∃ j : Fin w.right.length,w.xR j<R)
    (hweight : crit q<w.cum .right R) :
    ∀ᵐ c ∂chordal q w,realPt R∉c.trace := by
  obtain ⟨e,X,hRun,hLaw⟩ := N2_6.isStageLaw_stageLaw hq.1 hw
  have hXm := hRun.1
  have hX : AEMeasurable (Stage.path ∘ X) e.law := by
    have hm := PathMeasurable.aemeasurable_path hq.1 hw
    rw [←hLaw.2] at hm
    exact hm.comp_measurable hXm
  have he : chordal q w=e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [←hLaw.2]
    exact AEMeasurable.map_map_of_aemeasurable (by rw [hLaw.2]; exact PathMeasurable.aemeasurable_path hq.1 hw) hXm.aemeasurable
  rw [he]
  apply (ae_map_iff hX (N15_3.measurableSet_mem_trace' (realPt R)).compl).2
  obtain ⟨-,⟨F,B,hP,hE⟩,hgen⟩ := hRun
  letI : IsProbabilityMeasure e.law := hP
  have hS : q/2-4<∑ i ∈ univ.filter (fun i=>w.xR i ≤ R),w.ρR i := by
    change q/2-4<∑ i : Fin w.right.length,if |w.xR i| ≤ R then w.ρR i else 0 at hweight
    simp_rw [abs_of_nonneg (hw.2.2.2 _)] at hweight
    rw [Finset.sum_filter]; exact hweight
  have hae := Supp7.G12Low.ae_trace_ne_right_of_exists hq.1 hq.2 hw hE (hgen.mono fun _ h=>h.2.1) hR hcover hS
  filter_upwards [hae,hgen] with ω hh hg
  intro h
  obtain ⟨t,ht,he⟩ := finite_point_of_stage_trace hg.2 h
  exact hh t ht he

/-- Reflection gives avoidance of a corresponding covered left mark. -/
theorem ae_chordal_avoid_left_mark {q : ℝ} (hq : flowing q) {w : Word} (hw : w.ordered)
    {R : ℝ} (hR : 0<R) (hcover : ∃ j : Fin w.left.length,-w.xL j<R)
    (hweight : crit q<w.cum .left R) :
    ∀ᵐ c ∂chordal q w,realPt (-R)∉c.trace := by
  obtain ⟨j,hj⟩ := hcover
  have hcover' : ∃ j : Fin w.swap.right.length,w.swap.xR j<R := by
    refine ⟨Fin.cast (N15_3.len_swap_right w).symm j,?_⟩
    rw [N15_3.xR_swap,Fin.cast_cast]
    exact hj
  have h := ae_chordal_avoid_right_mark hq (N15_3.ordered_swap hw) hR hcover'
    (by rw [N15_3.cum_swap_right]; exact hweight)
  rw [N15_3.chordal_swap hq.1 hw] at h
  have h' := ae_of_ae_map (N1_1.measurable_cmap N1_1.iso_mirror).aemeasurable h
  filter_upwards [h'] with c hc
  intro he
  apply hc
  obtain ⟨t,ht,he⟩ := he
  refine ⟨t,ht,?_⟩
  rw [N1_3.run_cmap,he,N5_4.mirror_realPt,neg_neg]

/-- A chordal curve can visit infinity only if it finishes there. -/
theorem ae_chordal_pole_only_finish {q : ℝ} (hq : 0<q) {w : Word} (hw : w.ordered) :
    ∀ᵐ c ∂chordal q w,pole∈c.trace → c.finish=pole := by
  obtain ⟨e,X,hRun,hLaw⟩ := N2_6.isStageLaw_stageLaw hq hw
  have hXm := hRun.1
  have hX : AEMeasurable (Stage.path ∘ X) e.law := by
    have hm := PathMeasurable.aemeasurable_path hq hw
    rw [←hLaw.2] at hm
    exact hm.comp_measurable hXm
  have he : chordal q w=e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [←hLaw.2]
    exact AEMeasurable.map_map_of_aemeasurable (by rw [hLaw.2]; exact PathMeasurable.aemeasurable_path hq hw) hXm.aemeasurable
  rw [he]
  have hM : MeasurableSet {c : Curve | pole∈c.trace → c.finish=pole} := by
    rw [show {c : Curve | pole∈c.trace → c.finish=pole}={c | pole∈c.trace}ᶜ∪{c | c.finish=pole} from by ext c; simp [imp_iff_not_or]]
    exact ((N15_3.measurableSet_mem_trace' pole).compl).union (measurableSet_eq_fun (N1_1.measurable_run 1) measurable_const)
  apply (ae_map_iff hX hM).2
  filter_upwards [hRun.2.2] with ω hg
  intro hp
  have ht := N4_5ZE.life_top_of_pole hg.2 hp
  change (X ω).path.finish=pole
  rw [PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg.2),N4_3Rep.finish_ofRaw,PathMeasurable.raw_apply,if_pos (PathMeasurable.good_of_generated hg.2)]
  change (X ω).fromTime 1=pole
  simp [Stage.fromTime,Stage.endPoint,ht]

end IGBlueprint.Lib.N5_2
