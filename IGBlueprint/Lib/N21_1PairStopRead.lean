import IGBlueprint.Lib.N21_1PairRestartAtStop
import IGBlueprint.Lib.N21_1PairBoundedSegment

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory InteractingSLE
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N21_1Pair

open InteractingSLE.Sec2.Restart

theorem measurable_clock_at_stop {Ω : Type} {mΩ : MeasurableSpace Ω}
    {F : Filtration ℝ≥0 mΩ} {T : Ω → ℝ≥0}
    (hT : IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0))) :
    Measurable[restartFiltration F T hT 0] T := by
  rw [restartFiltration_zero hT]
  apply measurable_of_Iic
  intro s
  change MeasurableSet[hT.measurableSpace] {ω | T ω ≤ s}
  refine ⟨le_iSup (fun t => F t) s _ (by simpa only [WithTop.coe_le_coe] using hT s),fun t => ?_⟩
  have he : {ω | T ω ≤ s} ∩ {ω | (T ω : WithTop ℝ≥0) ≤ t}={ω | (T ω : WithTop ℝ≥0) ≤ min s t} := by
    ext ω
    simp only [mem_inter_iff,mem_setOf_eq,WithTop.coe_le_coe,le_min_iff]
  rw [he]
  exact (F.mono (min_le_right _ _)) _ (hT (min s t))

theorem rawStateWord_atGap (a : CircleWord) (z : RawState a) (e : ℝ) :
    (rawStateWord a z).atGap e=∑ i : a.Idx,if rawStateGap a z i=e then a.ρ i else 0 := by
  unfold CircleWord.atGap
  rw [← Equiv.sum_comp (rawCutLabel a z)]
  simp only [rawCutLabel_gap,rawCutLabel_ρ]

theorem measurable_rawStateWord_killed (a : CircleWord) :
    MeasurableSet {z : RawState a | (rawStateWord a z).killed} := by
  have hmeas (e : ℝ) : Measurable (fun z : RawState a => (rawStateWord a z).atGap e) := by
    have he : (fun z : RawState a => (rawStateWord a z).atGap e)=
      fun z => ∑ i : a.Idx,if rawStateGap a z i=e then a.ρ i else 0 := funext fun z => rawStateWord_atGap a z e
    rw [he]
    exact Finset.measurable_sum _ fun i _ =>
      Measurable.ite (measurableSet_eq_fun (continuous_rawStateGap a i).measurable measurable_const)
        measurable_const measurable_const
  change MeasurableSet ({z : RawState a | (rawStateWord a z).atGap 0 ≤ -2} ∪
    {z : RawState a | (rawStateWord a z).atGap (2*π) ≤ -2})
  exact (measurableSet_le (hmeas _) measurable_const).union (measurableSet_le (hmeas _) measurable_const)

theorem RawThrough.no_opposite {q μ : ℝ} {a : CircleWord} {B : Angle} {z : RawState a}
    {R : Radial} {T : ℝ≥0} (h : RawThrough q μ a B z R T) (hR : R.frozen a)
    (hT : 0 < T) :
    ¬((∃ i : a.Idx,R.gap a i T=0) ∧ (∃ j : a.Idx,R.gap a j T=2*π)) := by
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
  have hh := radial_gap_distance_lt_turn_of_forces ⟨hR.1,hR.2.1⟩
    (fun u hu => (h u hu).2.2.1) i j hT
  rw [hi,hj,zero_sub,abs_neg,abs_of_pos (by positivity : 0 < 2*π)] at hh
  exact (lt_irrefl _) hh

end IGBlueprint.Lib.N21_1Pair
