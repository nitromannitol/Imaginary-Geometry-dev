import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N7_3OnePass
import IGBlueprint.Lib.N8_2FoldRead
import IGBlueprint.Lib.N6_2Assembly
import IGBlueprint.Lib.N7_4PassDilLaw
import IGBlueprint.Lib.N7_3GeomActive

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem
open InteractingSLE LQGMetric N42_1RecordOperations N8_2CodeCont

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

theorem DenseHalf {a : Stage} (hg : a.generated) (hw : Continuous a.W) (h0 : a.W 0 = 0)
    (hs : a.path.Simple) :
    ∀ z ∈ a.path.openTrace, z ∈ closure (a.path.trace ∩ half) := by
  rintro z ⟨r, hr, rfl⟩
  have hgood := PathMeasurable.good_of_generated hg
  have hraw : a.path = Curve.ofRaw (PathMeasurable.raw a) := PathMeasurable.path_eq_raw hgood
  have hrm : r ∈ unitInterval := ⟨hr.1.le, hr.2.le⟩
  have hmem : a.path.run r ∈ a.path.trace := ⟨r, hrm, rfl⟩
  have hmem' : a.path.run r ∈ (Curve.ofRaw (PathMeasurable.raw a)).trace := hraw ▸ hmem
  rw [N4_1.trace_ofRaw] at hmem'
  obtain ⟨v, hv⟩ := hmem'
  have hraw_apply : ∀ w : unitInterval, PathMeasurable.raw a w = a.fromTime w := fun w => by
    rw [PathMeasurable.raw_apply, if_pos hgood]
  have hv1 : (v : ℝ) < 1 := by
    refine lt_of_le_of_ne v.2.2 fun h1 => ?_
    have h2 : a.path.run r = a.path.run 1 := by
      have h3 : a.path.finish = PathMeasurable.raw a 1 := hraw ▸ N4_3Rep.finish_ofRaw _
      rw [← hv, show v = 1 from Subtype.ext h1]; exact h3.symm
    exact hr.2.ne (hs hrm unitInterval.one_mem h2)
  set t : ℝ≥0 := ((v : ℝ) / (1 - (v : ℝ))).toNNReal with ht
  have htl : (t : ℝ≥0∞) < a.life := by
    by_contra hge
    push_neg at hge
    have hend : a.fromTime v = a.endPoint := by
      unfold Stage.fromTime
      rw [if_pos hv1, ← ht, hg.2.2.1 _ hge]
      unfold Stage.endPoint
      by_cases htop : a.life = ⊤
      · rw [htop] at hge; exact (ENNReal.coe_ne_top (top_le_iff.1 hge)).elim
      · rw [if_neg htop]
    have h2 : a.path.run r = a.path.run 1 := by
      have h3 : a.path.finish = PathMeasurable.raw a 1 := hraw ▸ N4_3Rep.finish_ofRaw _
      change a.path.run r = a.path.finish
      rw [h3, ← hv, hraw_apply, hraw_apply, hend]
      exact (N6_2.fromTime_one a).symm
    exact hr.2.ne (hs hrm unitInterval.one_mem h2)
  -- the path in the original capacity time
  have hj : ∀ q : ℝ≥0, (q : ℝ) / (1 + (q : ℝ)) ∈ unitInterval := fun q =>
    ⟨div_nonneg q.coe_nonneg (by positivity),
      (div_le_one (by positivity)).2 (by linarith [q.coe_nonneg])⟩
  let j : ℝ≥0 → unitInterval := fun q => ⟨(q : ℝ) / (1 + (q : ℝ)), hj q⟩
  have hjc : Continuous j := Continuous.subtype_mk
    (NNReal.continuous_coe.div (continuous_const.add NNReal.continuous_coe)
      fun q => (show (0:ℝ) < 1 + q by linarith [q.coe_nonneg]).ne') _
  have hj1 : ∀ q : ℝ≥0, (j q : ℝ) < 1 := fun q =>
    (div_lt_one (by positivity)).2 (by linarith)
  have hjinv : ∀ q : ℝ≥0, ((j q : ℝ) / (1 - (j q : ℝ))).toNNReal = q := fun q => by
    have h1 : 1 - (j q : ℝ) = 1 / (1 + (q : ℝ)) := by
      show 1 - (q : ℝ) / (1 + (q : ℝ)) = _
      field_simp [show (1 : ℝ) + q ≠ 0 by positivity]; ring
    rw [h1]; show ((q : ℝ) / (1 + (q : ℝ)) / (1 / (1 + (q : ℝ)))).toNNReal = q
    rw [div_div_eq_mul_div, div_one, div_mul_cancel₀ _ (by positivity), Real.toNNReal_coe]
  have hjt : j t = v := by
    apply Subtype.ext
    have h1 : (t : ℝ) = (v : ℝ) / (1 - (v : ℝ)) :=
      Real.coe_toNNReal _ (div_nonneg v.2.1 (sub_pos.2 hv1).le)
    show (t : ℝ) / (1 + (t : ℝ)) = v
    rw [h1]
    have h2 : (1 : ℝ) - v ≠ 0 := (sub_pos.2 hv1).ne'
    field_simp
    ring
  rw [mem_closure_iff_nhds]
  intro N hN
  have hcontg : Continuous fun q => PathMeasurable.raw a (j q) :=
    (PathMeasurable.raw a).continuous.comp hjc
  have hpre : (fun q => PathMeasurable.raw a (j q)) ⁻¹' N ∈ 𝓝 t :=
    hcontg.continuousAt.preimage_mem_nhds (by
      show N ∈ 𝓝 (PathMeasurable.raw a (j t))
      rw [hjt, hv]; exact hN)
  have hlife : {q : ℝ≥0 | (q : ℝ≥0∞) < a.life} ∈ 𝓝 t :=
    (isOpen_Iio.preimage ENNReal.continuous_coe).mem_nhds htl
  obtain ⟨b, htb, hsub⟩ := exists_Ico_subset_of_mem_nhds (inter_mem hpre hlife)
    ⟨t + 1, lt_add_of_pos_right t one_pos⟩
  obtain ⟨m, htm, hmb⟩ := exists_between htb
  have hml : (m : ℝ≥0∞) < a.life := (hsub ⟨htm.le, hmb⟩).2
  obtain ⟨q, hq, him⟩ := not_real_interval_of_generated hg hw h0 htm hml
  have hqU := hsub ⟨hq.1.le, hq.2.trans hmb⟩
  have hval : PathMeasurable.raw a (j q) = pt (a.η q) := by
    rw [hraw_apply]; unfold Stage.fromTime; rw [if_pos (hj1 q), hjinv]
  refine ⟨PathMeasurable.raw a (j q), hqU.1, ?_, ?_⟩
  · have : PathMeasurable.raw a (j q) ∈ (Curve.ofRaw (PathMeasurable.raw a)).trace := by
      rw [N4_1.trace_ofRaw]; exact ⟨_, rfl⟩
    exact hraw ▸ this
  · rw [hval]; exact ⟨_, him, rfl⟩

end IGBlueprint.Lib.N8_1StageAlign
