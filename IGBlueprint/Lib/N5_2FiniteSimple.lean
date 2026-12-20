import IGBlueprint.Lib.N4_1FiniteCurve
import IGBlueprint.Lib.N4_5I
import IGBlueprint.Lib.N2_8Transfer

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2
open IGBlueprint IGBlueprint.Lib.N4_1

/-- Positive finite stages have the same simple directed quotient as
their linear capacity parametrization, including the terminal value. -/
theorem finite_path_simple {a : Stage} (hg : a.generated) {T : ℝ≥0} (hT : 0<T) (hl : a.life=T)
    (hi : InjOn a.η {t : ℝ≥0 | (t:ℝ≥0∞) ≤ a.life}) : a.path.Simple := by
  let p := finiteStageRaw a hg T
  have hinj : Function.Injective p := by
    intro s t he
    have hbound (u : unitInterval) : ((((T:ℝ)*(u:ℝ)).toNNReal:ℝ≥0):ℝ≥0∞) ≤ a.life := by
      rw [hl,ENNReal.coe_le_coe]
      exact Real.toNNReal_le_iff_le_coe.2 (mul_le_of_le_one_right T.coe_nonneg u.2.2)
    have he' : a.η ((T:ℝ)*(s:ℝ)).toNNReal=a.η ((T:ℝ)*(t:ℝ)).toNNReal := OnePoint.coe_injective he
    have he'' := hi (hbound s) (hbound t) he'
    have he''' := congrArg (fun v : ℝ≥0=>(v:ℝ)) he''
    rw [Real.coe_toNNReal _ (mul_nonneg T.coe_nonneg s.2.1),Real.coe_toNNReal _ (mul_nonneg T.coe_nonneg t.2.1)] at he'''
    exact Subtype.ext (mul_left_cancel₀ (NNReal.coe_pos.2 hT).ne' he''')
  rw [finite_stage_path_raw hg hT hl]
  exact N4_5B.simple_ofRaw hinj

/-- Almost every ready flowing chord is simple even if a remote
threshold kills it at finite capacity. -/
theorem ae_chordal_simple_ready {k : ℝ} (hk : flowing k) {w : Word} (hw : w.ready) :
    ∀ᵐ c ∂chordal k w,c.Simple := by
  obtain ⟨e,X,hRun,hLaw⟩ := N2_6.isStageLaw_stageLaw hk.1 hw.1
  have hXm := hRun.1
  have hInj := N2_8.ae_inj_of_runs hk.1 hk.2 hw.1 hRun
  have hMap : chordal k w=e.law.map (Stage.path ∘ X) := by
    unfold chordal
    rw [←hLaw.2]
    exact AEMeasurable.map_map_of_aemeasurable (by rw [hLaw.2]; exact PathMeasurable.aemeasurable_path hk.1 hw.1) hXm.aemeasurable
  have hX : AEMeasurable (Stage.path ∘ X) e.law := by
    have hm := PathMeasurable.aemeasurable_path hk.1 hw.1
    rw [←hLaw.2] at hm
    exact hm.comp_measurable hXm
  rw [hMap]
  apply (ae_map_iff hX N4_5I.measurableSet_simple).2
  obtain ⟨-,⟨F,B,hP,hE⟩,hgen⟩ := hRun
  filter_upwards [hInj,hgen,hE.2.2.2.2] with ω hi hg hp
  by_cases ht : (X ω).life=⊤
  · have hs := N2_8.simpleStage_of hg.2.1 hg.1.1 hp.isForcePath.w_zero hi
    exact (N4_5I.path_good hg.2 hs ht).1
  · have hpos : (X ω).life≠0 := fun he=>hw.2 (hp.isForcePath.threshold_of_eq_zero he)
    exact finite_path_simple hg.2 (ENNReal.toNNReal_pos hpos ht) (ENNReal.coe_toNNReal ht).symm hi

end IGBlueprint.Lib.N5_2
