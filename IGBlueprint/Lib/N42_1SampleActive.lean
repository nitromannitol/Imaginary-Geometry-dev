import IGBlueprint.Lib.N42_1SampleClosed
import IGBlueprint.Lib.N42_1ActiveClosedLaw
import IGBlueprint.Lib.N42_1FieldUpdate
import IGBlueprint.Lib.N21_1PairMarkovGiven

/-! The same field realization and event code also carry the literal
closed active conditional law, restricted to the finite-duration branch. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1SampleActive

open N42_1LaunchClosedLaw N42_1SampleClosed N42_1ActiveClosedLaw
open InteractingSLE InteractingSLE.Exist.StagedLaw InteractingSLE.Theorem14

/-- The active field of a finite retained code, using the exact original
driver prefix and the same field. -/
def readActive (k : ℝ) (p : Event × HField) : HField :=
  recField k (recOf (stage p.1).life (N42_1StageChartCode.driver (stage p.1))) p.2

theorem measurable_readActive (k : ℝ) : Measurable (readActive k) :=
  Measurable.comp (g := Function.uncurry (recField k))
    (f := fun p : Event × HField =>
      (recOf (stage p.1).life (N42_1StageChartCode.driver (stage p.1)), p.2))
    (measurable_recField k)
    ((GW2Schedule.measurable_recOf_joint
      (N42_1StageChartCode.measurable_driver.comp (measurable_stage.comp measurable_fst))
      (fun _ => StagedReg.isRegularDriver_regularize ⊤ _)
      (PathMeasurable.measurable_life.comp (measurable_stage.comp measurable_fst))).prodMk
        measurable_snd)

/-- The finite-branch sampled active field has the exact reworded law,
conditional on the same sampled event used for the ambient field. -/
theorem sampled_active_given {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready)
    {test : Stage → ℝ≥0∞} (htest : Measurable test)
    (hRule : ∀ a b (t : ℝ≥0), Stage.readAt a t=Stage.readAt b t →
      (test a≤(t:ℝ≥0∞) ↔ test b≤(t:ℝ≥0∞))) :
    let Z := event k w test
    let Q := (w.field k).restrict {g | cap k w test g≠⊤}
    Given Q Z (fun g => readActive k (Z g,g)) (fun e => (wordRead w e).field k) ∧
      (∀ᵐ g ∂Q, readActive k (Z g,g) = (sample k w g).active k g (cap k w test g).toNNReal) := by
  obtain ⟨e,X,h,hCC,hpair,hlaw⟩ := N4_1.coupled_spec hk.1 hw.1
  obtain ⟨hmX,⟨F,B,hC⟩,hfg⟩ := hCC
  let P := e.law
  haveI : IsProbabilityMeasure P := hC.1
  have hh : Measurable h := hC.2.1.2.1
  have hfield : P.map h = w.field k := by
    rw [←N4_1.coupled_snd' hk.1 hw.1,←hlaw,Measure.map_map measurable_snd (hmX.prodMk hh)]
    rfl
  obtain ⟨R,hR,hcan,hread,hGiven⟩ := exists_closed_active_given hk.1 hw hC hmX hfg htest hRule
  have hs := sample_eq_actual hk hw ⟨hpair,hlaw⟩ hfg
  have hRZ := event_eq_actual (test:=test) hs hcan hread
  let Z := event k w test
  let σ := fun ω => min (test (X ω)) (X ω).life
  let S := {ω | σ ω≠⊤}
  let E := {g | cap k w test g≠⊤}
  have hE : MeasurableSet E := measurable_cap k w htest (measurableSet_singleton ⊤).compl
  have hS : MeasurableSet S := (measurableSet_eq_fun
    ((htest.comp hmX).min (PathMeasurable.measurable_life.comp hmX)) measurable_const).compl
  have hSE : S=ᵐ[P] h ⁻¹' E := by
    filter_upwards [hs] with ω hs
    simp [S,E,σ,cap,hs]
  have hQ : (P.restrict S).map h=(w.field k).restrict E := by
    rw [Measure.restrict_congr_set hSE]
    ext A hA
    rw [Measure.map_apply hh hA,Measure.restrict_apply (hh hA),
      ←preimage_inter,←Measure.map_apply hh (hA.inter hE),hfield,Measure.restrict_apply hA]
  have hm : Measurable Z := measurable_event k w htest
  have hA : Measurable fun g => readActive k (Z g,g) :=
    (measurable_readActive k).comp (hm.prodMk measurable_id)
  have hAct : ∀ᵐ ω ∂P.restrict S,
      readActive k (Z (h ω),h ω)=(X ω).active k (h ω) (σ ω).toNNReal := by
    apply (ae_restrict_iff' hS).2
    filter_upwards [hRZ,hread,hfg,hC.2.1.1.2.2.2.2] with ω hz hr hg hp hω
    have hfin : σ ω≠⊤ := hω
    change readActive k (event k w test (h ω),h ω)=_
    rw [←hz]
    unfold readActive
    dsimp only
    rw [hr.1,if_neg hfin]
    change recField k (recOf ((σ ω).toNNReal:ℝ≥0∞)
      (N42_1StageChartCode.driver (RootData.stopped (X ω) (σ ω).toNNReal))) (h ω)=_
    exact N42_1FieldUpdate.field_of_stopped hg.1.1 hp.isForcePath.w_zero _ k _
  have hGiven' := RMk.given_congr hGiven (ae_restrict_of_ae hRZ) (hAct.mono fun _ he => he.symm)
  have hg := N21_1Pair.given_map_of_comp_ae hh (hm.aemeasurable (μ:=(P.restrict S).map h))
    (hA.aemeasurable (μ:=(P.restrict S).map h)) hGiven'
  rw [hQ] at hg
  refine ⟨hg,?_⟩
  have hzero : ∀ᵐ g ∂w.field k, (sample k w g).W 0=0 := by
    rw [←hfield]
    apply (ae_map_iff hh.aemeasurable (measurableSet_eq_fun
      ((N4_1Stage.measurable_W_at 0).comp (measurable_sample k w)) measurable_const)).2
    filter_upwards [hs,hC.2.1.1.2.2.2.2] with ω hs hp
    change (sample k w (h ω)).W 0=0
    rw [hs]
    exact hp.isForcePath.w_zero
  filter_upwards [ae_restrict_of_ae hzero,ae_restrict_mem hE] with g h0 hfin
  have hc := sample_cont k w g
  have hstop := N42_1StoppedRecord.continuous_stopped hc.1.1 hc.1.2 hc.2 (cap k w test g).toNNReal
  have hstage : stage (Z g)=RootData.stopped (sample k w g) (cap k w test g).toNNReal := by
    change N42_1StageCode.decode (N42_1StageCode.encode (retained k w test g)) = _
    rw [retained,if_neg hfin]
    exact N42_1StageCode.decode_encode hstop.1 hstop.2.1 hstop.2.2
  unfold readActive
  dsimp only
  rw [hstage]
  change recField k (recOf (((cap k w test g).toNNReal:ℝ≥0):ℝ≥0∞)
    (N42_1StageChartCode.driver (RootData.stopped (sample k w g) (cap k w test g).toNNReal))) g=_
  exact N42_1FieldUpdate.field_of_stopped hc.1.1 h0 _ k _

end IGBlueprint.Lib.N42_1SampleActive

