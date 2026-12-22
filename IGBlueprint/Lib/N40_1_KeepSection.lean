import IGBlueprint.Lib.N40_1_GoodTurn
import IGBlueprint.Lib.N40_1_ObsKernel
import IGBlueprint.Lib.N40_1_RetainedFiber
import IGBlueprint.Lib.N21_2GivenPull

/-! The strong Markov property of one retained switch, at a fixed observation. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N40_1

theorem KeepSection {k : ℝ} (hk : flowing k) (i : Switch) (hi : OwnTest.valid i.2) (r : Obs40)
    (K : Kernel Obs40 HField) [IsMarkovKernel K]
    (hK : ∀ r : Obs40, r.2.1.ordered → K r = r.2.1.field k) :
    let P := (r.2.1.field k).restrict (Prod.mk r ⁻¹' keep40 k i)
    Given P (fun g => next40 k i (r,g)) (fun g => active40 k i (r,g)) K ∧
      ∀ᵐ g ∂P, (next40 k i (r,g)).2.1.ordered := by
  intro P
  obtain ⟨-,-,hkeep,hnext,hact⟩ := KeepRead k i hi
  have hF : Measurable fun g => next40 k i (r,g) := hnext.comp measurable_prodMk_left
  have hG : Measurable fun g => active40 k i (r,g) := hact.comp measurable_prodMk_left
  by_cases hw : (turn40 k i.1 r).ready
  swap
  · have he : Prod.mk r ⁻¹' keep40 k i = ∅ := eq_empty_of_forall_notMem fun g hg => hw hg.1
    have hP : P = 0 := by
      change (r.2.1.field k).restrict _ = 0
      rw [he,Measure.restrict_empty]
    rw [hP]
    refine ⟨⟨hF.aemeasurable,hG.aemeasurable,K.measurable.aemeasurable,
      ae_of_all _ fun _ => inferInstance,fun A B _ _ => by simp⟩,by simp⟩
  set w := turn40 k i.1 r with hwdef
  set U : HField → HField := fun g => field40 k i.1 (r,g) with hUdef
  have hU : Measurable U := (measurable_field40 k i.1).comp measurable_prodMk_left
  have hlaw : w.field k = (r.2.1.field k).map U :=
    N42_1TurnField.field_turn hk.1 r.2.1 r.2.2 i.1
  letI : IsProbabilityMeasure (r.2.1.field k) :=
    N7_3Base.isProbabilityMeasure_word_field hk.1 r.2.1
  let a := fun g => sampleStage (k,w,g)
  let T := fun g => i.2 r.1 (a g)
  let t := fun g => (T g).toNNReal
  let B := {g | 0 < T g ∧ T g < (a g).life ∧ (a g).η (t g) ∈ H}
  let Z := fun g => (RootData.stopped (a g) (t g),(a g).reword w (t g))
  let Y := fun g => (a g).active k g (t g)
  have hfib : NullMeasurableSet B (w.field k) ∧
      Given ((w.field k).restrict B) Z Y (fun y => y.2.field k) :=
    RetainedFiber k hk w hw i hi r.1
  obtain ⟨hB,hgiven⟩ := hfib
  let f : Stage × Word → Obs40 := fun y => (r.1 ++ [(i.1,y.1)],y.2,i.1)
  have hf : Measurable f :=
    (N42_1RecordOperations.measurable_snoc.comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_fst))).prodMk
        (measurable_snd.prodMk measurable_const)
  -- the facts on one regular sample of the turned word
  have hpt : ∀ᵐ g ∂w.field k, N42_1GeomCarrier.Good k (w,a g) ∧
      (g ∈ B → ((a g).reword w (t g)).ready) := by
    filter_upwards [N42_1GeomCarrier.ae_sample_good hk hw] with g hg
    refine ⟨hg,fun hgB => ?_⟩
    obtain ⟨-,-,⟨β,hpath⟩,-⟩ := N42_1GeomCarrier.good_spec hg
    have htlife : (t g : ℝ≥0∞) < (a g).life := by
      have h : (t g : ℝ≥0∞) = T g := ENNReal.coe_toNNReal (hgB.2.1.trans_le le_top).ne
      rw [h]
      exact hgB.2.1
    exact N15_1M.ready_reword_of_path hpath htlife
  have hmemB : ∀ᵐ g ∂(w.field k).restrict B, g ∈ B := by
    rw [Measure.restrict_congr_set hB.toMeasurable_ae_eq.symm]
    filter_upwards [ae_restrict_mem (measurableSet_toMeasurable (w.field k) B),
      ae_restrict_of_ae hB.toMeasurable_ae_eq.mem_iff] with g h1 h2
    exact h2.1 h1
  have hord : ∀ᵐ g ∂(w.field k).restrict B, (Z g).2.ordered := by
    filter_upwards [hmemB,ae_restrict_of_ae hpt] with g hg hp
    exact (hp.2 hg).1
  -- the observation is coarsened to the switch observation
  have hcoarse : Given ((w.field k).restrict B) (fun g => f (Z g)) Y K := by
    refine ⟨hf.comp_aemeasurable hgiven.1,hgiven.2.1,K.measurable.aemeasurable,
      ae_of_all _ fun _ => inferInstance,fun A C hA hC => ?_⟩
    have h := hgiven.2.2.2.2 (f ⁻¹' A) C (hf hA) hC
    refine h.trans (lintegral_congr_ae ?_)
    filter_upwards [ae_restrict_of_ae hord] with g hg
    change (Z g).2.field k C = K (f (Z g)) C
    rw [hK (f (Z g)) hg]
  have hBmap : (w.field k).restrict B = ((r.2.1.field k).map U).restrict
      (toMeasurable (w.field k) B) := by
    rw [← hlaw,Measure.restrict_congr_set hB.toMeasurable_ae_eq]
  have hmodel : ∀ᵐ g ∂r.2.1.field k,
      N42_1GeomCarrier.Good k (w,a (U g)) ∧ (U g ∈ B → ((a (U g)).reword w (t (U g))).ready) ∧
        (U g ∈ toMeasurable (w.field k) B ↔ U g ∈ B) := by
    have h : ∀ᵐ g ∂w.field k, (N42_1GeomCarrier.Good k (w,a g) ∧
        (g ∈ B → ((a g).reword w (t g)).ready)) ∧ (g ∈ toMeasurable (w.field k) B ↔ g ∈ B) :=
      hpt.and hB.toMeasurable_ae_eq.mem_iff
    conv at h => arg 2; rw [hlaw]
    exact (ae_of_ae_map hU.aemeasurable h).mono fun g hg => ⟨hg.1.1,hg.1.2,hg.2⟩
  have hread : ∀ᵐ g ∂r.2.1.field k,
      ((r,g) ∈ keep40 k i ↔ U g ∈ B) ∧
      (U g ∈ B → next40 k i (r,g) = f (Z (U g)) ∧ active40 k i (r,g) = Y (U g) ∧
        (next40 k i (r,g)).2.1.ordered) := by
    filter_upwards [hmodel] with g hg
    obtain ⟨hgood,hready,-⟩ := hg
    obtain ⟨hreg,-,-,-⟩ := N42_1GeomCarrier.good_spec hgood
    have hW : Continuous (a (U g)).W := hreg.1.1
    have hV : ∀ s j, Continuous ((a (U g)).V s j) := hreg.1.2.1
    have hη : Continuous (a (U g)).η := N4_3Start.eta_continuous hreg.2.1
    have h0 : (a (U g)).W 0 = 0 := hreg.2.2.1
    have hstage : stage40 k i.1 (r,g) = a (U g) := by
      unfold stage40 N42_1SampleClosed.sample
      exact N42_1StageCode.decode_encode hW hV hη
    have htest : test40 k i (r,g) = T (U g) := by
      unfold test40
      rw [hstage]
    have hiff : (r,g) ∈ keep40 k i ↔ U g ∈ B := by
      change ((turn40 k i.1 r).ready ∧ 0 < test40 k i (r,g) ∧
        test40 k i (r,g) < (stage40 k i.1 (r,g)).life ∧
        (stage40 k i.1 (r,g)).η (test40 k i (r,g)).toNNReal ∈ H) ↔ _
      rw [htest,hstage,← hwdef]
      exact ⟨fun h => h.2,fun h => ⟨hw,h⟩⟩
    refine ⟨hiff,fun hUB => ?_⟩
    have hnx : next40 k i (r,g) = f (Z (U g)) := by
      unfold next40
      rw [htest,hstage,← hwdef]
      dsimp only
      rw [N42_1WordReads.rewordC_eq hreg.1]
    have hac : active40 k i (r,g) = Y (U g) := by
      unfold active40
      rw [htest,hstage]
      exact N62_4.activeCode_eq hW h0
    refine ⟨hnx,hac,?_⟩
    rw [hnx]
    exact (hready hUB).1
  have hPmap : P.map U = (w.field k).restrict B := by
    have he : Prod.mk r ⁻¹' keep40 k i =ᵐ[r.2.1.field k] U ⁻¹' toMeasurable (w.field k) B := by
      filter_upwards [hread,hmodel] with g h1 h2
      exact propext (h1.1.trans h2.2.2.symm)
    rw [hBmap,Measure.restrict_map hU (measurableSet_toMeasurable _ _)]
    change ((r.2.1.field k).restrict _).map U = _
    rw [Measure.restrict_congr_set he]
  have hpull := N21_2.given_pullback (P := P) (U := U) hU.aemeasurable K (hPmap ▸ hcoarse)
  have hae : ∀ᵐ g ∂P, next40 k i (r,g) = f (Z (U g)) ∧ active40 k i (r,g) = Y (U g) ∧
      (next40 k i (r,g)).2.1.ordered := by
    have hmem : ∀ᵐ g ∂P, (r,g) ∈ keep40 k i :=
      ae_restrict_mem (measurable_prodMk_left hkeep)
    filter_upwards [hmem,ae_restrict_of_ae hread] with g hg h
    exact h.2 (h.1.1 hg)
  refine ⟨RMk.given_congr hpull ?_ ?_,hae.mono fun g hg => hg.2.2⟩
  · exact hae.mono fun g hg => hg.1.symm
  · exact hae.mono fun g hg => hg.2.1.symm

end IGBlueprint.Lib.N40_1
