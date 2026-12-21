import IGBlueprint.Lib.N4_1DirectedCapacity
import IGBlueprint.Lib.N4_5DriverRead

/-! Borel capacity and driver readings for generated directed paths,
including nonsimple traces and records stopped at finite lifetime. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
open IGBlueprint InteractingSLE.Sec2.Assembly
namespace IGBlueprint.Lib.N4_1DirectedRead
open IGBlueprint.Lib.N2_3 IGBlueprint.Lib.N4_5CapacityRead

private def driverCode (a : Stage) : StageCode :=
  (a.life, enc a.W, fun _ => enc (fun _ => 0), fun _ => enc (fun _ => 0))

private theorem driverCode_measurable : Measurable driverCode :=
  (measurable_drive_life.comp measurable_toDrive).prodMk
    ((measurable_enc_comp fun t => (measurable_drive_W_at t).comp measurable_toDrive).prodMk
      (measurable_const.prodMk measurable_const))

private theorem decode_W_continuous (c : StageCode) : Continuous (decode c).W :=
  continuous_regC c.2.1

private theorem decode_eta_continuous (c : StageCode) : Continuous (decode c).η :=
  StageLaw.continuous_creg _

private theorem decode_W_measurable : Measurable fun c : StageCode => (decode c).W :=
  measurable_decodeDrive_W

private theorem decode_life_measurable : Measurable fun c : StageCode => (decode c).life :=
  measurable_fst

private def rootedCodes : Set StageCode := {c | (decode c).W 0 = 0}

private theorem rootedCodes_measurable : MeasurableSet rootedCodes :=
  measurableSet_eq_fun ((measurable_pi_apply 0).comp decode_W_measurable) measurable_const

private theorem generating_measurable :
    MeasurableSet {c : StageCode | c ∈ rootedCodes ∧
      InteractingSLE.IsGeneratingTrace (decode c).W (decode c).life (decode c).η} := by
  let E := {c : rootedCodes |
    InteractingSLE.IsGeneratingTrace (decode c.1).W (decode c.1).life (decode c.1).η}
  have hE : MeasurableSet E :=
    InteractingSLE.Restart.RetLeaf.measurableSet_isGeneratingTrace
      (fun t => ((measurable_pi_apply t).comp decode_W_measurable).comp measurable_subtype_coe)
      (fun c => decode_W_continuous c.1) (fun c => c.2)
      (decode_life_measurable.comp measurable_subtype_coe)
      (fun t => ((PathMeasurable.measurable_eta_at t).comp measurable_decode).comp measurable_subtype_coe)
      (fun c => decode_eta_continuous c.1)
  have e : {c : StageCode | c ∈ rootedCodes ∧
      InteractingSLE.IsGeneratingTrace (decode c).W (decode c).life (decode c).η} =
      (Subtype.val : rootedCodes → StageCode) '' E := by
    ext c
    constructor
    · rintro ⟨hc, hh⟩
      exact ⟨⟨c, hc⟩, hh, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.2, hq⟩
  rw [e]
  exact (MeasurableEmbedding.subtype_coe rootedCodes_measurable).measurableSet_image.2 hE

private theorem freeze_measurable :
    Measurable fun c : StageCode => StageLaw.frzPath 0 (decode c).life (decode c).W :=
  StageLaw.measurable_reg fun t => (StageLaw.measurable_frzVal 0 t).comp
    (decode_life_measurable.prodMk decode_W_measurable)

private def admissibleCodes : Set StageCode :=
  {c | c = driverCode (decode c) ∧
    c ∈ rootedCodes ∧ InteractingSLE.IsGeneratingTrace (decode c).W (decode c).life (decode c).η ∧
    decode c ∈ PathMeasurable.good ∧
    enc (decode c).W = enc (StageLaw.frzPath 0 (decode c).life (decode c).W)}

private theorem admissibleCodes_measurable : MeasurableSet admissibleCodes := by
  letI : StandardBorelSpace StageCode := standardBorelSpace_stageCode
  have hc := measurableSet_eq_fun measurable_id (driverCode_measurable.comp measurable_decode)
  have hpath := PathMeasurable.measurableSet_good.preimage measurable_decode
  have hf := measurableSet_eq_fun
    (measurable_enc_comp fun t => (measurable_pi_apply t).comp decode_W_measurable)
    (measurable_enc_comp fun t => (measurable_pi_apply t).comp freeze_measurable)
  have e : admissibleCodes =
      {c | c = driverCode (decode c)} ∩
        {c | c ∈ rootedCodes ∧ InteractingSLE.IsGeneratingTrace (decode c).W (decode c).life (decode c).η} ∩
        {c | decode c ∈ PathMeasurable.good} ∩
        {c | enc (decode c).W = enc (StageLaw.frzPath 0 (decode c).life (decode c).W)} := by
    ext c
    simp only [admissibleCodes, mem_ofPred_eq, mem_inter_iff]
    tauto
  rw [e]
  exact ((hc.inter generating_measurable).inter hpath).inter hf

private theorem generated_decode {c : StageCode} (hc : c ∈ admissibleCodes) :
    (decode c).generated := by
  apply StageLaw.generated_ctrace hc.2.2.1 (decode_W_continuous c) hc.2.1
  intro hl
  have hh := PathMeasurable.tendsto_of_good hc.2.2.2.1
  rw [Stage.endPoint, ite_eq_left hl] at hh
  exact N2_8Transfer.tendsto_norm_of_pole hh

private theorem frzPath_eq_of_agree {L : ℝ≥0∞} {f g : ℝ≥0 → ℝ}
    (he : EqOn f g {t : ℝ≥0 | (t : ℝ≥0∞) < L}) :
    StageLaw.frzPath 0 L f = StageLaw.frzPath 0 L g := by
  unfold StageLaw.frzPath
  congr 1
  funext t
  unfold StageLaw.frzVal
  by_cases h0 : L = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
  by_cases ht : (t : ℝ≥0∞) < L
  · simp only [ite_eq_right h0, ite_eq_left ht, he ht]
  · simp only [ite_eq_right h0, ite_eq_right ht, StageLaw.endVal]
    congr 1
    funext n
    exact he (StageLaw.dB_lt_of_ne h0 n)

private theorem admissible_driver_unique {a b : StageCode} (ha : a ∈ admissibleCodes)
    (hb : b ∈ admissibleCodes) (he : (decode a).path = (decode b).path) : a = b := by
  have hA := generated_decode ha
  have hB := generated_decode hb
  obtain ⟨hl, hη⟩ := N4_1.directed_life_eta_eq_of_path_eq hA hB
    (decode_W_continuous a) (decode_W_continuous b) ha.2.1 hb.2.1 he
  have hW := driver_eq_before_end hA hB (decode_W_continuous a) (decode_W_continuous b)
    ha.2.1 hb.2.1 hl hη
  have hf (c : StageCode) (hc : c ∈ admissibleCodes) :
      (decode c).W = StageLaw.frzPath 0 (decode c).life (decode c).W := by
    calc (decode c).W = regC (enc (decode c).W) := (regC_enc (decode_W_continuous c)).symm
      _ = regC (enc (StageLaw.frzPath 0 (decode c).life (decode c).W)) :=
        congrArg regC hc.2.2.2.2
      _ = _ := regC_enc (StageLaw.continuous_frzPath _ _ _)
  have hW' : (decode a).W = (decode b).W := by
    calc (decode a).W = StageLaw.frzPath 0 (decode a).life (decode a).W := hf a ha
      _ = StageLaw.frzPath 0 (decode a).life (decode b).W := frzPath_eq_of_agree hW
      _ = (decode b).W := by rw [hl, ← hf b hb]
  have e : driverCode (decode a) = driverCode (decode b) := by
    unfold driverCode
    rw [hl, hW']
  exact ha.1.trans (e.trans hb.1.symm)


private theorem code_of_generated {a : Stage} (ha : a.generated)
    (hw : Continuous a.W) (hw0 : a.W 0=0)
    (hfr : ∀ t : ℝ≥0, a.life≤t → a.W t=a.W a.life.toNNReal) :
    driverCode a ∈ admissibleCodes ∧ (decode (driverCode a)).path = a.path ∧
      (decode (driverCode a)).W = a.W ∧ (decode (driverCode a)).η = a.η := by
  let b := decode (driverCode a)
  have hW : b.W = a.W := regC_enc hw
  have hl : b.life = a.life := rfl
  have hηa : StageLaw.ctrace a.toDrive=a.η := by
    have hdt : (InteractingSLE.LP.drivingTrace (a.life, a.W)).2 =
        fun t : ℝ≥0 => a.η (min (t : ℝ≥0∞) a.life).toNNReal :=
      congrArg Prod.snd (InteractingSLE.LP.drivingTrace_eq ha.1 hw.continuousOn hw0 fun _ _ => rfl)
    unfold StageLaw.ctrace
    rw [hdt, StageLaw.creg_eq (InteractingSLE.Exist.continuous_trace_min ha.1.2.1)]
    funext t
    exact eta_min ha t
  have hη : b.η = a.η := by
    calc b.η = StageLaw.ctrace b.toDrive := rfl
      _ = StageLaw.ctrace a.toDrive := by unfold StageLaw.ctrace; rw [show b.toDrive.life = a.toDrive.life from hl,
          show b.toDrive.W = a.toDrive.W from hW]
      _ = a.η := hηa
  have hbg : b.generated := by
    unfold Stage.generated
    rw [hW, hl, hη]
    exact ha
  have he : b.path = a.path := by
    unfold Stage.path Stage.fromTime Stage.endPoint
    simp only [hl, hη]
  have hf : StageLaw.frzPath 0 b.life b.W = b.W := by
    rw [hW, hl]
    exact frzPath_of_frozen hw hfr (fun _ => hw0) (fun _ _ => rfl)
  refine ⟨⟨?_, ?_, hbg.1, PathMeasurable.good_of_generated hbg, congrArg enc hf.symm⟩, he, hW, hη⟩
  · change driverCode a = driverCode b
    unfold driverCode
    rw [hl, hW]
  · change b.W 0 = 0
    rw [hW]
    exact hw0

/-- The Borel domain of generated directed curves carries their exact
finite or infinite capacity trace and frozen driver. Force labels are
unneeded for this reading. -/
theorem exists_directed_stage_read :
    ∃ (G : Set Curve) (R : Curve → Stage), MeasurableSet G ∧ Measurable R ∧
      (∀ c, Continuous (R c).W ∧ Continuous (R c).η) ∧
      (∀ c∈G, (R c).generated ∧ (R c).W 0=0 ∧ (R c).path=c) ∧
      ∀ a : Stage, a.generated → Continuous a.W → a.W 0=0 →
        (∀ t : ℝ≥0, a.life≤t → a.W t=a.W a.life.toNNReal) →
        a.path∈G ∧ (R a.path).life=a.life ∧ (R a.path).W=a.W ∧ (R a.path).η=a.η := by
  let f : StageCode → Curve := fun c => Curve.ofRaw (PathMeasurable.raw (decode c))
  have hfm : Measurable f := PathMeasurable.measurable_path'.comp measurable_decode
  have hi : InjOn f admissibleCodes := by
    intro a ha b hb he
    have ep : (decode a).path = (decode b).path := by
      rw [PathMeasurable.path_eq_raw ha.2.2.2.1, PathMeasurable.path_eq_raw hb.2.2.2.1]
      exact he
    exact admissible_driver_unique ha hb ep
  haveI : StandardBorelSpace StageCode := standardBorelSpace_stageCode
  let F : admissibleCodes → Curve := f ∘ Subtype.val
  have hF : MeasurableEmbedding F := by
    refine ⟨injOn_iff_injective.1 hi, hfm.comp measurable_subtype_coe, fun A hA => ?_⟩
    have hAm := (MeasurableEmbedding.subtype_coe admissibleCodes_measurable).measurableSet_image.2 hA
    have h := hAm.image_of_measurable_injOn hfm (hi.mono (Subtype.coe_image_subset _ _))
    rwa [← image_comp] at h
  obtain ⟨R, hR, hcomp⟩ := hF.exists_measurable_extend
    (g := ((↑) : admissibleCodes → StageCode)) measurable_subtype_coe
    (fun _ => inferInstance : Curve → Nonempty StageCode)
  let G := F '' univ
  have hG : MeasurableSet G := hF.measurableSet_image.2 MeasurableSet.univ
  refine ⟨G,decode ∘ R,hG,measurable_decode.comp hR,
    fun c => ⟨decode_W_continuous _,decode_eta_continuous _⟩,?_,?_⟩
  · rintro z ⟨c,_,rfl⟩
    have hRc : R (F c)=c.1 := congrFun hcomp c
    change (decode (R (F c))).generated ∧ (decode (R (F c))).W 0=0 ∧
      (decode (R (F c))).path=F c
    rw [hRc]
    exact ⟨generated_decode c.2,c.2.2.1,PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated (generated_decode c.2))⟩
  · intro a ha hw hw0 hfr
    obtain ⟨hc,he,hW,hη⟩ := code_of_generated ha hw hw0 hfr
    let c : admissibleCodes := ⟨driverCode a,hc⟩
    have hFc : F c=a.path := (PathMeasurable.path_eq_raw hc.2.2.2.1).symm.trans he
    have hcR : R a.path=driverCode a := by rw [← hFc]; exact congrFun hcomp c
    refine ⟨⟨c,mem_univ _,hFc⟩,?_,?_,?_⟩
    · change (decode (R a.path)).life=a.life
      rw [hcR]
      rfl
    · change (decode (R a.path)).W=a.W
      rwa [hcR]
    · change (decode (R a.path)).η=a.η
      rwa [hcR]

/-- A common Borel reading of the complete capacity lifetime and
the frozen driver from any genuinely generated directed path. -/
theorem exists_directed_driver_read :
    ∃ R : Curve → ℝ≥0∞ × (ℝ≥0 → ℝ), Measurable R ∧
      (∀ c, Continuous (R c).2) ∧
      ∀ a : Stage, a.generated → Continuous a.W → a.W 0=0 →
        (∀ t : ℝ≥0, a.life≤t → a.W t=a.W a.life.toNNReal) →
        R a.path = (a.life,a.W) := by
  obtain ⟨G,R,hG,hR,hc,hgood,he⟩ := exists_directed_stage_read
  have hm : Measurable (fun c => (R c).toDrive) := measurable_toDrive.comp hR
  refine ⟨fun c => ((R c).life,(R c).W),
    (measurable_drive_life.comp hm).prodMk (measurable_pi_iff.2 fun t => (measurable_drive_W_at t).comp hm),
    fun c => (hc c).1,?_⟩
  intro a ha hw h0 hf
  obtain ⟨_,hL,hW,_⟩ := he a ha hw h0 hf
  exact Prod.ext hL hW

end IGBlueprint.Lib.N4_1DirectedRead

#print axioms IGBlueprint.Lib.N4_1DirectedRead.exists_directed_stage_read
#print axioms IGBlueprint.Lib.N4_1DirectedRead.exists_directed_driver_read
