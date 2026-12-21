import IGBlueprint.Lib.N4_5CapacityRead
import IGBlueprint.Lib.N4_5DriverRead
import IGBlueprint.Lib.N4_1Seg
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N1_1Mirror
import InteractingSLE.Spec.Sec7.R5LfReflect
import IGBlueprint.Lib.N4_1LaunchFilledCap
import IGBlueprint.Lib.N4_1Cut
import QuantumZipper.Proofs.Thm14.FromThm13

/-! The directed curve determines the capacity parameter even when
the trace revisits points. A complete prefix cannot match a strictly
earlier live prefix, since the filled hull has strictly increasing
capacity along the live driver. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open IGBlueprint InteractingSLE
namespace IGBlueprint.Lib.N4_1
open IGBlueprint.Lib.N4_5ZF IGBlueprint.Lib.PathMeasurable

private theorem par_le_par {s t : ℝ≥0} (h : s ≤ t) : par s ≤ par t := by
  by_contra hn
  have hlt : par t < par s := lt_of_not_ge hn
  have h' := tm_strictMonoOn ⟨(par t).2.1, par_lt t⟩ ⟨(par s).2.1, par_lt s⟩ hlt
  rw [tm_par, tm_par] at h'
  exact h'.not_ge h

private theorem raw_prefix {a : Stage} (ha : a.generated) (s : ℝ≥0) :
    raw a '' Iic (par s) = pt '' a.track s := by
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' := lt_of_le_of_lt hu (par_lt s)
    have hle := tm_strictMonoOn.monotoneOn ⟨u.2.1, hu'⟩ ⟨(par s).2.1, par_lt s⟩ hu
    rw [tm_par] at hle
    exact ⟨a.η (tm u), ⟨tm u, ⟨zero_le, hle⟩, rfl⟩, (raw_lt ha hu').symm⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨par t, par_le_par ht.2, raw_par ha t⟩

private theorem par_tm {u : unitInterval} (hu : (u : ℝ) < 1) : par (tm u) = u :=
  Subtype.ext (tm_injOn ⟨(par (tm u)).2.1, par_lt _⟩ ⟨u.2.1, hu⟩ (tm_par _))

private theorem capacity_eq_of_track_eq {a b : Stage} (ha : a.generated) (hb : b.generated)
    (hW : Continuous a.W) (hV : Continuous b.W) (hW0 : a.W 0 = 0) (hV0 : b.W 0 = 0)
    {s t : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) (ht : (t : ℝ≥0∞) < b.life)
    (he : a.track s = b.track t) : s = t := by
  let W := fun u : ℝ => a.W u.toNNReal
  let V := fun u : ℝ => b.W u.toNNReal
  have hWc : Continuous W := hW.comp continuous_real_toNNReal
  have hVc : Continuous V := hV.comp continuous_real_toNNReal
  have hW0' : W 0 = 0 := by simpa only [W, Real.toNNReal_zero] using hW0
  have hV0' : V 0 = 0 := by simpa only [V, Real.toNNReal_zero] using hV0
  have hA := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace ha.1 hs
  have hB := Sec7.SideHeight.fwdHull_eq_fillH_of_isGeneratingTrace hb.1 ht
  have he' : (⟨QuantumZipper.fwdHull W s, isHPHull_fwdHull hWc s.coe_nonneg⟩ : HPHull) =
      ⟨QuantumZipper.fwdHull V t, isHPHull_fwdHull hVc t.coe_nonneg⟩ := by
    apply Subtype.ext
    change QuantumZipper.fwdHull W s = QuantumZipper.fwdHull V t
    rw [hA, hB]
    exact congrArg fillH he
  have hcap := congrArg HPHull.hcap he'
  rw [hcap_fwdHull hWc hW0' s.coe_nonneg, hcap_fwdHull hVc hV0' t.coe_nonneg] at hcap
  exact Subtype.ext (show (s : ℝ) = t by linarith only [hcap])

private theorem trace_subset_prefix_of_not_alive {a : Stage} (ha : a.generated)
    {u : unitInterval} (hu : ¬ Alive a u) : a.path.trace ⊆ raw a '' Iic u := by
  rw [path_eq_raw (good_of_generated ha), N4_7Dim.trace_ofRaw]
  rintro _ ⟨v, rfl⟩
  by_cases hv : v ≤ u
  · exact ⟨v, hv, rfl⟩
  have huv := lt_of_not_ge hv
  have hu1 : (u : ℝ) < 1 := lt_of_lt_of_le huv v.2.2
  have huk : a.life ≤ (tm u : ℝ≥0∞) := le_of_not_gt fun h => hu ⟨hu1, h⟩
  have hfin : a.life ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top huk
  refine ⟨u, mem_Iic.2 le_rfl, ?_⟩
  rw [raw_lt ha hu1, ha.2.2.1 (tm u) huk]
  by_cases hv1 : (v : ℝ) < 1
  · have hle := tm_strictMonoOn.monotoneOn ⟨u.2.1, hu1⟩ ⟨v.2.1, hv1⟩ huv.le
    rw [raw_lt ha hv1, ha.2.2.1 (tm v) (huk.trans (ENNReal.coe_le_coe.2 hle))]
  · rw [raw_apply, ite_eq_left (good_of_generated ha)]
    simp only [Stage.fromTime, hv1, Stage.endPoint, hfin, ite_false]

/-- Every strictly pre-lifetime prefix matches at the same pre-lifetime capacity time. -/
theorem directed_eta_eq_before_end {a b : Stage} (ha : a.generated) (hb : b.generated)
    (hW : Continuous a.W) (hV : Continuous b.W) (hW0 : a.W 0 = 0) (hV0 : b.W 0 = 0)
    (he : a.path = b.path)
    {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) :
    (s : ℝ≥0∞) < b.life ∧ a.η s = b.η s := by
  have hraw : Curve.ofRaw (raw a) = Curve.ofRaw (raw b) := by
    rw [← path_eq_raw (good_of_generated ha), ← path_eq_raw (good_of_generated hb), he]
  obtain ⟨v, hv, hprefix⟩ := N24_5.exists_match (matchCost_eq_zero_of_ofRaw_eq hraw) (par s)
  have halive : Alive b v := by
    by_contra hdead
    obtain ⟨R, hRs, hRa⟩ := exists_between hs
    have hRtop : R ≠ ⊤ := ne_top_of_lt hRa
    let t := R.toNNReal
    have htR : (t : ℝ≥0∞) = R := ENNReal.coe_toNNReal hRtop
    have hts : s < t := ENNReal.coe_lt_coe.1 (by rwa [htR])
    have hta : (t : ℝ≥0∞) < a.life := by rwa [htR]
    have hsub : a.track t ⊆ a.track s := by
      intro z hz
      obtain ⟨u,hu,heu⟩ := hz
      have hzTrace : pt z ∈ a.path.trace := by
        rw [path_eq_raw (good_of_generated ha), N4_7Dim.trace_ofRaw]
        exact ⟨par u,(raw_par ha u).trans (congrArg pt heu)⟩
      rw [he] at hzTrace
      have hm := trace_subset_prefix_of_not_alive hb hdead hzTrace
      rw [← hprefix, raw_prefix ha s] at hm
      obtain ⟨y,hy,hey⟩ := hm
      exact (OnePoint.coe_injective hey) ▸ hy
    have hts' : a.track s = a.track t := by
      refine Subset.antisymm ?_ hsub
      exact image_mono (Icc_subset_Icc_right hts.le)
    exact hts.ne (capacity_eq_of_track_eq ha ha hW hW hW0 hW0 hs hta hts')
  have hprefix' := hprefix
  rw [← par_tm halive.1, raw_prefix ha s, raw_prefix hb (tm v)] at hprefix'
  have he' := capacity_eq_of_track_eq ha hb hW hV hW0 hV0 hs halive.2
    (OnePoint.coe_injective.image_injective hprefix')
  rw [raw_lt hb halive.1, raw_par ha, ← he'] at hv
  refine ⟨?_, (OnePoint.coe_injective hv).symm⟩
  rw [he']
  exact halive.2

/-- Equal directed curves of generated stages determine their lifetime and the trace in
the original capacity clock before that lifetime. -/
theorem directed_life_eta_eq_of_path_eq {a b : Stage} (ha : a.generated) (hb : b.generated)
    (hW : Continuous a.W) (hV : Continuous b.W) (hW0 : a.W 0 = 0) (hV0 : b.W 0 = 0)
    (he : a.path = b.path) :
    a.life = b.life ∧ EqOn a.η b.η {s : ℝ≥0 | (s : ℝ≥0∞) < a.life} := by
  have hab {s : ℝ≥0} (hs : (s : ℝ≥0∞) < a.life) :=
    directed_eta_eq_before_end ha hb hW hV hW0 hV0 he hs
  have hba {s : ℝ≥0} (hs : (s : ℝ≥0∞) < b.life) :=
    directed_eta_eq_before_end hb ha hV hW hV0 hW0 he.symm hs
  refine ⟨le_antisymm ?_ ?_, fun _ hs => (hab hs).2⟩
  · by_contra hn
    have hl := lt_of_not_ge hn
    have ht := ENNReal.coe_toNNReal (ne_top_of_lt hl)
    have hf := (hab (s := b.life.toNNReal) (by rwa [ht])).1
    exact (lt_irrefl b.life) (ht ▸ hf)
  · by_contra hn
    have hl := lt_of_not_ge hn
    have ht := ENNReal.coe_toNNReal (ne_top_of_lt hl)
    have hf := (hba (s := a.life.toNNReal) (by rwa [ht])).1
    exact (lt_irrefl a.life) (ht ▸ hf)

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.directed_life_eta_eq_of_path_eq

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

/-! The common directed observation has a measurable forward
map to each launch's actual stopped curve. This retains all
contacts in the directed record. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open IGBlueprint
namespace IGBlueprint.Lib.N4_1

theorem launch_segment_map_spec {N : Nest} (hN : N.valid) {A : Launch} (hA : A.valid N)
    {c : Curve} (h0 : c.start=pt 0) (hc : c.trace⊆closure half) :
    (A.segment N c).trace⊆closure (onSphere N.outer.inside) ∧
      (A.segment N c).map A.embed=c.through (A.embed '' N.inner.edge.trace) := by
  let K := closure (onSphere N.outer.inside)
  let J := A.embed '' closure (onSphere N.inner.inside)
  let V := InverseOn A.embed K
  let d := c.through (A.embed '' N.inner.edge.trace)
  have hd : d.trace⊆J := segment_trace_subset hN hA h0 hc
  have hV : MapsTo V J K := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Classical.epsilon_spec (show ∃ p∈K, A.embed p=A.embed x from
      ⟨x,closure_inner_subset hN hx,rfl⟩)).1
  have hI : EqOn (A.embed ∘ V) id J := by
    rintro _ ⟨x,hx,rfl⟩
    exact (Classical.epsilon_spec (show ∃ p∈K, A.embed p=A.embed x from
      ⟨x,closure_inner_subset hN hx,rfl⟩)).2
  constructor
  · change (d.map V).trace⊆K
    rw [N17_2Chart.map_eq (isCompact_F hN hA) hd (continuousOn_inverseOn hN hA),trace_ofRaw]
    rintro _ ⟨u,rfl⟩
    exact hV (hd (N17_2Chart.rep_mem_trace d u))
  · change (d.map V).map A.embed=d
    rw [N17_2Chart.map_map (isCompact_F hN hA) isClosed_closure.isCompact hd
      (continuousOn_inverseOn hN hA) hV hA.2.2.1,N17_2Chart.map_congr hd hI]
    exact N1_1.map_id d

def launchRecordMap (N : Nest) (A : Launch) (z : Curve) : Curve := by
  classical
  exact if z.trace⊆closure (onSphere N.outer.inside) then z.map A.embed else z

theorem measurable_launchRecordMap {N : Nest} {A : Launch} (hA : A.valid N) :
    Measurable (launchRecordMap N A) := by
  classical
  convert (N17_2Chart.continuousOn_map isClosed_closure.isCompact hA.2.2.1).measurable_piecewise
    continuous_id.continuousOn (N17_2Chart.isClosed_traceIn isClosed_closure).measurableSet using 1
  ext z
  simp [launchRecordMap,Set.piecewise]

theorem launchRecordMap_segment {N : Nest} (hN : N.valid) {A : Launch} (hA : A.valid N)
    {c : Curve} (h0 : c.start=pt 0) (hc : c.trace⊆closure half) :
    launchRecordMap N A (A.segment N c)=c.through (A.embed '' N.inner.edge.trace) := by
  classical
  obtain ⟨hs,hmap⟩ := launch_segment_map_spec hN hA h0 hc
  rw [launchRecordMap,if_pos hs,hmap]

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.launchRecordMap_segment
#print axioms IGBlueprint.Lib.N4_1.measurable_launchRecordMap

/-! The open mapping theorem in the interior and Schwarz reflection
on a real contact give relative half-plane neighborhoods in the
image of a compact buffered chart. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open InteractingSLE QuantumZipper
namespace IGBlueprint.Lib.N4_1

theorem relative_image_halfball {K : Set ℂ} {f : ℂ → ℂ} (hc : ContinuousOn f K)
    (hi : InjOn f K) (hH : MapsTo f (K∩H) H)
    (hR : ∀ z∈K, z.im=0 → (f z).im=0)
    {x : ℂ} (hx : x∈Hbar) {r : ℝ} (hr : 0<r)
    (hK : ball x r ∩ Hbar⊆K) (hd : DifferentiableOn ℂ f (ball x r ∩ H)) :
    ∃ ε>0, ball (f x) ε ∩ H⊆f '' K := by
  have hx' : 0≤x.im := hx
  rcases hx'.eq_or_lt with he|he
  · have hxreal : x=((x.re:ℝ):ℂ) := Complex.ext rfl (by simpa using he.symm)
    rw [hxreal] at hK hd ⊢
    let U := ball (x.re:ℂ) r
    have hsub : H∩U⊆K := fun z hz => hK ⟨hz.2,QuantumZipper.H_subset_Hbar hz.1⟩
    obtain ⟨ε,hε,hball⟩ := Sec7.R5Lift.exists_halfBall_subset_image_of_reflect hr
      (hd.mono (by intro z hz; exact ⟨hz.2,hz.1⟩))
      (hc.mono (by intro z hz; exact hK ⟨hz.2,hz.1⟩))
      (fun z hz h => hR z (hK ⟨hz,show 0≤z.im by rw [h]⟩) h)
      (fun z hz => hH ⟨hsub hz,hz.1⟩) (hi.mono hsub)
    exact ⟨ε,hε,fun z hz => image_mono hsub (hball ⟨hz.2,hz.1⟩)⟩
  · have hB : IsOpen (ball x r∩H) := isOpen_ball.inter isOpen_H
    have hsub : ball x r∩H⊆K := fun z hz => hK ⟨hz.1,QuantumZipper.H_subset_Hbar hz.2⟩
    have ho := QuantumZipper.CA.isOpen_image_of_injOn' hB hd (hi.mono hsub)
    have hmem : f x∈f '' (ball x r∩H) := ⟨x,⟨mem_ball_self hr,he⟩,rfl⟩
    obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 ho _ hmem
    exact ⟨ε,hε,fun z hz => image_mono hsub (hball hz.1)⟩

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.relative_image_halfball

/-! The common image cap is a compact relative neighborhood away
from its physical edge. A reference path stopped at this edge
therefore remains in the exact protected closed cap. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Complex Metric
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint InteractingSLE QuantumZipper

def launchClosedCap (N : Nest) (A : Launch) : Set ℂ :=
  localCoord A.embed '' closure (points N.inner.inside)

def launchCapEdge (N : Nest) (A : Launch) : Set ℂ :=
  value '' (A.embed '' N.inner.edge.trace)

theorem launchClosedCap_pt {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) :
    pt '' launchClosedCap N A=A.embed '' closure (onSphere N.inner.inside) := by
  ext p
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨pt z,map_mem_closure (f := pt) OnePoint.continuous_coe hz (mapsTo_image _ _),
      (launch_inner_pt_closure hN hA hz).symm⟩
  · rintro ⟨z,hz,rfl⟩
    have hn : z≠pole := fun he => hN.1.2.2.2.2.2.2.2 (he ▸ hz)
    rcases z with _ | w
    · exact (hn rfl).elim
    · change pt w∈closure (onSphere N.inner.inside) at hz
      change A.embed (pt w)∈pt '' launchClosedCap N A
      have hw : w∈closure (points N.inner.inside) := by
        rw [OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image]
        exact hz
      exact ⟨localCoord A.embed w,⟨w,hw,rfl⟩,launch_inner_pt_closure hN hA hw⟩

theorem launchCapEdge_subset {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) :
    launchCapEdge N A⊆launchClosedCap N A := by
  rintro _ ⟨_,⟨p,hp,rfl⟩,rfl⟩
  have hpcl : p∈closure (onSphere N.inner.inside) :=
    frontier_subset_closure (frontier_of_valid hN.1 ▸ Or.inl hp)
  have he := embed_eq_pt_value hA (closure_inner_subset hN hpcl)
  have hm : pt (value (A.embed p))∈pt '' launchClosedCap N A := by
    rw [launchClosedCap_pt hN hA,←he]
    exact ⟨p,hpcl,rfl⟩
  exact OnePoint.coe_injective.mem_set_image.1 hm

theorem launchCapEdge_pt {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) :
    pt '' launchCapEdge N A=A.embed '' N.inner.edge.trace := by
  rw [launchCapEdge,image_image]
  have he : EqOn (fun z => pt (value z)) id (A.embed '' N.inner.edge.trace) := by
    rintro _ ⟨p,hp,rfl⟩
    have hpcl : p∈closure (onSphere N.inner.inside) :=
      frontier_subset_closure (frontier_of_valid hN.1 ▸ Or.inl hp)
    exact (embed_eq_pt_value hA (closure_inner_subset hN hpcl)).symm
  rw [he.image_eq,image_id]

theorem isCompact_launchCapEdge {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) :
    IsCompact (launchCapEdge N A) := by
  have hpcl : N.inner.edge.trace⊆closure (onSphere N.inner.inside) :=
    fun p hp => frontier_subset_closure (frontier_of_valid hN.1 ▸ Or.inl hp)
  have hK := (isCompact_trace N.inner.edge).image_of_continuousOn (hA.2.2.1.mono (hpcl.trans (closure_inner_subset hN)))
  refine hK.image_of_continuousOn ?_
  intro z hz
  have he : z≠pole := by
    obtain ⟨p,hp,rfl⟩ := hz
    exact fun h => hA.2.2.2.2.2.1 ⟨p,closure_inner_subset hN (hpcl hp),h⟩
  rcases z with _ | w
  · exact (he rfl).elim
  · exact (N1_1.continuousAt_value w).continuousWithinAt

theorem launch_cap_local_ball {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N)
    {z : ℂ} (hz : z∈launchClosedCap N A) (he : z∉launchCapEdge N A) :
    ∃ δ>0, ball z δ∩Hbar⊆launchClosedCap N A := by
  have hz' : pt z∈A.embed '' closure (onSphere N.inner.inside) := by
    rw [← launchClosedCap_pt hN hA]
    exact ⟨z,hz,rfl⟩
  have he' : pt z∉A.embed '' N.inner.edge.trace := by
    rw [← launchCapEdge_pt hN hA]
    exact fun h => he (OnePoint.coe_injective.mem_set_image.1 h)
  obtain ⟨V,hV,hzV,hsub⟩ := hloc_launch hN hA _ hz' he'
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.1 (hV.preimage OnePoint.continuous_coe) z hzV
  refine ⟨δ,hδ,fun w hw => OnePoint.coe_injective.mem_set_image.1 ?_⟩
  change pt w∈pt '' launchClosedCap N A
  rw [launchClosedCap_pt hN hA]
  exact hsub ⟨hball hw.1,pt_mem_closure_half hw.2⟩

theorem image_cap_local_ball {C J : Set ℂ} (hC : IsCompact C) (hCH : C⊆Hbar)
    (hJ : J⊆C) {f : ℂ → ℂ} (hfc : ContinuousOn f C) (hfi : InjOn f C)
    (hH : MapsTo f (C∩H) H) (hR : ∀ z∈C, z.im=0 → (f z).im=0)
    (hd : DifferentiableOn ℂ f (C∩H))
    (hloc : ∀ z∈C, z∉J → ∃ δ>0, ball z δ∩Hbar⊆C) :
    ∀ y∈f '' C, y∉f '' J → ∃ ε>0, ball y ε∩Hbar⊆f '' C := by
  rintro _ ⟨x,hx,rfl⟩ hne
  obtain ⟨δ,hδ,hball⟩ := hloc x hx (fun h => hne ⟨x,h,rfl⟩)
  obtain ⟨ε,hε,himg⟩ := relative_image_halfball hfc hfi hH hR (hCH hx) hδ hball
    (hd.mono fun z hz => ⟨hball ⟨hz.1,QuantumZipper.H_subset_Hbar hz.2⟩,hz.2⟩)
  refine ⟨ε,hε,?_⟩
  intro z hz
  have hzH : z∈closure QuantumZipper.H := by rw [InteractingSLE.closure_H]; exact hz.2
  have hzcl : z∈closure (ball (f x) ε∩H) := by
    rw [mem_closure_iff_nhds] at hzH ⊢
    intro U hU
    obtain ⟨w,hw,hH⟩ := hzH (U∩ball (f x) ε) (inter_mem hU (isOpen_ball.mem_nhds hz.1))
    exact ⟨w,hw.1,hw.2,hH⟩
  exact closure_minimal himg (hC.image_of_continuousOn hfc).isClosed hzcl

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.launch_cap_local_ball
#print axioms IGBlueprint.Lib.N4_1.image_cap_local_ball

/-! A directed record stopped at a finite horizon has a Borel
reading of its actual capacity and the continuous stopped driver. -/
set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint IGBlueprint.Lib.N4_1Cut N4_1DirectedRead

def actualStoppedStage (a : Stage) (T : ℝ≥0) : Stage :=
  ⟨⟨fun t => a.W (min T t),fun e i t => a.V e i (min T t),(T:ℝ≥0∞)⟩,stopF a.η T⟩

@[simp] theorem actualStoppedStage_W (a : Stage) (T t : ℝ≥0) :
    (actualStoppedStage a T).W t=a.W (min T t) := rfl

@[simp] theorem actualStoppedStage_life (a : Stage) (T : ℝ≥0) :
    (actualStoppedStage a T).life=T := rfl

theorem generated_actualStoppedStage {a : Stage} (hg : a.generated) (hW : Continuous a.W) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) ≤ a.life) : (actualStoppedStage a t).generated := by
  have hm : Continuous fun u : ℝ≥0 => min t u := continuous_const.min continuous_id
  have hle : ∀ u : ℝ≥0, ((min t u : ℝ≥0) : ℝ≥0∞) ≤ a.life := fun u =>
    (ENNReal.coe_le_coe.2 (min_le_left t u)).trans ht
  refine ⟨⟨?_, ?_, fun s hs => ?_⟩, fun u _ => hg.2.1 _ (hle u), fun u hu => ?_, fun h => ?_⟩
  · show a.η (min t 0) = 0
    rw [min_eq_right (by simp)]
    exact hg.1.1
  · exact (hg.1.2.1.comp_continuous hm hle).continuousOn
  · have hs' : s < t := ENNReal.coe_lt_coe.1 hs
    have hsl : (s : ℝ≥0∞) < a.life := lt_of_lt_of_le (ENNReal.coe_lt_coe.2 hs') ht
    have hcW : Continuous fun r : ℝ => a.W r.toNNReal := hW.comp continuous_real_toNNReal
    have hcW' : Continuous fun r : ℝ => (actualStoppedStage a t).W r.toNNReal :=
      (hW.comp hm).comp continuous_real_toNNReal
    have hH : QuantumZipper.fwdHull (fun r : ℝ => (actualStoppedStage a t).W r.toNNReal) (s : ℝ) =
        QuantumZipper.fwdHull (fun r : ℝ => a.W r.toNNReal) (s : ℝ) := by
      refine QuantumZipper.Thm14FromThm13.fwdHull_eq_of_eqOn hcW' hcW s.2 fun r hr => ?_
      have hr' : r.toNNReal ≤ t := by
        refine (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hs'.le
      show a.W (min t r.toNNReal) = a.W r.toNNReal
      rw [min_eq_right hr']
    have hI : (actualStoppedStage a t).η '' Icc 0 s = a.η '' Icc 0 s := by
      refine image_congr fun u hu => ?_
      show a.η (min t u) = a.η u
      rw [min_eq_right (hu.2.trans hs'.le)]
    show InteractingSLE.IsFilling _ _
    rw [hH, hI]
    exact hg.1.2.2 s hsl
  · have hu' : t ≤ u := ENNReal.coe_le_coe.1 hu
    show a.η (min t u) = a.η (min t ((t : ℝ≥0∞).toNNReal))
    rw [ENNReal.toNNReal_coe, min_eq_left hu', min_self]
  · exact absurd h ENNReal.coe_ne_top

theorem exists_stopped_record_read :
    ∃ R : Curve → ℝ≥0∞ × (ℝ≥0 → ℝ), Measurable R ∧
      (∀ c, Continuous (R c).2) ∧
      ∀ (a : Stage) (T : ℝ≥0), a.generated → Continuous a.W → a.W 0=0 →
        (T:ℝ≥0∞)≤a.life →
        R (stopSt (stopF a.η T) T).path = ((T:ℝ≥0∞),fun t => a.W (min T t)) := by
  obtain ⟨R,hRm,hRc,hR⟩ := exists_directed_driver_read
  refine ⟨R,hRm,hRc,?_⟩
  intro a T hgen hW hw0 hTl
  let s := actualStoppedStage a T
  have hs := generated_actualStoppedStage hgen hW hTl
  have hc : Continuous s.W := hW.comp (continuous_const.min continuous_id)
  have h0 : s.W 0=0 := by simpa [s] using hw0
  have hfr (t : ℝ≥0) (ht : s.life≤t) : s.W t=s.W s.life.toNNReal := by
    have ht' : T≤t := ENNReal.coe_le_coe.1 ht
    simp [s,min_eq_left ht']
  have he : s.path=(stopSt (stopF a.η T) T).path := path_congr rfl rfl
  rw [← he,hR s hs hc h0 hfr]
  rfl

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.exists_stopped_record_read

/-! The domain of finite generated original-coordinate observations
inside the closed cap is Borel, and carries a measurable stage whose
driver and trace remain continuous on the entire closed record. -/
set_option autoImplicit false
noncomputable section
open Set Topology MeasureTheory
open scoped NNReal ENNReal
namespace IGBlueprint.Lib.N4_1
open IGBlueprint N4_1DirectedRead PathMeasurable N4_5ZF

theorem exists_protected_record_reader {N : Nest} {A : Launch} (hN : N.valid) (hA : A.valid N) :
    ∃ (G : Set Curve) (R : Curve → Stage), MeasurableSet G ∧ Measurable R ∧
      (∀ d, Continuous (R d).W ∧ Continuous (R d).η) ∧
      (∀ d∈G, (R d).generated ∧ (R d).W 0=0 ∧ 0<(R d).life ∧ (R d).life≠⊤ ∧
        (R d).path=launchRecordMap N A d ∧
        ∀ t : ℝ≥0, (R d).η t∈launchClosedCap N A) ∧
      ∀ (a : Stage) (d : Curve), a.generated → Continuous a.W → a.W 0=0 →
        0<a.life → a.life≠⊤ → (∀ t : ℝ≥0, a.life≤t → a.W t=a.W a.life.toNNReal) →
        a.path=launchRecordMap N A d → a.path.trace⊆pt '' launchClosedCap N A →
        d∈G ∧ (R d).life=a.life ∧ (R d).W=a.W ∧ (R d).η=a.η := by
  obtain ⟨G₀,R₀,hG₀,hR₀,hc,hgood,he⟩ := exists_directed_stage_read
  let m := launchRecordMap N A
  let R := R₀ ∘ m
  have hm : Measurable m := measurable_launchRecordMap hA
  have hR : Measurable R := hR₀.comp hm
  have hL : Measurable (fun d => (R d).life) :=
    IGBlueprint.Lib.N2_3.measurable_drive_life.comp (IGBlueprint.Lib.N2_3.measurable_toDrive.comp hR)
  let G := m ⁻¹' G₀ ∩ {d | 0<(R d).life} ∩ {d | (R d).life≠⊤} ∩
    {d | (m d).trace⊆pt '' launchClosedCap N A}
  have hK : IsCompact (pt '' launchClosedCap N A) := by
    rw [launchClosedCap_pt hN hA]
    exact isCompact_F hN hA
  have hG : MeasurableSet G := (((hm hG₀).inter (measurableSet_lt measurable_const hL)).inter
    (measurableSet_eq_fun hL measurable_const).compl).inter
    (hm (N17_2Chart.isClosed_traceIn hK.isClosed).measurableSet)
  refine ⟨G,R,hG,hR,fun d => hc _,?_,?_⟩
  · intro d hd
    obtain ⟨hg,hW0,hpath'⟩ := hgood (m d) hd.1.1.1
    have hpath : (R d).path=m d := hpath'
    have hg' : (R d).generated := hg
    refine ⟨hg',hW0,hd.1.1.2,hd.1.2,hpath,?_⟩
    intro t
    have hmem : pt ((R d).η t)∈(R d).path.trace := by
      rw [path_eq_raw (good_of_generated hg'),N4_7Dim.trace_ofRaw]
      exact ⟨par t,raw_par hg' t⟩
    rw [hpath] at hmem
    exact OnePoint.coe_injective.mem_set_image.1 (hd.2 hmem)
  · intro a d ha hW hW0 hpos hfin hfr hpath htrace
    obtain ⟨hG,hl,hW',hη'⟩ := he a ha hW hW0 hfr
    have hm' : m d=a.path := hpath.symm
    have hl' : (R d).life=a.life := by change (R₀ (m d)).life=a.life; rwa [hm']
    have hp' : 0<(R d).life := by rw [hl']; exact hpos
    have hf' : (R d).life≠⊤ := by rw [hl']; exact hfin
    have hG' : m d∈G₀ := by rw [hm']; exact hG
    have ht' : (m d).trace⊆pt '' launchClosedCap N A := by rw [hm']; exact htrace
    refine ⟨⟨⟨⟨hG',hp'⟩,hf'⟩,ht'⟩,hl',?_,?_⟩
    · change (R₀ (m d)).W=a.W
      rwa [hm']
    · change (R₀ (m d)).η=a.η
      rwa [hm']

end IGBlueprint.Lib.N4_1

#print axioms IGBlueprint.Lib.N4_1.exists_protected_record_reader
