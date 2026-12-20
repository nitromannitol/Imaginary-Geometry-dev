import IGBlueprint.Lib.N4_5CapacityRead
import IGBlueprint.Lib.N4_5CompactObservation
import IGBlueprint.Lib.N2_3Code
import InteractingSLE.Spec.Restart.RetLeafTraceBorel

/-! A Borel reading of the lifetime and frozen driver from a directed chord, valid for finite
as well as infinite lifetime. Only the driver code is read; the force coordinates may be
recovered from the driving flow. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
open IGBlueprint InteractingSLE.Sec2.Assembly

namespace IGBlueprint.Lib.N4_5DriverRead

open IGBlueprint.Lib.N2_3 IGBlueprint.Lib.N4_5CapacityRead

/-- Injectivity of a continuous path up to a measurable lifetime is a measurable condition.
Compact pairs of separated times inside the lifetime form countably many tests. -/
theorem measurableSet_injective_before {Ω : Type} [MeasurableSpace Ω] {η : Ω → ℝ≥0 → ℂ}
    (hc : ∀ ω, Continuous (η ω)) (hm : ∀ t, Measurable fun ω => η ω t)
    {ζ : Ω → ℝ≥0∞} (hζ : Measurable ζ) :
    MeasurableSet {ω | InjOn (η ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω}} := by
  let K (t : ℝ≥0) (j : ℕ) : Set (ℝ≥0 × ℝ≥0) :=
    (Icc 0 t ×ˢ Icc 0 t) ∩ {u | (1 : ℝ) / ((j : ℝ) + 1) ≤ dist u.1 u.2}
  have hK (t : ℝ≥0) (j : ℕ) : IsCompact (K t j) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  have htest (t : ℝ≥0) (j : ℕ) :
      MeasurableSet {ω | ∃ u ∈ K t j, η ω u.1 = η ω u.2} := by
    have h := N4_5CompactObservation.measurableSet_exists_le_compact (hK t j)
      (f := fun ω u => dist (η ω u.1) (η ω u.2))
      (fun ω => (((hc ω).comp continuous_fst).dist
        ((hc ω).comp continuous_snd)).continuousOn)
      (fun x _ => (hm x.1).dist (hm x.2)) (r := fun _ => 0) measurable_const
    simpa only [dist_le_zero] using h
  have e : {ω | InjOn (η ω) {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω}} =
      ⋂ n : ℕ, ⋂ k : ℕ, ⋂ j : ℕ, {ω | (dyad n k : ℝ≥0∞) < ζ ω →
        ¬ ∃ u ∈ K (dyad n k) j, η ω u.1 = η ω u.2} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · rintro h n k j hζ' ⟨u, hu, he⟩
      have h1 : (u.1 : ℝ≥0∞) < ζ ω := (ENNReal.coe_le_coe.2 hu.1.1.2).trans_lt hζ'
      have h2 : (u.2 : ℝ≥0∞) < ζ ω := (ENNReal.coe_le_coe.2 hu.1.2.2).trans_lt hζ'
      have hv := h h1 h2 he
      have hp : (0 : ℝ) < 1 / ((j : ℝ) + 1) := by positivity
      have hsep : 1 / ((j : ℝ) + 1) ≤ dist u.1 u.2 := hu.2
      rw [hv, dist_self] at hsep
      exact hp.not_ge hsep
    · intro h s hs t ht he
      by_contra hne
      have hmax : ((max s t : ℝ≥0) : ℝ≥0∞) < ζ ω := by
        rw [ENNReal.coe_max, max_lt_iff]
        exact ⟨hs, ht⟩
      obtain ⟨n, k, htime, hlife⟩ := exists_dyad_btwn hmax
      obtain ⟨j, hj⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      exact h n k j hlife ⟨(s,t),
        ⟨⟨⟨zero_le, (le_max_left _ _).trans htime.le⟩,
          ⟨zero_le, (le_max_right _ _).trans htime.le⟩⟩, hj.le⟩, he⟩
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun k =>
    MeasurableSet.iInter fun j => ?_
  have he : {ω | (dyad n k : ℝ≥0∞) < ζ ω →
      ¬ ∃ u ∈ K (dyad n k) j, η ω u.1 = η ω u.2} =
      {ω | (dyad n k : ℝ≥0∞) < ζ ω}ᶜ ∪
        {ω | ∃ u ∈ K (dyad n k) j, η ω u.1 = η ω u.2}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff]
    exact imp_iff_not_or
  rw [he]
  exact (measurableSet_lt measurable_const hζ).compl.union (htest _ _).compl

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
    InjOn (decode c).η {t : ℝ≥0 | (t : ℝ≥0∞) < (decode c).life} ∧
    enc (decode c).W = enc (StageLaw.frzPath 0 (decode c).life (decode c).W)}

private theorem admissibleCodes_measurable : MeasurableSet admissibleCodes := by
  letI : StandardBorelSpace StageCode := standardBorelSpace_stageCode
  have hc := measurableSet_eq_fun measurable_id (driverCode_measurable.comp measurable_decode)
  have hpath := PathMeasurable.measurableSet_good.preimage measurable_decode
  have hinj := measurableSet_injective_before decode_eta_continuous
    (fun t => (PathMeasurable.measurable_eta_at t).comp measurable_decode) decode_life_measurable
  have hf := measurableSet_eq_fun
    (measurable_enc_comp fun t => (measurable_pi_apply t).comp decode_W_measurable)
    (measurable_enc_comp fun t => (measurable_pi_apply t).comp freeze_measurable)
  have e : admissibleCodes =
      {c | c = driverCode (decode c)} ∩
        {c | c ∈ rootedCodes ∧ InteractingSLE.IsGeneratingTrace (decode c).W (decode c).life (decode c).η} ∩
        {c | decode c ∈ PathMeasurable.good} ∩
        {c | InjOn (decode c).η {t : ℝ≥0 | (t : ℝ≥0∞) < (decode c).life}} ∩
        {c | enc (decode c).W = enc (StageLaw.frzPath 0 (decode c).life (decode c).W)} := by
    ext c
    simp only [admissibleCodes, mem_ofPred_eq, mem_inter_iff]
    tauto
  rw [e]
  exact (((hc.inter generating_measurable).inter hpath).inter hinj).inter hf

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
  obtain ⟨hl, hη⟩ := life_eta_eq_of_path_eq hA hB ha.2.2.2.2.1 hb.2.2.2.2.1
    (decode_W_continuous a) (decode_W_continuous b) ha.2.1 hb.2.1 he
  have hW := driver_eq_before_end hA hB (decode_W_continuous a) (decode_W_continuous b)
    ha.2.1 hb.2.1 hl hη
  have hf (c : StageCode) (hc : c ∈ admissibleCodes) :
      (decode c).W = StageLaw.frzPath 0 (decode c).life (decode c).W := by
    calc (decode c).W = regC (enc (decode c).W) := (regC_enc (decode_W_continuous c)).symm
      _ = regC (enc (StageLaw.frzPath 0 (decode c).life (decode c).W)) :=
        congrArg regC hc.2.2.2.2.2
      _ = _ := regC_enc (StageLaw.continuous_frzPath _ _ _)
  have hW' : (decode a).W = (decode b).W := by
    calc (decode a).W = StageLaw.frzPath 0 (decode a).life (decode a).W := hf a ha
      _ = StageLaw.frzPath 0 (decode a).life (decode b).W := frzPath_eq_of_agree hW
      _ = (decode b).W := by rw [hl, ← hf b hb]
  have e : driverCode (decode a) = driverCode (decode b) := by
    unfold driverCode
    rw [hl, hW']
  exact ha.1.trans (e.trans hb.1.symm)

private theorem code_of_regular {w : Word} {a : Stage} (ha : Regular w a)
    (hs : N2_8.SimpleStage a) :
    driverCode a ∈ admissibleCodes ∧ (decode (driverCode a)).path = a.path ∧
      (decode (driverCode a)).W = a.W := by
  let b := decode (driverCode a)
  have hW : b.W = a.W := regC_enc ha.1.1
  have hl : b.life = a.life := rfl
  have hη : b.η = a.η := by
    calc b.η = StageLaw.ctrace b.toDrive := rfl
      _ = StageLaw.ctrace a.toDrive := by unfold StageLaw.ctrace; rw [show b.toDrive.life = a.toDrive.life from hl,
          show b.toDrive.W = a.toDrive.W from hW]
      _ = a.η := ctrace_eq ha
  have hbg : b.generated := by
    unfold Stage.generated
    rw [hW, hl, hη]
    exact ha.2.1
  have he : b.path = a.path := by
    unfold Stage.path Stage.fromTime Stage.endPoint
    simp only [hl, hη]
  have hf : StageLaw.frzPath 0 b.life b.W = b.W := by
    rw [hW, hl]
    exact frzPath_of_frozen ha.1.1 (fun t ht => (ha.1.2.2.2 t ht).1) (fun _ => ha.2.2.1)
      (fun _ _ => rfl)
  refine ⟨⟨?_, ?_, hbg.1, PathMeasurable.good_of_generated hbg, ?_, congrArg enc hf.symm⟩, he, hW⟩
  · change driverCode a = driverCode b
    unfold driverCode
    rw [hl, hW]
  · change b.W 0 = 0
    rw [hW]
    exact ha.2.2.1
  · change InjOn b.η {s : ℝ≥0 | (s : ℝ≥0∞) < b.life}
    rw [hl, hη]
    exact hs.1

/-- A single Borel map reads the lifetime and frozen driver of every regular simple stage,
from its original directed curve. No infinite-lifetime assumption is needed. -/
theorem exists_driver_read :
    ∃ R : Curve → ℝ≥0∞ × (ℝ≥0 → ℝ), Measurable R ∧
      ∀ (w : Word) (a : Stage), Regular w a → N2_8.SimpleStage a → R a.path = (a.life,a.W) := by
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
  refine ⟨fun c => ((R c).1, (decode (R c)).W),
    (measurable_fst.comp hR).prodMk (decode_W_measurable.comp hR), ?_⟩
  intro w a ha hs
  obtain ⟨hc, he, hW⟩ := code_of_regular ha hs
  let c : admissibleCodes := ⟨driverCode a, hc⟩
  have hFc : F c = a.path := (PathMeasurable.path_eq_raw hc.2.2.2.1).symm.trans he
  have hcR : R a.path = driverCode a := by
    rw [← hFc]
    exact congrFun hcomp c
  change ((R a.path).1, (decode (R a.path)).W) = (a.life, a.W)
  rw [hcR]
  exact Prod.ext rfl hW

end IGBlueprint.Lib.N4_5DriverRead
