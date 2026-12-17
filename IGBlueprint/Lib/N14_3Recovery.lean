import IGBlueprint.Lib.N14_3C
import IGBlueprint.Lib.N14_3Capacity
import IGBlueprint.Lib.N2_3Code
import IGBlueprint.Lib.N37_3Stage
import IGBlueprint.Lib.N15_2
import IGBlueprint.Lib.N14_1Pair
import InteractingSLE.Spec.Restart.RetLeafTraceBorel

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N14_3

open IGBlueprint InteractingSLE.Sec2.Assembly

/-- Two rooted infinite generated stages with the same directed curve have the same driver. -/
theorem driver_eq_of_path_eq {a b : Stage} (ha : a.generated) (hb : b.generated)
    (haTop : a.life = ⊤) (hbTop : b.life = ⊤) (hW : Continuous a.W) (hW' : Continuous b.W)
    (h₀ : a.W 0 = 0) (h₀' : b.W 0 = 0) (he : a.path = b.path) : a.W = b.W := by
  have hη := eta_eq_of_path_eq ha hb haTop hbTop hW hW' h₀ h₀' he
  funext t
  have ha' := N37_3Stage.driverOf_eq hW.continuousOn h₀ ha.1
    (show (t : ℝ≥0∞) < a.life by rw [haTop]; exact ENNReal.coe_lt_top)
  have hb' := N37_3Stage.driverOf_eq hW'.continuousOn h₀' hb.1
    (show (t : ℝ≥0∞) < b.life by rw [hbTop]; exact ENNReal.coe_lt_top)
  rw [haTop, hη, ← hbTop, hb'] at ha'
  exact ha'.symm

private def rootedDriver (c : PCode) (t : ℝ≥0) : ℝ := N2_3.regC c t - N2_3.regC c 0

private theorem rootedDriver_continuous (c : PCode) : Continuous (rootedDriver c) :=
  (N2_3.continuous_regC c).sub continuous_const

private theorem rootedDriver_zero (c : PCode) : rootedDriver c 0 = 0 := sub_self _

private theorem rootedDriver_measurable (t : ℝ≥0) : Measurable fun c => rootedDriver c t := by
  have h (s : ℝ≥0) : Measurable fun c => N2_3.regC c s := measurable_pi_iff.1 N2_3.measurable_regC s
  exact (h t).sub (h 0)

private def decodedDrive (c : PCode) : Drive := ⟨rootedDriver c, fun _ _ _ => 0, ⊤⟩

private def decodedStage (c : PCode) : Stage := ⟨decodedDrive c, StageLaw.ctrace (decodedDrive c)⟩

private theorem decodedStage_measurable : Measurable decodedStage := by
  have hW : Measurable rootedDriver := Measurable.of_eval rootedDriver_measurable
  have hdec : Measurable decodedDrive := by
    apply StageLaw.measurable_of_comap
    have he : (fun d : Drive => (d.W, d.V, d.life,
      decide (Continuous d.W ∧ ∀ s i, Continuous (d.V s i)))) ∘ decodedDrive =
      fun c : PCode => (rootedDriver c, (fun _ _ _ => 0 : Side → ℕ → ℝ≥0 → ℝ), (⊤ : ℝ≥0∞), true) := by
      funext c
      simp [decodedDrive, rootedDriver_continuous, continuous_const]
    rw [he]
    exact hW.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_const))
  have hη : Measurable fun c => (decodedStage c).η := N2_3.measurable_ctrace_comp hW measurable_const
  apply StageLaw.measurable_of_comap
  have he : (fun a : Stage => (a.toDrive, a.η, decide (Continuous a.η))) ∘ decodedStage =
      fun c : PCode => (decodedDrive c, (decodedStage c).η, true) := by
    funext c
    change (decodedDrive c, (decodedStage c).η, decide (Continuous (decodedStage c).η)) = _
    rw [decide_eq_true (show Continuous (decodedStage c).η from StageLaw.continuous_creg _)]
  rw [he]
  exact hdec.prodMk (hη.prodMk measurable_const)

private def admissibleCodes : Set PCode := {c | c = enc (rootedDriver c) ∧
  InteractingSLE.IsGeneratingTrace (rootedDriver c) ⊤ (decodedStage c).η ∧
  decodedStage c ∈ PathMeasurable.good}

private theorem admissibleCodes_measurable : MeasurableSet admissibleCodes := by
  exact (measurableSet_eq_fun measurable_id (N2_3.measurable_enc_comp rootedDriver_measurable)).inter
    ((InteractingSLE.Restart.RetLeaf.measurableSet_isGeneratingTrace rootedDriver_measurable
      rootedDriver_continuous rootedDriver_zero (measurable_const (a := (⊤ : ℝ≥0∞)))
      (fun t => (PathMeasurable.measurable_eta_at t).comp decodedStage_measurable)
      (fun _ => StageLaw.continuous_creg _)).inter
    (PathMeasurable.measurableSet_good.preimage decodedStage_measurable))

private theorem generated_decodedStage {c : PCode} (hc : c ∈ admissibleCodes) :
    (decodedStage c).generated := by
  refine ⟨hc.2.1, ?_, ?_, fun _ => ?_⟩
  · exact fun t ht => StageLaw.im_nonneg_of_isGeneratingTrace hc.2.1
      (rootedDriver_continuous c).continuousOn (rootedDriver_zero c) ht
  · intro t ht
    have htop : (⊤ : ℝ≥0∞) ≤ (t : ℝ≥0∞) := ht
    exact (not_le_of_gt ENNReal.coe_lt_top htop).elim
  · have ht := PathMeasurable.tendsto_of_good hc.2.2
    have hend : (decodedStage c).endPoint = pole := by simp [Stage.endPoint, decodedStage, decodedDrive]
    rw [hend] at ht
    exact ht

private def observedPath (c : admissibleCodes) : Curve := Curve.ofRaw (PathMeasurable.raw (decodedStage c))

private theorem embedding_observedPath : MeasurableEmbedding observedPath := by
  let F := fun c : PCode => Curve.ofRaw (PathMeasurable.raw (decodedStage c))
  have hm : Measurable F := PathMeasurable.measurable_path'.comp decodedStage_measurable
  have hi : InjOn F admissibleCodes := by
    intro a ha b hb h
    have he : (decodedStage a).path = (decodedStage b).path := by
      rw [PathMeasurable.path_eq_raw ha.2.2, PathMeasurable.path_eq_raw hb.2.2]
      exact h
    have hd := driver_eq_of_path_eq (generated_decodedStage ha) (generated_decodedStage hb)
      rfl rfl (rootedDriver_continuous a) (rootedDriver_continuous b)
      (rootedDriver_zero a) (rootedDriver_zero b) he
    exact ha.1.trans ((congrArg enc hd).trans hb.1.symm)
  haveI : StandardBorelSpace PCode := StandardBorelSpace.pi_countable
  refine ⟨injOn_iff_injective.1 hi, hm.comp measurable_subtype_coe, fun s hs => ?_⟩
  have hsm : MeasurableSet (((↑) : admissibleCodes → PCode) '' s) :=
    (MeasurableEmbedding.subtype_coe admissibleCodes_measurable).measurableSet_image.2 hs
  have hS := hsm.image_of_measurable_injOn hm (hi.mono (Subtype.coe_image_subset _ _))
  rwa [← image_comp] at hS

private theorem decoded_of_stage {a : Stage} (hg : a.generated) (hTop : a.life = ⊤)
    (hW : Continuous a.W) (h₀ : a.W 0 = 0) :
    ∃ c : admissibleCodes, observedPath c = a.path ∧ rootedDriver c = a.W := by
  let c := enc a.W
  have hw : rootedDriver c = a.W := by
    funext t
    simp [rootedDriver, c, N2_3.regC_enc hW, h₀]
  have hη : (decodedStage c).η = a.η := by
    have hf : (InteractingSLE.LP.drivingTrace (a.life, a.W)).2 =
        fun t : ℝ≥0 => a.η (min (t : ℝ≥0∞) a.life).toNNReal :=
      congrArg Prod.snd (InteractingSLE.LP.drivingTrace_eq hg.1 hW.continuousOn h₀ fun _ _ => rfl)
    rw [hTop] at hf
    simp only [min_eq_left le_top, ENNReal.toNNReal_coe] at hf
    change StageLaw.creg (InteractingSLE.LP.drivingTrace (⊤, rootedDriver c)).2 = a.η
    rw [hw, hf, StageLaw.creg_eq (N4_3Start.eta_continuous hg)]
  have hl : (decodedStage c).life = a.life := hTop.symm
  have hg' : (decodedStage c).generated := by
    have hw' : (decodedStage c).W = a.W := hw
    unfold Stage.generated at hg ⊢
    rw [hw', hη, hl]
    exact hg
  have hc : c ∈ admissibleCodes := by
    refine ⟨?_, hg'.1, PathMeasurable.good_of_generated hg'⟩
    rw [hw]
  refine ⟨⟨c, hc⟩, ?_, hw⟩
  change Curve.ofRaw (PathMeasurable.raw (decodedStage c)) = a.path
  rw [← PathMeasurable.path_eq_raw (PathMeasurable.good_of_generated hg')]
  unfold Stage.path Stage.fromTime Stage.endPoint
  simp only [hη, hl]

/-- One Borel reading recovers the capacity driver from the unparametrized curve for every
positive location of the right mark. This uses a measurable set of rooted driver codes whose
generating traces reach infinity. On this set the curve map is injective. -/
theorem readsDriver : ReadsDriver := by
  haveI : StandardBorelSpace PCode := StandardBorelSpace.pi_countable
  obtain ⟨Φ, hΦ, hcomp⟩ := embedding_observedPath.exists_measurable_extend
    (g := ((↑) : admissibleCodes → PCode)) measurable_subtype_coe
    (fun _ => inferInstance : Curve → Nonempty PCode)
  refine ⟨N2_3.regC ∘ Φ, N2_3.measurable_regC.comp hΦ, fun x hx => ?_⟩
  obtain ⟨e, X, hrun, hlaw⟩ := exists_run hx.le
  have hreg := (run_facts hrun).2.choose_spec.2
  have hlife := N15_2.life_eq_top_of_neg
    (show -2 < ∑ i, min ((wd x).ρL i) 0 by simp [min_eq_right (wd_ρL_nonneg x _)])
    (show -2 < ∑ i, min ((wd x).ρR i) 0 by simp [min_eq_right (wd_ρR_nonneg x _)]) hrun
  have hread : ∀ᵐ ω ∂e.law, Φ (X ω).path = enc (X ω).W := by
    filter_upwards [hrun.2.2, hreg, hlife] with ω hω hcont hTop
    obtain ⟨c, hpath, hw⟩ := decoded_of_stage hω.2 hTop hcont.1 hcont.2.1
    rw [← hpath]
    exact (congrFun hcomp c).trans (c.2.1.trans (congrArg enc hw))
  have hm : AEMeasurable (fun a : Stage => Φ a.path) (stageLaw 2 (wd x)) :=
    hΦ.comp_aemeasurable (PathMeasurable.aemeasurable_path two_pos (ordered_more_one hx.le))
  let ψ := hm.mk (fun a : Stage => Φ a.path)
  have hmEnc : Measurable (fun a : Stage => enc a.W) := N2_3.measurable_enc_comp N37_3Stage.measurable_W_at
  have hP : ∀ᵐ a ∂stageLaw 2 (wd x), ψ a = enc a.W := by
    have hmeas : MeasurableSet {a | ψ a = enc a.W} := measurableSet_eq_fun hm.measurable_mk hmEnc
    have hmk' : ∀ᵐ a ∂e.law.map X, Φ a.path = ψ a := by
      rw [hlaw.2]
      exact hm.ae_eq_mk
    have hmk := ae_of_ae_map (p := fun a : Stage => Φ a.path = ψ a) hlaw.1 hmk'
    have hpush : ∀ᵐ a ∂e.law.map X, ψ a = enc a.W := (ae_map_iff hlaw.1 hmeas).2 (by
      filter_upwards [hread, hmk] with ω hr hmω
      exact hmω.symm.trans hr)
    exact hlaw.2 ▸ hpush
  have hcont : ∀ᵐ a ∂stageLaw 2 (wd x), N37_3Stage.DriveCont a := by
    rw [← hlaw.2, ae_map_iff hlaw.1 N37_3Stage.measurableSet_driveCont]
    filter_upwards [hrun.2.2] with ω hω
    exact ⟨hω.1.1, hω.1.2.1⟩
  filter_upwards [hP, hm.ae_eq_mk, hcont] with a ha he hc
  change N2_3.regC (Φ a.path) = a.W
  exact (congrArg N2_3.regC (he.trans ha)).trans (N2_3.regC_enc hc.1)

/-- Moving the positive right force changes the marginal law of the unparametrized curve. -/
theorem marginals_ne : chordal 2 ((Word.one .right 1 1).more 2 0) ≠
    chordal 2 ((Word.one .right 2 1).more 2 0) :=
  marginals_ne_of readsDriver driversDiffer

/-- The two right marginals differ once the existence and marginal formulas of 14.1 are supplied. -/
theorem n14_3_of_bichord (h : Bichord14) :
    ∃ μ ν, Bichord 2 (.one .right 1 1) μ ∧ Bichord 2 (.one .right 2 1) ν ∧
      μ.map Prod.snd ≠ ν.map Prod.snd :=
  n14_3_of h marginals_ne

/-- The 14.3 conclusion already follows if the two common-field pair laws are bichords. -/
theorem n14_3_of_pairLaws (h₁ : Bichord 2 (.one .right 1 1) (N14_1.pairLaw 2 (.one .right 1 1)))
    (h₂ : Bichord 2 (.one .right 2 1) (N14_1.pairLaw 2 (.one .right 2 1))) :
    ∃ μ ν, Bichord 2 (.one .right 1 1) μ ∧ Bichord 2 (.one .right 2 1) ν ∧
      μ.map Prod.snd ≠ ν.map Prod.snd := by
  refine ⟨_, _, h₁, h₂, ?_⟩
  rw [(N14_1.pair_marginals two_pos (legal_one_right zero_le_one (by norm_num)).1).2,
    (N14_1.pair_marginals two_pos (legal_one_right zero_le_two (by norm_num)).1).2]
  exact marginals_ne

end IGBlueprint.Lib.N14_3
