import IGBlueprint.Lib.N14_3Recovery

/-!
# Node 19.4: the driver is a function of the path

The argument of node 14.3 (`N14_3Recovery`) for a general parameter: on the rooted drivers that generate a path to
`∞` the curve map is injective, hence one measurable map `drv` reads the driver of every such stage off its curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N19_4Fin

open IGBlueprint InteractingSLE.Sec2.Assembly
open IGBlueprint.Lib.N14_3 (driver_eq_of_path_eq)

/-- The driver of a code, moved to start at `0`. -/
def rootedDriver (c : PCode) (t : ℝ≥0) : ℝ := N2_3.regC c t - N2_3.regC c 0

theorem rootedDriver_continuous (c : PCode) : Continuous (rootedDriver c) :=
  (N2_3.continuous_regC c).sub continuous_const

theorem rootedDriver_zero (c : PCode) : rootedDriver c 0 = 0 := sub_self _

theorem rootedDriver_measurable (t : ℝ≥0) : Measurable fun c => rootedDriver c t := by
  have h (s : ℝ≥0) : Measurable fun c => N2_3.regC c s := measurable_pi_iff.1 N2_3.measurable_regC s
  exact (h t).sub (h 0)

/-- The drive of a code. -/
def decodedDrive (c : PCode) : Drive := ⟨rootedDriver c, fun _ _ _ => 0, ⊤⟩

/-- The stage of a code. -/
def decodedStage (c : PCode) : Stage := ⟨decodedDrive c, StageLaw.ctrace (decodedDrive c)⟩

theorem decodedStage_measurable : Measurable decodedStage := by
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

/-- The codes of drivers which generate a path to `∞`. -/
def admissibleCodes : Set PCode := {c | c = enc (rootedDriver c) ∧
  InteractingSLE.IsGeneratingTrace (rootedDriver c) ⊤ (decodedStage c).η ∧
  decodedStage c ∈ PathMeasurable.good}

theorem admissibleCodes_measurable : MeasurableSet admissibleCodes := by
  exact (measurableSet_eq_fun measurable_id (N2_3.measurable_enc_comp rootedDriver_measurable)).inter
    ((InteractingSLE.Restart.RetLeaf.measurableSet_isGeneratingTrace rootedDriver_measurable
      rootedDriver_continuous rootedDriver_zero (measurable_const (a := (⊤ : ℝ≥0∞)))
      (fun t => (PathMeasurable.measurable_eta_at t).comp decodedStage_measurable)
      (fun _ => StageLaw.continuous_creg _)).inter
    (PathMeasurable.measurableSet_good.preimage decodedStage_measurable))

theorem generated_decodedStage {c : PCode} (hc : c ∈ admissibleCodes) :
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

/-- The path of an admissible code. -/
def observedPath (c : admissibleCodes) : Curve := Curve.ofRaw (PathMeasurable.raw (decodedStage c))

theorem embedding_observedPath : MeasurableEmbedding observedPath := by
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

theorem decoded_of_stage {a : Stage} (hg : a.generated) (hTop : a.life = ⊤)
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

theorem exists_reader : ∃ Φ : Curve → PCode, Measurable Φ ∧ ∀ c : admissibleCodes, Φ (observedPath c) = c := by
  haveI : StandardBorelSpace PCode := StandardBorelSpace.pi_countable
  obtain ⟨Φ, hΦ, hcomp⟩ := embedding_observedPath.exists_measurable_extend
    (g := ((↑) : admissibleCodes → PCode)) measurable_subtype_coe
    (fun _ => inferInstance : Curve → Nonempty PCode)
  exact ⟨Φ, hΦ, fun c => congrFun hcomp c⟩

/-- The driver read off the curve. -/
def drv (c : Curve) : ℝ≥0 → ℝ := rootedDriver (exists_reader.choose c)

theorem drv_continuous (c : Curve) : Continuous (drv c) := rootedDriver_continuous _

theorem drv_zero (c : Curve) : drv c 0 = 0 := rootedDriver_zero _

theorem drv_measurable (t : ℝ≥0) : Measurable fun c => drv c t :=
  (rootedDriver_measurable t).comp exists_reader.choose_spec.1

/-- **The driver of a stage is read off its curve.** -/
theorem drv_eq {a : Stage} (hg : a.generated) (hTop : a.life = ⊤) (hW : Continuous a.W) (h₀ : a.W 0 = 0) :
    drv a.path = a.W := by
  obtain ⟨c, hpath, hw⟩ := decoded_of_stage hg hTop hW h₀
  rw [← hpath, drv, exists_reader.choose_spec.2 c, hw]

end IGBlueprint.Lib.N19_4Fin
