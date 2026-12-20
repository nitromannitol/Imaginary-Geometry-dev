import IGBlueprint.Lib.N29_4CanonicalStage
import IGBlueprint.Lib.N29_4CollapseRead
import InteractingSLE.Spec.Restart.RetLeafTraceBorel

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N29_4
open IGBlueprint InteractingSLE

/-- Generating-trace regularity is a measurable test on the canonical
continuous reconstruction of a capacity driver. -/
def canonicalGenerates (w : Word) : Set (ℝ≥0 → ℝ) :=
  {W | (StageLaw.reg W) 0 = 0 ∧ IsGeneratingTrace (StageLaw.reg W) ⊤ (canonicalStage w W).η}

theorem measurableSet_canonicalGenerates (w : Word) : MeasurableSet (canonicalGenerates w) := by
  let f := fun (t : ℝ≥0) (W : ℝ≥0 → ℝ) => StageLaw.reg W t-StageLaw.reg W 0
  have hr : Measurable (StageLaw.reg : (ℝ≥0 → ℝ) → ℝ≥0 → ℝ) :=
    StageLaw.measurable_reg (X := fun t (W : ℝ≥0 → ℝ) => W t) fun t => measurable_pi_apply t
  have hm (t : ℝ≥0) : Measurable (f t) := ((measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) t).comp hr).sub ((measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) 0).comp hr)
  have hfc (W : ℝ≥0 → ℝ) : Continuous (f · W) := (StageLaw.continuous_reg W).sub continuous_const
  have hz (W : ℝ≥0 → ℝ) : f 0 W = 0 := sub_self _
  have hηm (t : ℝ≥0) : Measurable fun W => (canonicalStage w W).η t :=
    (measurable_pi_apply t).comp (((comap_measurable (fun a : Stage => (a.toDrive,a.η,decide (Continuous a.η)))).snd.fst.comp (measurable_canonicalStage w)))
  have hηc (W : ℝ≥0 → ℝ) : Continuous (canonicalStage w W).η := StageLaw.continuous_creg _
  have hmeas := Restart.RetLeaf.measurableSet_isGeneratingTrace hm hfc hz (measurable_const : Measurable (fun _ : ℝ≥0 → ℝ => (⊤:ℝ≥0∞))) hηm hηc
  have he : canonicalGenerates w = {W | StageLaw.reg W 0 = 0} ∩ {W | IsGeneratingTrace (f · W) ⊤ (canonicalStage w W).η} := by
    ext W
    change (StageLaw.reg W 0 = 0 ∧ IsGeneratingTrace (StageLaw.reg W) ⊤ _) ↔ _
    simp only [mem_inter_iff,mem_setOf_eq]
    refine and_congr_right fun h => ?_
    have hf : (f · W) = StageLaw.reg W := funext fun t => by simp [f,h]
    rw [hf]
  rw [he]
  exact (measurableSet_eq_fun ((measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) 0).comp hr) measurable_const).inter hmeas

/-- The canonical reconstruction of the full reference driver generates
its Loewner hulls almost surely. -/
theorem ae_canonicalGenerates {q : ℝ} (hq : 0 < q) {w : Word} (hw : w.legal) {ν : Measure Drive}
    (hν : ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (F : Filtration ℝ≥0 mΩ)
      (X : Ω → Drive) B, Evolves q w P F X B → P.map (fun x => (X x).killed w) = ν) :
    ∀ᵐ W ∂ν.map Drive.W, W ∈ canonicalGenerates w := by
  obtain ⟨e,Y,hR,hYm,hYlaw⟩ := Classical.epsilon_spec (StageLaw.exists_isStageLaw hq hw.1)
  have htop := N61_1.life_eq_top_of_legal hw hR
  obtain ⟨hYm',⟨F,B,hEv⟩,hG⟩ := hR
  have htr := N2_1.ae_reciprocal_transports hEv
  have h0 := hEv.2.2.2.2.2
  rw [←hν _ _ _ _ _ _ hEv,AEMeasurable.map_map_of_aemeasurable measurable_driveW.aemeasurable
    (N2_1.aemeasurable_killed hq hEv)]
  refine (ae_map_iff (measurable_driveW.aemeasurable.comp_aemeasurable (N2_1.aemeasurable_killed hq hEv))
    (measurableSet_canonicalGenerates w)).2 ?_
  filter_upwards [hG,htop,htr,h0] with x hg ht ht' hpath
  have hkill : ((Y x).toDrive.killed w).W = (Y x).W := by
    funext t; simp [Drive.killed,ht]
  change ((Y x).toDrive.killed w).W ∈ canonicalGenerates w
  rw [hkill]
  have hcan := canonicalStage_eq hg.1 ht hg.2 ht'.2 hpath.1
  change (StageLaw.reg (Y x).W) 0 = 0 ∧ IsGeneratingTrace (StageLaw.reg (Y x).W) ⊤ (canonicalStage w (Y x).W).η
  rw [StageLaw.reg_eq hg.1.1,hcan,←ht]
  exact ⟨hpath.1,hg.2.1⟩

end IGBlueprint.Lib.N29_4
