import IGBlueprint.Lib.N4_6BankSample
import IGBlueprint.Lib.N15_6
import IGBlueprint.Lib.N6_3Zip
import IGBlueprint.Lib.N5_2Ready

/-!
# Node 27.4: a completed coupling on a standard Borel space

`N4_1.coupled_spec` gives a completed coupling on some experiment, with no regularity of its
sample space. Transferring almost sure facts that are not visibly Borel to the law of the field
needs a standard Borel sample space; the canonical code space has this property.

* `completedCoupling_stageOfC`: the stage read off an optional hull coupling is a completed
  coupling on the same space.
* `exists_standard_coupling`: the coupled law is realized on a standard Borel space.
* `ae_coupled_life`, `ae_coupled_stage`: basic almost sure stage facts for legal words.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N27_4

open IGBlueprint InteractingSLE IGBlueprint.Lib.N2_3 IGBlueprint.Lib.N2_3KK

/-- The frozen stage read off an optional hull coupling is a completed coupling. -/
theorem completedCoupling_stageOfC {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {Ω : Type}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [hP : IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}
    (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h) :
    CompletedCoupling k w P (fun ω => stageOfC w W VL VR ζ ω) h := by
  have hE := hC.1
  set D : Ω → Drive := StageLaw.driveOf w W VL VR ζ with hD
  have hDm : Measurable D := StageLaw.measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  obtain ⟨hEv, hfrz⟩ := StageLaw.evolves_driveOf hk hE
  have hgood : ∀ᵐ ω ∂P, StageLaw.Good k w (fun t => B t ω) (ζ ω) (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) := by
    filter_upwards [hE.2.2.2.2, InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE hk]
      with ω hp hl
    exact StageLaw.mkDrive_good hp fun x hx hT => by
      obtain ⟨a, b, c, hh, -⟩ := hl x hx hT
      exact ⟨a, b, c, hh⟩
  let X : Ω → Stage := fun ω => stageOfC w W VL VR ζ ω
  have hηm : Measurable fun ω => (X ω).η :=
    measurable_ctrace_comp (measurable_pi_iff.2 fun t => (measurable_drive_W_at t).comp hDm)
      (measurable_drive_life.comp hDm)
  have hXm : Measurable X := by
    refine StageLaw.measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hDm.prodMk (hηm.prodMk ?_)
    convert measurable_const (a := true) using 1
    funext ω
    exact decide_eq_true (StageLaw.continuous_creg _)
  have hE' : IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P (usualAugmentation 𝓕 P)
      (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left w i t)
      (fun j t ω => (X ω).toDrive.right w j t) B (fun ω => (X ω).life) := hEv.2
  have hX' := isMeasurableKilledDriving_of (w := w) hDm
  have hC' : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P (usualAugmentation 𝓕 P)
      (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left w i t)
      (fun j t ω => (X ω).toDrive.right w j t) B (fun ω => (X ω).life) h := by
    refine isOptionalHullCoupling_congr hC hE' hX' ?_
    filter_upwards [hgood] with ω hω
    exact ⟨rfl, fun t ht => hω.2.2 t ht⟩
  have hgen : ∀ᵐ ω ∂P, (X ω).generated := by
    have h13 := InteractingSLE.IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace
      (hE := hE') hk hw
    filter_upwards [h13, hfrz, hE'.2.2.2.2] with ω h1 h2 h3
    obtain ⟨-, η₀, hη, hinf⟩ := h1
    exact StageLaw.generated_ctrace hη h2.1 h3.1 hinf
  refine ⟨hXm, ⟨usualAugmentation 𝓕 P, B, hP, hC', hgen.mono fun ω hω => hω.1⟩, ?_⟩
  filter_upwards [hfrz, hgen] with ω h1 h2 using ⟨h1, h2⟩

/-- The coupled law of an ordered word is realized by a completed coupling on a standard Borel
sample space. -/
theorem exists_standard_coupling {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∃ (e : Experiment) (X : e.space → Stage) (h : e.space → HField), StandardBorelSpace e.space ∧
      CompletedCoupling k w e.law X h ∧ HasLawOn e.law (fun ω => (X ω, h ω)) (coupled k w) := by
  obtain ⟨ν, hπ⟩ := Exist.Param12.exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk hw
  let π : Measure (Sec2.Assembly.XCode w.left.length w.right.length ×
    LQGMetric.DistOn upperHalfPlaneOpens) := ν
  haveI : IsProbabilityMeasure π := by unfold π; infer_instance
  let P := Exist.Param12.liftμ.{0} π
  let Ω := ULift.{0} (Sec2.Assembly.XCode w.left.length w.right.length) ×
    LQGMetric.DistOn upperHalfPlaneOpens
  have hstd : StandardBorelSpace Ω := N4_6.standardBorel_lift _ _
  haveI : IsProbabilityMeasure P := by unfold P Exist.Param12.liftμ; infer_instance
  have hC := isOptionalHullCoupling_canon hk hπ
  have hCC := completedCoupling_stageOfC hk hw hC
  have hm := (hCC.1.prodMk hC.2.1).aemeasurable (μ := P)
  have he := isCoupledLaw_unique hk hw
    (Classical.epsilon_spec (exists_isCoupledLaw hk hw)) ⟨⟨Ω, inferInstance, P⟩, _, _, hCC, hm, rfl⟩
  exact ⟨⟨Ω, inferInstance, P⟩, _, _, hstd, hCC, hm, he.symm⟩

/-- A legal word has infinite lifetime almost surely under the coupled law. -/
theorem ae_coupled_life {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.legal) :
    ∀ᵐ p ∂coupled k w, p.1.life = ⊤ := by
  have h := N6_3.ae_life_legal hk hw
  rw [← N15_6.coupled_fst hk hw.1] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

/-- The basic stage facts of a legal word almost surely under the coupled law. -/
theorem ae_coupled_stage {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.legal) :
    ∀ᵐ p ∂coupled k w, p.1.generated ∧ Continuous p.1.W ∧ p.1.W 0 = 0 ∧ p.1.life = ⊤ := by
  filter_upwards [N4_6BankSample.ae_bank_stage hk (N5_2.ready_of_legal hw),
    ae_coupled_life hk.1 hw] with p h1 h2
  exact ⟨h1.1, h1.2.1, h1.2.2.1, h2⟩

end IGBlueprint.Lib.N27_4
