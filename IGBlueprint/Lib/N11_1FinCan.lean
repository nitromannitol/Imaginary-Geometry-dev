import IGBlueprint.Lib.N11_1FinKer
import IGBlueprint.Lib.N4_6RestartFamily

/-! # Node 11.1: the canonical coupling on a standard Borel space -/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N11_1FinKer

open IGBlueprint IGBlueprint.Lib.N4_1Parts IGBlueprint.Lib.N4_1Kernel IGBlueprint.Lib.N2_3KK
open IGBlueprint.Lib.N4_6 IGBlueprint.Lib.N4_6LandingStop
open InteractingSLE InteractingSLE.Coupling InteractingSLE.Ito InteractingSLE.Exist.Param12
open InteractingSLE.Sec2.Assembly (XCode)

theorem exists_canon {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (_ : StandardBorelSpace Ω) (P : Measure Ω)
      (_ : IsProbabilityMeasure P) (𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (W : ℝ≥0 → Ω → ℝ)
      (VL : Fin w.left.length → ℝ≥0 → Ω → ℝ) (VR : Fin w.right.length → ℝ≥0 → Ω → ℝ)
      (B : ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (h : Ω → HField),
      IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h := by
  obtain ⟨ν, hπ⟩ := exists_canonCond (ρL := w.ρL) (ρR := w.ρR) hk hw
  let π : Measure (XCode w.left.length w.right.length × LQGMetric.DistOn upperHalfPlaneOpens) := ν
  haveI : IsProbabilityMeasure π := by unfold π; infer_instance
  haveI : IsProbabilityMeasure (liftμ.{0} π) := by unfold liftμ; infer_instance
  exact ⟨_, inferInstance, standardBorel_lift _ _, liftμ.{0} π, inferInstance, _, _, _, _, _, _, _,
    isOptionalHullCoupling_canon hk hπ⟩

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} {w : Word} {P : Measure Ω}
  [hP : IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
  {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
  {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}

theorem good_of_coupling (hk : 0 < k) (hw : w.ordered)
    (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h) :
    Good k w P (usualAugmentation 𝓕 P) (stageOfC w W VL VR ζ) B := by
  have hE := hC.1
  set D : Ω → Drive := StageLaw.driveOf w W VL VR ζ with hD
  have hDm : Measurable D := StageLaw.measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  obtain ⟨hEv, hfrz⟩ := StageLaw.evolves_driveOf hk hE
  let X : Ω → Stage := fun ω => stageOfC w W VL VR ζ ω
  have hηm : Measurable fun ω => (X ω).η :=
    IGBlueprint.Lib.N2_3.measurable_ctrace_comp
      (measurable_pi_iff.2 fun t => (N2_3.measurable_drive_W_at t).comp hDm)
      (N2_3.measurable_drive_life.comp hDm)
  have hXm : Measurable X := by
    refine StageLaw.measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hDm.prodMk (hηm.prodMk ?_)
    convert measurable_const (a := true) using 1
    funext ω
    exact decide_eq_true (StageLaw.continuous_creg _)
  refine ⟨hXm, hEv, ?_⟩
  filter_upwards [hfrz, ae_stageOfC_gen hk hw hC] with ω h1 h2
  exact ⟨h1, N4_6Gen.generated_of_mem h2⟩

theorem law_of_coupling (hk : 0 < k) (hw : w.ordered)
    (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h) :
    P.map (fun ω => (stageOfC w W VL VR ζ ω, h ω)) = coupled k w :=
  coupled_unique hk hw _ (isCoupledLaw_of_coupling hk hw hC)

end IGBlueprint.Lib.N11_1FinKer
