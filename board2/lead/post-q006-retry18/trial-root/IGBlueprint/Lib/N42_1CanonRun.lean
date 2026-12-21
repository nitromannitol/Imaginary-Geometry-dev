import IGBlueprint.Lib.N2_3KK
import IGBlueprint.Lib.N42_1Sampler
import IGBlueprint.Lib.AeFactor
import InteractingSLE.Spec.Exist.Param12Canonical

/-! Use the canonical standard Borel coupling when moving simultaneous
geometric (not necessarily Borel) assertions to the actual field
sampler. The stage is the original frozen drive of that coupling. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.Lib.N42_1CanonRun

open IGBlueprint.Lib.N2_3KK IGBlueprint.Lib.N2_3 InteractingSLE
open InteractingSLE.Exist InteractingSLE.Exist.Param12
open InteractingSLE.Sec2.Assembly InteractingSLE.Exist.Staged LQGMetric

theorem runs_stageOfC {k : ℝ} (hk : 0<k) {w : Word} (hw : w.ordered) {Ω : Type}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0→Ω→ℝ} {VL : Fin w.left.length→ℝ≥0→Ω→ℝ}
    {VR : Fin w.right.length→ℝ≥0→Ω→ℝ} {B : ℝ≥0→Ω→ℝ} {ζ : Ω→ℝ≥0∞} {h : Ω→HField}
    (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P F W VL VR B ζ h) :
    Runs k w P (stageOfC w W VL VR ζ) := by
  have hE := hC.1
  let D : Ω→Drive := StageLaw.driveOf w W VL VR ζ
  let X : Ω→Stage := stageOfC w W VL VR ζ
  have hDm : Measurable D := StageLaw.measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  obtain ⟨hEv,hfrz⟩ := StageLaw.evolves_driveOf hk hE
  have hηm : Measurable fun ω=>(X ω).η :=
    measurable_ctrace_comp (measurable_pi_iff.2 fun t=>(measurable_drive_W_at t).comp hDm)
      (measurable_drive_life.comp hDm)
  have hXm : Measurable X := by
    refine StageLaw.measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hDm.prodMk (hηm.prodMk ?_)
    convert measurable_const (a:=true) using 1
    funext ω
    exact decide_eq_true (StageLaw.continuous_creg _)
  have hE' : IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P (usualAugmentation F P)
      (fun t ω=>(X ω).W t) (fun i t ω=>(X ω).toDrive.left w i t)
      (fun j t ω=>(X ω).toDrive.right w j t) B (fun ω=>(X ω).life) := hEv.2
  have hgen : ∀ᵐ ω∂P,(X ω).generated := by
    have h13 := InteractingSLE.IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace (hE:=hE') hk hw
    filter_upwards [h13,hfrz,hE'.2.2.2.2] with ω h1 h2 h3
    obtain ⟨-,η₀,hη,hinf⟩ := h1
    exact StageLaw.generated_ctrace hη h2.1 h3.1 hinf
  exact ⟨hXm,⟨usualAugmentation F P,B,hEv⟩,hfrz.and hgen⟩

/-- Any assertion valid almost surely on every actual run and its
particular integrated path holds on the actual field-to-stage sampler.
The standard Borel canonical witness permits a common full event. -/
theorem ae_sample_of_runs {k : ℝ} (hk : ordinary k) {w : Word} (hw : w.ready)
    (A : Stage→Prop)
    (hA : ∀ (e : Experiment) (X : e.space→Stage), Runs k w e.law X→∀ᵐ ω∂e.law,A (X ω)) :
    ∀ᵐ g∂w.field k,A (sampleStage (k,w,g)) := by
  obtain ⟨π,hπ⟩ := exists_canonCond hk.1 hw.1 (ρL:=w.ρL) (ρR:=w.ρR)
  let P := liftμ.{0} (π : Measure (XCode w.left.length w.right.length × DistOn upperHalfPlaneOpens))
  let Ω := ULift.{0} (XCode w.left.length w.right.length) × HField
  letI : StandardBorelSpace (ULift.{0} (XCode w.left.length w.right.length)) :=
    LQGMetric.standardBorelSpace_of_measurableEquiv MeasurableEquiv.ulift
  letI : StandardBorelSpace Ω := StandardBorelSpace.prod
  haveI : IsProbabilityMeasure P := by unfold P liftμ;infer_instance
  let X : Ω→Stage := stageOfC w (fun t p=>Wl t p.1) (fun i t p=>cvL p.1.down i t)
    (fun j t p=>cvR p.1.down j t) (fun p=>cζ p.1.down)
  have hC := isOptionalHullCoupling_canon hk.1 hπ
  have hRuns : Runs k w P X := runs_stageOfC hk.1 hw.1 hC
  have hspec : IsCoupledLaw k w (P.map (fun x : Ω=>(X x,x.2))) :=
    isCoupledLaw_of_coupling hk.1 hw.1 hC
  have hLaw : P.map (fun x : Ω=>(X x,x.2))=coupled k w :=
    N2_3.isCoupledLaw_unique hk.1 hw.1 hspec (N4_1.coupled_spec hk.1 hw.1)
  have hfield : P.map (Prod.snd : Ω→HField)=w.field k := by
    rw [←N4_1.coupled_snd' hk.1 hw.1,←hLaw,Measure.map_map measurable_snd (hRuns.1.prodMk measurable_snd)]
    rfl
  have hsample := N42_1Sampler.sampler_sampleStage.2 k hk w hw
  rw [←hLaw] at hsample
  have hAe := ae_of_ae_map (hRuns.1.prodMk measurable_snd).aemeasurable hsample
  have hFull : ∀ᵐ x∂P,A (sampleStage (k,w,x.2)) := by
    filter_upwards [hA ⟨Ω,inferInstance,P⟩ X hRuns,hAe] with x hx hs
    change sampleStage (k,w,x.2)=X x at hs
    rwa [hs]
  rw [←hfield]
  exact AeFactor.ae_map_of_ae measurable_snd hFull

end IGBlueprint.Lib.N42_1CanonRun

#print axioms IGBlueprint.Lib.N42_1CanonRun.runs_stageOfC
#print axioms IGBlueprint.Lib.N42_1CanonRun.ae_sample_of_runs
