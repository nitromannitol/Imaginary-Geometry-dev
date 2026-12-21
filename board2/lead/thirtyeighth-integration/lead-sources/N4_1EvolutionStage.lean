import IGBlueprint.Lib.N61_1U

/-! Read the generated chordal trace from a continued image evolution.
Its law is the existing chordal law of its actual finite force word. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Classical
open InteractingSLE
namespace IGBlueprint.Lib.N4_1
open IGBlueprint StageLaw

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} {q : ℝ} {w : Word}
    {W B : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ}
    {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}

set_option maxHeartbeats 500000 in
theorem exists_stage_of_image_evolution_data (hq : 0 < q) (hw : w.ordered)
    (hE : IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P F W VL VR B ζ) :
    ∃ X : Ω → Stage, Measurable X ∧ (∀ ω, (X ω).life = ζ ω) ∧
      Evolves q w P (usualAugmentation F P) (Stage.toDrive ∘ X) B ∧
      (∀ ω, Continuous (X ω).W ∧ ∀ s i, Continuous ((X ω).V s i)) ∧
      (∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞)<ζ ω → (X ω).W t=W t ω ∧
          (∀ i, (X ω).toDrive.left w i t=VL i t ω) ∧
          (∀ j, (X ω).toDrive.right w j t=VR j t ω)) ∧
      HasLawOn P (Stage.path ∘ X) (chordal q w) := by
  let D := driveOf w W VL VR ζ
  have hDm : Measurable D := measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  obtain ⟨hEv,hfrz⟩ := evolves_driveOf hq hE
  obtain ⟨η,hηm,hηc,hgen⟩ := traceStep hq hw Ω mΩ P (usualAugmentation F P) D B hDm hEv hfrz
  let X : Ω → Stage := fun ω => ⟨D ω,η ω⟩
  have hXm : Measurable X := by
    refine measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hDm.prodMk (hηm.prodMk ?_)
    convert measurable_const (a := true) using 1
    funext ω
    exact decide_eq_true (hηc ω)
  let μ := P.map X
  have hμ : IsStageLaw q w μ := by
    refine ⟨⟨Ω,mΩ,P⟩,X,⟨hXm,⟨usualAugmentation F P,B,hEv⟩,?_⟩,hXm.aemeasurable,rfl⟩
    filter_upwards [hfrz,hgen] with ω h₁ h₂ using ⟨h₁,h₂⟩
  have hp : AEMeasurable Stage.path μ := N61_1.aemeasurable_path_of hμ
  have hl := N61_1.isChordal_eq hq hw (J := μ.map Stage.path) ⟨μ,hμ,hp,rfl⟩
  have hAgree : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞)<ζ ω → (D ω).W t=W t ω ∧
      (∀ i, (D ω).left w i t=VL i t ω) ∧ (∀ j, (D ω).right w j t=VR j t ω) := by
    filter_upwards [hE.2.2.2.2,IsIntegratedSLEEvolution.ae_tendsto_threshold hE hq] with ω hp hl
    exact (mkDrive_good hp fun x hx hT => by
      obtain ⟨a,b,c,hh,-⟩ := hl x hx hT
      exact ⟨a,b,c,hh⟩).2.2
  refine ⟨X,hXm,fun _ => rfl,hEv,continuous_driveOf,?_,hp.comp_measurable hXm,?_⟩
  · filter_upwards [hfrz,hgen,hAgree] with ω h₁ h₂ h₃
    exact ⟨h₁,h₂,h₃⟩
  · rw [← AEMeasurable.map_map_of_aemeasurable hp hXm.aemeasurable]
    exact hl


set_option maxHeartbeats 500000 in
theorem exists_stage_of_image_evolution (hq : 0 < q) (hw : w.ordered)
    (hE : IsIntegratedSLEEvolution q w.xL w.xR w.ρL w.ρR P F W VL VR B ζ) :
    ∃ X : Ω → Stage, Measurable X ∧ (∀ ω, (X ω).life = ζ ω) ∧
      (∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞)<ζ ω → (X ω).W t=W t ω ∧
          (∀ i, (X ω).toDrive.left w i t=VL i t ω) ∧
          (∀ j, (X ω).toDrive.right w j t=VR j t ω)) ∧
      HasLawOn P (Stage.path ∘ X) (chordal q w) := by
  obtain ⟨Y,hYm,hYlife,_,_,hY,hYlaw⟩ := exists_stage_of_image_evolution_data hq hw hE
  exact ⟨Y,hYm,hYlife,hY,hYlaw⟩

end IGBlueprint.Lib.N4_1
