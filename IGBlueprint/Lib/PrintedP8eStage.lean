import IGBlueprint.Lib.N5_2FinD
import IGBlueprint.Lib.N42_1LaunchClosedLaw

/-!
# The coupling of a flow line at a stopping time of its path: the stage

`flow_signed`: a flow line is, moved to the origin, a signed coupling of a stage with its word, on
the same probability space (the construction of `N5_2Fin.flow_stage`, which exports only the joint
law).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin

/-- The stage of a flow line, moved to the origin, is a signed coupling of its word. -/
theorem flow_signed {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} (hk : 0 < k) {b : Steps}
    {x θ : ℝ} {P : Measure Ω} [hP : IsProbabilityMeasure P] {h : Ω → HField}
    {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∃ (h' : Ω → HField) (X : Ω → Stage) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ),
      (∀ ω, InteractingSLE.IsTranslateAddConst x (θ * QuantumZipper.chiC k) (h ω) (h' ω)) ∧
      Measurable X ∧ SignedCoupling k (b.word k x θ) P F X B h' ∧
      ∀ᵐ ω ∂P, (X ω).toDrive.frozen (b.word k x θ) ∧ (X ω).generated ∧ (X ω).life = ζ ω ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → (X ω).η t = η ω t - x := by
  obtain ⟨h', F, W, VL, VR, B, hT, hC₀, hgen₀⟩ := hF
  obtain ⟨-, hC, -⟩ := signed_flow (x := x) (η := η) hC₀ hgen₀
  have hw : (b.word k x θ).ordered := word_ordered b k x θ
  set w := b.word k x θ with hwdef
  set Y := flowStage W VL VR ζ η x with hY
  have hE := hC.1
  set D : Ω → Drive := StageLaw.driveOf w (fun t ω => (Y ω).W t)
    (fun i t ω => (Y ω).toDrive.left w i t) (fun i t ω => (Y ω).toDrive.right w i t)
    (fun ω => (Y ω).life) with hD
  have hDm : Measurable D := StageLaw.measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  obtain ⟨hEv, hfrz⟩ := StageLaw.evolves_driveOf hk hE
  have hgood : ∀ᵐ ω ∂P, StageLaw.Good k w (fun t => B t ω) ((Y ω).life) (fun t => (Y ω).W t)
      (fun i t => (Y ω).toDrive.left w i t) (fun j t => (Y ω).toDrive.right w j t) := by
    filter_upwards [hE.2.2.2.2, InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE hk]
      with ω hp hl
    exact StageLaw.mkDrive_good hp fun x hx hT => by
      obtain ⟨a, b, c, hh, -⟩ := hl x hx hT
      exact ⟨a, b, c, hh⟩
  let X : Ω → Stage := fun ω => { toDrive := D ω, η := StageLaw.ctrace (D ω) }
  have hηm : Measurable fun ω => (X ω).η :=
    N2_3.measurable_ctrace_comp
      (measurable_pi_iff.2 fun t => (N2_3.measurable_drive_W_at t).comp hDm)
      (N2_3.measurable_drive_life.comp hDm)
  have hXm : Measurable X := by
    refine StageLaw.measurable_of_comap ?_
    simp only [Function.comp_def]
    refine hDm.prodMk (hηm.prodMk ?_)
    convert measurable_const (a := true) using 1
    funext ω
    exact decide_eq_true (StageLaw.continuous_creg _)
  have hE' : InteractingSLE.IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P
      (InteractingSLE.usualAugmentation F P)
      (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left w i t)
      (fun j t ω => (X ω).toDrive.right w j t) B (fun ω => (X ω).life) := hEv.2
  have hX' := N2_3.isMeasurableKilledDriving_of (w := w) hDm
  have hC' : InteractingSLE.IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P
      (InteractingSLE.usualAugmentation F P)
      (fun t ω => (X ω).W t) (fun i t ω => (X ω).toDrive.left w i t)
      (fun j t ω => (X ω).toDrive.right w j t) B (fun ω => (X ω).life) h' := by
    refine N2_3.isOptionalHullCoupling_congr hC hE' hX' ?_
    filter_upwards [hgood] with ω hω
    exact ⟨rfl, fun t ht => hω.2.2 t ht⟩
  have hgen : ∀ᵐ ω ∂P, (X ω).generated := by
    have h13 := InteractingSLE.IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace
      (hE := hE') hk hw
    filter_upwards [h13, hfrz, hE'.2.2.2.2] with ω h1 h2 h3
    obtain ⟨-, η₀, hη, hinf⟩ := h1
    exact StageLaw.generated_ctrace hη h2.1 h3.1 hinf
  refine ⟨h', X, InteractingSLE.usualAugmentation F P, B, hT, hXm,
    ⟨hP, hC', hgen.mono fun ω hω => hω.1⟩, ?_⟩
  filter_upwards [hfrz, hgen, hgood, hE'.2.2.2.2, hgen₀, hC₀.1.2.2.2.2] with ω h1 h2 h3 h4 h5 h6
  exact ⟨h1, h2, rfl, fun t ht => trace_unique h5 h2.1 h6.2.2.2.1 h1.1.continuousOn h6.1 h4.1
    (fun s hs => (h3.2.2 s hs).1) ht⟩

end IGBlueprint.PrintedIV.Segment
