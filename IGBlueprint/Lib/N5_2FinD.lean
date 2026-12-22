import IGBlueprint.Lib.N37_3Opening
import IGBlueprint.Lib.N5_2U
import IGBlueprint.Lib.N5_2X
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.N4_1Meas

/-!
# Node 5.2, final assembly, part D: every flow line as a path of its word

`pathOf_boundary'` covers legal words. Here the word is arbitrary, so the lifetime can be finite.

* `flow_stage`: the frozen drive of the coupling of a flow line, with the trace read off the driver,
  is a stage with the lifetime of the flow line and with its trace, moved to the origin, up to the
  lifetime. Its joint law with the moved field is the coupled law of the word.
* `path_eq_ct`: the path of a generated stage is a completed trace;
* `flow_path`: the moved boundary line is a path of its word, and its stage facts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2Fin

open IGBlueprint IGBlueprint.Lib.N5_2

/-- Two generating traces of drivers that agree before the lifetime agree up to the lifetime. -/
theorem trace_unique {w w' : ℝ≥0 → ℝ} {T : ℝ≥0∞} {η η' : ℝ≥0 → ℂ}
    (hη : InteractingSLE.IsGeneratingTrace w T η) (hη' : InteractingSLE.IsGeneratingTrace w' T η')
    (hw : ContinuousOn w {s | (s : ℝ≥0∞) < T}) (hw' : ContinuousOn w' {s | (s : ℝ≥0∞) < T})
    (h0 : w 0 = 0) (h0' : w' 0 = 0) (h : ∀ s : ℝ≥0, (s : ℝ≥0∞) < T → w' s = w s)
    {t : ℝ≥0} (ht : (t : ℝ≥0∞) ≤ T) : η' t = η t := by
  have h1 := InteractingSLE.LP.drivingTrace_eq hη hw h0 h
  have h2 := InteractingSLE.LP.drivingTrace_eq hη' hw' h0' (w' := w') fun _ _ => rfl
  have h3 := congrFun (congrArg Prod.snd (h2.symm.trans h1)) t
  simpa only [min_eq_left ht, ENNReal.toNNReal_coe] using h3

open scoped Classical in
/-- **The stage of a flow line**, for any word. -/
theorem flow_stage {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} (hk : 0 < k) {b : Steps}
    {x θ : ℝ} {P : Measure Ω} [hP : IsProbabilityMeasure P] {h : Ω → HField}
    {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∃ (h' : Ω → HField) (X : Ω → Stage),
      (∀ ω, InteractingSLE.IsTranslateAddConst x (θ * QuantumZipper.chiC k) (h ω) (h' ω)) ∧
      Measurable X ∧ Measurable h' ∧
      HasLawOn P (fun ω => (X ω, h' ω)) (coupled k (b.word k x θ)) ∧
      HasLawOn P X (stageLaw k (b.word k x θ)) ∧
      ∀ᵐ ω ∂P, (X ω).toDrive.frozen (b.word k x θ) ∧ (X ω).generated ∧ (X ω).life = ζ ω ∧
        (∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → (X ω).η t = η ω t - x) ∧
        ∃ β : ℝ≥0 → ℝ, InteractingSLE.IsIntegratedSLEPath k (b.word k x θ).xL (b.word k x θ).xR
          (b.word k x θ).ρL (b.word k x θ).ρR (X ω).W
          (fun i t => (X ω).toDrive.left (b.word k x θ) i t)
          (fun i t => (X ω).toDrive.right (b.word k x θ) i t) β (X ω).life := by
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
  have hcpl : HasLawOn P (fun ω => (X ω, h' ω)) (coupled k w) := by
    refine ⟨(hXm.prodMk hC.2.1).aemeasurable, ?_⟩
    have hμ : IsCoupledLaw k w (P.map fun ω => (X ω, h' ω)) :=
      ⟨⟨Ω, mΩ, P⟩, X, h', ⟨hXm, ⟨InteractingSLE.usualAugmentation F P, B, hP, hC',
        hgen.mono fun ω hω => hω.1⟩, by filter_upwards [hfrz, hgen] with ω h1 h2 using ⟨h1, h2⟩⟩,
        (hXm.prodMk hC.2.1).aemeasurable, rfl⟩
    exact N2_3.isCoupledLaw_unique hk hw hμ (N37_3.coupled_spec hk hw)
  have hstg : HasLawOn P X (stageLaw k w) := by
    refine ⟨hXm.aemeasurable, ?_⟩
    have hμ : IsStageLaw k w (P.map X) :=
      ⟨⟨Ω, mΩ, P⟩, X, ⟨hXm, ⟨InteractingSLE.usualAugmentation F P, B, hEv⟩,
        by filter_upwards [hfrz, hgen] with ω h1 h2 using ⟨h1, h2⟩⟩, hXm.aemeasurable, rfl⟩
    exact N2_3.isStageLaw_unique hk hw hμ
      (Classical.epsilon_spec (StageLaw.exists_isStageLaw hk hw))
  refine ⟨h', X, hT, hXm, hC.2.1, hcpl, hstg, ?_⟩
  filter_upwards [hfrz, hgen, hgood, hE'.2.2.2.2, hgen₀, hC₀.1.2.2.2.2] with ω h1 h2 h3 h4 h5 h6
  refine ⟨h1, h2, rfl, fun t ht => ?_, _, h4⟩
  exact trace_unique h5 h2.1 h6.2.2.2.1 h1.1.continuousOn h6.1 h4.1
    (fun s hs => (h3.2.2 s hs).1) ht

/-- The path of a stage is the completed trace of its trace. -/
theorem path_eq_ct {a : Stage} (hg : a.generated) : a.path = completedTrace a.η a.life := by
  show Curve.ofFun a.fromTime = Curve.ofFun (ctFun a.η a.life)
  congr 1
  funext u
  by_cases hu : u < 1
  · simp only [Stage.fromTime, ctFun, ite_eq_left hu]
    rcases le_total ((u / (1 - u)).toNNReal : ℝ≥0∞) a.life with h | h
    · rw [min_eq_right h, ENNReal.toNNReal_coe]
    · rw [min_eq_left h, hg.2.2.1 _ h]
  · simp only [Stage.fromTime, Stage.endPoint, ctFun, ite_eq_right hu]

/-- Completed traces only see the trace up to the lifetime. -/
theorem ct_congr {η η' : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (h : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ → η t = η' t) :
    completedTrace η ζ = completedTrace η' ζ := by
  show Curve.ofFun (ctFun η ζ) = Curve.ofFun (ctFun η' ζ)
  congr 1
  funext u
  have h1 : ∀ s : ℝ≥0∞, s ≤ ζ → s ≠ ⊤ → η s.toNNReal = η' s.toNNReal := fun s hs ht =>
    h _ (by rwa [ENNReal.coe_toNNReal ht])
  by_cases hu : u < 1
  · simp only [ctFun, ite_eq_left hu]
    rw [h1 _ (min_le_left _ _) (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))]
  · by_cases hζ : ζ = ⊤
    · simp only [ctFun, ite_eq_right hu, ite_eq_left hζ]
    · simp only [ctFun, ite_eq_right hu, ite_eq_right hζ]
      rw [h1 _ le_rfl hζ]

/-- **The moved boundary line is a path of its word**, for any word. -/
theorem flow_path {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} (hk : 0 < k) {b : Steps}
    {x θ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField}
    {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞} {A : Ω → Curve}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ)
    (hA : ∀ᵐ ω ∂P, A ω = completedTrace (η ω) (ζ ω)) :
    ∃ h' : Ω → HField,
      (∀ ω, InteractingSLE.IsTranslateAddConst x (θ * QuantumZipper.chiC k) (h ω) (h' ω)) ∧
      Measurable h' ∧
      PathOf k (b.word k x θ) P h' (fun ω => (A ω).map (translate (-x))) := by
  have hw : (b.word k x θ).ordered := word_ordered b k x θ
  obtain ⟨h', X, hT, hXm, hh', hcpl, -, hae⟩ := flow_stage hk hF
  refine ⟨h', hT, hh', ?_⟩
  have hg := N4_1.aemeasurable_pathPair hk hw
  rw [← hcpl.2] at hg
  have heq : (fun ω => ((A ω).map (translate (-x)), h' ω)) =ᵐ[P]
      (fun a : Stage × HField => (a.1.path, a.2)) ∘ (fun ω => (X ω, h' ω)) := by
    filter_upwards [hA, hae, ae_continuousOn hF, ae_transient hk hw hF] with ω h1 h2 h3 h4
    show ((A ω).map (translate (-x)), h' ω) = ((X ω).path, h' ω)
    rw [h1, map_translate_ct ⟨h3, h4⟩ x, path_eq_ct h2.2.1, h2.2.2.1]
    rw [ct_congr fun t ht => (h2.2.2.2.1 t ht).symm]
  refine ⟨(hg.comp_aemeasurable hcpl.1).congr heq.symm, ?_⟩
  have e2 := AEMeasurable.map_map_of_aemeasurable hg hcpl.1
  rw [hcpl.2] at e2
  exact (Measure.map_congr heq).trans e2.symm

end IGBlueprint.Lib.N5_2Fin

