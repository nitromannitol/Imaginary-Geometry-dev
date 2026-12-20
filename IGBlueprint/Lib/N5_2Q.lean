import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N4_1Meas
import IGBlueprint.Lib.N61_1U

/-!
# Node 5.2, step 1: a boundary line moved to its root is a path of its field

IG.tex 1993 ("In a chart v=0, b=∞"), docstring of `n5_2` ("Translate both directed curves"). The
coupling of a flow line (`IsFlowLine`) is, after the cast of its force points to the word
`b.word k x θ`, a signed coupling of the stage `flowStage` read off its drive and its trace moved to
the origin (`signed_flow`). For a legal word this stage is a.s. frozen and generated
(`frozen_generated_flow`), and a.s. equal to the stage read off the killed drive
(`flowStage_eq_mkStage`), hence a.e. measurable.

The law of the pair (stage, moved field) is then the coupled law, provided the coupled law is the
law of every a.e. measurable completed coupling (`CoupledByLaw`, the uniqueness clause of 2.3; for a
measurable stage map this is `hasLaw_coupled_of_measurable`). Under it, `pathOf_boundary`:
`(A ω).map (translate (-x))` with the moved field is a `PathOf` the word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N5_2

open IGBlueprint IGBlueprint.Lib.StageLaw

/-! ### The coupling of a flow line as a signed coupling -/

theorem hull_cast {Ω : Type} {mΩ : MeasurableSpace Ω} {q : ℝ} {nL nR mL mR : ℕ}
    (hL : mL = nL) (hR : mR = nR) {xL ρL : Fin nL → ℝ} {xR ρR : Fin nR → ℝ} {P : Measure Ω}
    {F : MeasureTheory.Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {VL : Fin nL → ℝ≥0 → Ω → ℝ}
    {VR : Fin nR → ℝ≥0 → Ω → ℝ} {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}
    (hc : InteractingSLE.IsOptionalHullCoupling q xL xR ρL ρR P F W VL VR B ζ h) :
    InteractingSLE.IsOptionalHullCoupling q (fun i => xL (Fin.cast hL i))
      (fun i => xR (Fin.cast hR i)) (fun i => ρL (Fin.cast hL i)) (fun i => ρR (Fin.cast hR i))
      P F W (fun i => VL (Fin.cast hL i)) (fun i => VR (Fin.cast hR i)) B ζ h := by
  subst hL hR
  exact hc

/-- The stage of a flow line: its drive, with the trace moved to the origin. -/
def flowStage {Ω : Type} {nL nR : ℕ} (W : ℝ≥0 → Ω → ℝ) (VL : Fin nL → ℝ≥0 → Ω → ℝ)
    (VR : Fin nR → ℝ≥0 → Ω → ℝ) (ζ : Ω → ℝ≥0∞) (η : Ω → ℝ≥0 → ℂ) (x : ℝ) (ω : Ω) : Stage :=
  { toDrive := flowDrive W VL VR ζ ω, η := fun t => η ω t - x }

/-- **The coupling of a flow line is a signed coupling of its stage.** -/
theorem signed_flow {Ω : Type} [mΩ : MeasurableSpace Ω] {k x θ : ℝ} {b : Steps}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : MeasureTheory.Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ}
    {VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {η : Ω → ℝ≥0 → ℂ} {h' : Ω → HField}
    (hC : InteractingSLE.IsOptionalHullCoupling k
      (InteractingSLE.flowLineXL b.value b.changes x)
      (InteractingSLE.flowLineXR b.value b.changes x)
      (InteractingSLE.flowLineRhoL k b.value b.changes x θ)
      (InteractingSLE.flowLineRhoR k b.value b.changes x θ) P F W VL VR B ζ h')
    (hgen : ∀ᵐ ω ∂P, InteractingSLE.IsGeneratingTrace (fun t => W t ω) (ζ ω)
      (fun t => η ω t - x)) :
    SignedCoupling k (b.word k x θ) P F (flowStage W VL VR ζ η x) B h' := by
  have eL : (fun i t ω => (flowStage W VL VR ζ η x ω).toDrive.left (b.word k x θ) i t) =
      fun i => VL (Fin.cast (word_left_length b k x θ) i) := by
    funext i t ω
    have hi : (i : ℕ) < InteractingSLE.flowLineNL b.value b.changes x :=
      lt_of_lt_of_eq i.2 (word_left_length b k x θ)
    show (if h : (i : ℕ) < InteractingSLE.flowLineNL b.value b.changes x then
      VL ⟨i, h⟩ t ω else 0) = VL (Fin.cast (word_left_length b k x θ) i) t ω
    exact (dif_pos hi).trans rfl
  have eR : (fun i t ω => (flowStage W VL VR ζ η x ω).toDrive.right (b.word k x θ) i t) =
      fun i => VR (Fin.cast (word_right_length b k x θ) i) := by
    funext i t ω
    have hi : (i : ℕ) < InteractingSLE.flowLineNR b.value b.changes x :=
      lt_of_lt_of_eq i.2 (word_right_length b k x θ)
    show (if h : (i : ℕ) < InteractingSLE.flowLineNR b.value b.changes x then
      VR ⟨i, h⟩ t ω else 0) = VR (Fin.cast (word_right_length b k x θ) i) t ω
    exact (dif_pos hi).trans rfl
  have hH := hull_cast (word_left_length b k x θ) (word_right_length b k x θ) hC
  refine ⟨inferInstance, ?_, hgen⟩
  convert hH using 1
  all_goals first
    | exact word_xL b k x θ
    | exact word_xR b k x θ
    | exact word_ρL b k x θ
    | exact word_ρR b k x θ
    | exact eL
    | exact eR
    | rfl

/-! ### The stage of a legal flow line -/

/-- The drive of a flow line is padded by zeros beyond the force points of the word. -/
theorem flow_pad {Ω : Type} (b : Steps) (k x θ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ}
    {VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} (ω : Ω) :
    ∀ s i, ((b.word k x θ).atSide s).length ≤ i → (flowDrive W VL VR ζ ω).V s i = fun _ => 0 := by
  intro s i hi
  cases s
  · change (b.word k x θ).left.length ≤ i at hi
    have hn : ¬ i < InteractingSLE.flowLineNL b.value b.changes x := by
      rw [← word_left_length b k x θ]
      exact not_lt.2 hi
    funext t
    show (if h : i < InteractingSLE.flowLineNL b.value b.changes x then VL ⟨i, h⟩ t ω else 0) = 0
    exact dif_neg hn
  · change (b.word k x θ).right.length ≤ i at hi
    have hn : ¬ i < InteractingSLE.flowLineNR b.value b.changes x := by
      rw [← word_right_length b k x θ]
      exact not_lt.2 hi
    funext t
    show (if h : i < InteractingSLE.flowLineNR b.value b.changes x then VR ⟨i, h⟩ t ω else 0) = 0
    exact dif_neg hn

/-- With infinite lifetime, the trace read off the drive of a flow line is its moved trace. -/
theorem ctrace_flowDrive {Ω : Type} (b : Steps) (k x θ : ℝ) {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ}
    {VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} {η : Ω → ℝ≥0 → ℂ} {ω : Ω}
    (hg : InteractingSLE.IsGeneratingTrace (fun t => W t ω) (ζ ω) (fun t => η ω t - x))
    (hWc : ContinuousOn (fun t => W t ω) {s : ℝ≥0 | (s : ℝ≥0∞) < ζ ω}) (hW0 : W 0 ω = 0)
    (hζ : ζ ω = ⊤) :
    ctrace (flowDrive W VL VR ζ ω) = fun t => η ω t - x := by
  have e := ctrace_flow (b.word k x θ) (d := flowDrive W VL VR ζ ω) (g := fun t => η ω t - x)
    hg hWc hW0 hζ
  rwa [killed_top (b.word k x θ) (flow_pad b k x θ ω) hζ] at e

/-- With infinite lifetime, the stage read off the killed drive is the stage of the flow line. -/
theorem flowStage_eq_mkStage {Ω : Type} {b : Steps} {k x θ : ℝ} {W : ℝ≥0 → Ω → ℝ}
    {VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ}
    {VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ}
    {ζ : Ω → ℝ≥0∞} {η : Ω → ℝ≥0 → ℂ} {ω : Ω}
    (hg : InteractingSLE.IsGeneratingTrace (fun t => W t ω) (ζ ω) (fun t => η ω t - x))
    (hWc : ContinuousOn (fun t => W t ω) {s : ℝ≥0 | (s : ℝ≥0∞) < ζ ω}) (hW0 : W 0 ω = 0)
    (hζ : ζ ω = ⊤) :
    N61_1.mkStage ((flowDrive W VL VR ζ ω).killed (b.word k x θ)) =
      flowStage W VL VR ζ η x ω := by
  rw [killed_top (b.word k x θ) (flow_pad b k x θ ω) hζ]
  show ({ toDrive := flowDrive W VL VR ζ ω, η := ctrace (flowDrive W VL VR ζ ω) } : Stage) =
    { toDrive := flowDrive W VL VR ζ ω, η := fun t => η ω t - x }
  rw [ctrace_flowDrive b k x θ hg hWc hW0 hζ]

/-- **The stage of a flow line with infinite lifetime is frozen and generated.** -/
theorem frozen_generated_flow {Ω : Type} {b : Steps} {k x θ : ℝ} {W : ℝ≥0 → Ω → ℝ}
    {xL ρL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ}
    {xR ρR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ}
    {VL : Fin (InteractingSLE.flowLineNL b.value b.changes x) → ℝ≥0 → Ω → ℝ}
    {VR : Fin (InteractingSLE.flowLineNR b.value b.changes x) → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {η : Ω → ℝ≥0 → ℂ} {ω : Ω}
    (hp : InteractingSLE.IsIntegratedSLEPath k xL xR ρL ρR (fun t => W t ω)
      (fun i t => VL i t ω) (fun i t => VR i t ω) (fun t => B t ω) (ζ ω))
    (hg : InteractingSLE.IsGeneratingTrace (fun t => W t ω) (ζ ω) (fun t => η ω t - x))
    (hζ : ζ ω = ⊤) (htr : Tendsto (pt ∘ η ω) atTop (𝓝 pole)) :
    (flowStage W VL VR ζ η x ω).toDrive.frozen (b.word k x θ) ∧
      (flowStage W VL VR ζ η x ω).generated := by
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω := fun t => by
    rw [hζ]
    exact ENNReal.coe_lt_top
  have huniv : {t : ℝ≥0 | (t : ℝ≥0∞) < ζ ω} = univ := eq_univ_of_forall hlt
  have hWc : Continuous fun t => W t ω := by
    have h1 := hp.2.2.2.1
    rw [huniv] at h1
    exact continuousOn_univ.1 h1
  have hVLc : ∀ i, Continuous fun t => VL i t ω := fun i => by
    have h1 := hp.2.2.2.2.1 i
    rw [huniv] at h1
    exact continuousOn_univ.1 h1
  have hVRc : ∀ i, Continuous fun t => VR i t ω := fun i => by
    have h1 := hp.2.2.2.2.2.1 i
    rw [huniv] at h1
    exact continuousOn_univ.1 h1
  refine ⟨⟨hWc, fun s i => ?_, flow_pad b k x θ ω, fun t ht => absurd ht (not_le.2 (hlt t))⟩, ?_⟩
  · cases s
    · by_cases hi : i < InteractingSLE.flowLineNL b.value b.changes x
      · have e : (flowDrive W VL VR ζ ω).V .left i = fun t => VL ⟨i, hi⟩ t ω := funext fun t => by
          show (if h : i < InteractingSLE.flowLineNL b.value b.changes x then
            VL ⟨i, h⟩ t ω else 0) = _
          exact dif_pos hi
        show Continuous ((flowDrive W VL VR ζ ω).V .left i)
        rw [e]
        exact hVLc _
      · have e : (flowDrive W VL VR ζ ω).V .left i = fun _ => 0 := funext fun t => by
          show (if h : i < InteractingSLE.flowLineNL b.value b.changes x then
            VL ⟨i, h⟩ t ω else 0) = _
          exact dif_neg hi
        show Continuous ((flowDrive W VL VR ζ ω).V .left i)
        rw [e]
        exact continuous_const
    · by_cases hi : i < InteractingSLE.flowLineNR b.value b.changes x
      · have e : (flowDrive W VL VR ζ ω).V .right i = fun t => VR ⟨i, hi⟩ t ω := funext fun t => by
          show (if h : i < InteractingSLE.flowLineNR b.value b.changes x then
            VR ⟨i, h⟩ t ω else 0) = _
          exact dif_pos hi
        show Continuous ((flowDrive W VL VR ζ ω).V .right i)
        rw [e]
        exact hVRc _
      · have e : (flowDrive W VL VR ζ ω).V .right i = fun _ => 0 := funext fun t => by
          show (if h : i < InteractingSLE.flowLineNR b.value b.changes x then
            VR ⟨i, h⟩ t ω else 0) = _
          exact dif_neg hi
        show Continuous ((flowDrive W VL VR ζ ω).V .right i)
        rw [e]
        exact continuous_const
  · have hinf : (flowDrive W VL VR ζ ω).life = ⊤ →
        Tendsto (fun t => ‖η ω t - x‖) atTop atTop := fun _ => by
      have h1 := N2_8Transfer.tendsto_norm_of_pole htr
      refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-‖(x : ℂ)‖) h1)
      have := norm_sub_norm_le (η ω t) (x : ℂ)
      linarith
    have hgc := generated_ctrace (a := flowDrive W VL VR ζ ω) (η₀ := fun t => η ω t - x) hg hWc
      hp.1 hinf
    rw [ctrace_flowDrive (VL := VL) (VR := VR) b k x θ hg hp.2.2.2.1 hp.1 hζ] at hgc
    exact hgc

/-! ### The pair (stage, moved field) has the coupled law -/

/-- The coupled law is the law of every a.e. measurable completed coupling (the uniqueness of the
coupled law, clause 1 of 2.3, for a.e. measurable stage maps). -/
def CoupledByLaw (k : ℝ) (w : Word) : Prop :=
  ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : MeasureTheory.Filtration ℝ≥0 mΩ) (X : Ω → Stage) (B : ℝ≥0 → Ω → ℝ) (h : Ω → HField),
    AEMeasurable X P → SignedCoupling k w P F X B h →
    (∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) →
    HasLawOn P (fun ω => (X ω, h ω)) (coupled k w)

/-- For a measurable stage map, the law of a completed coupling is the coupled law as soon as
the coupled law is unique (clause 1 of 2.3). -/
theorem hasLaw_coupled_of_measurable {k : ℝ} {w : Word}
    (huniq : ∀ μ, IsCoupledLaw k w μ → μ = coupled k w) {Ω : Type} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {F : MeasureTheory.Filtration ℝ≥0 mΩ} {X : Ω → Stage}
    {B : ℝ≥0 → Ω → ℝ} {h : Ω → HField} (hX : Measurable X) (hh : Measurable h)
    (hS : SignedCoupling k w P F X B h)
    (hfg : ∀ᵐ ω ∂P, (X ω).toDrive.frozen w ∧ (X ω).generated) :
    HasLawOn P (fun ω => (X ω, h ω)) (coupled k w) := by
  have hpair : AEMeasurable (fun ω => (X ω, h ω)) P := (hX.prodMk hh).aemeasurable
  have hμ : IsCoupledLaw k w (P.map fun ω => (X ω, h ω)) :=
    ⟨⟨Ω, mΩ, P⟩, X, h, ⟨hX, ⟨F, B, hS⟩, hfg⟩, hpair, rfl⟩
  exact ⟨hpair, huniq _ hμ⟩

/-- **Step 1 (`pathOf_boundary`).** A legal boundary line moved to its root, with the moved field
of its flow line, is a path of the word. -/
theorem pathOf_boundary {Ω : Type} [mΩ : MeasurableSpace Ω] {k : ℝ} (hk : 0 < k) {b : Steps}
    {x θ : ℝ} (hleg : (b.word k x θ).legal) {P : Measure Ω} [IsProbabilityMeasure P]
    {h : Ω → HField} {A : Ω → Curve} (hA : BoundaryLine k b x θ P h A)
    (hU : CoupledByLaw k (b.word k x θ)) :
    ∃ h' : Ω → HField,
      (∀ ω, InteractingSLE.IsTranslateAddConst x (θ * QuantumZipper.chiC k) (h ω) (h' ω)) ∧
      PathOf k (b.word k x θ) P h' (fun ω => (A ω).map (translate (-x))) := by
  obtain ⟨-, η, ζ, hF, hAe⟩ := hA
  have hlt := ae_life_top hk hleg hF
  have htr := ae_transient hk hleg.1 hF
  have hco := ae_continuousOn hF
  obtain ⟨h', F, W, VL, VR, B, hT, hC, hgen⟩ := hF
  have hS := signed_flow hC hgen
  have hmk : ∀ᵐ ω ∂P, N61_1.mkStage ((flowDrive W VL VR ζ ω).killed (b.word k x θ)) =
      flowStage W VL VR ζ η x ω := by
    filter_upwards [hC.1.2.2.2.2, hgen, hlt] with ω hp hg hζ
    exact flowStage_eq_mkStage hg hp.2.2.2.1 hp.1 hζ
  have hXm : AEMeasurable (flowStage W VL VR ζ η x) P :=
    (N61_1.measurable_mkStage.comp_aemeasurable
      (N2_1.aemeasurable_killed hk (evolves_flow hC.1))).congr hmk
  have hfg : ∀ᵐ ω ∂P, (flowStage W VL VR ζ η x ω).toDrive.frozen (b.word k x θ) ∧
      (flowStage W VL VR ζ η x ω).generated := by
    filter_upwards [hC.1.2.2.2.2, hgen, hlt, htr] with ω hp hg hζ ht
    exact frozen_generated_flow hp hg hζ (ht hζ)
  have hlaw := hU F _ B h' hXm hS hfg
  refine ⟨h', hT, ?_⟩
  have hg : AEMeasurable (fun a : Stage × HField => (a.1.path, a.2))
      (P.map fun ω => (flowStage W VL VR ζ η x ω, h' ω)) := by
    refine ⟨fun a => (Curve.ofRaw (PathMeasurable.raw a.1), a.2),
      (PathMeasurable.measurable_path'.comp measurable_fst).prodMk measurable_snd, ?_⟩
    have hG : ∀ᵐ a ∂(P.map fun ω => (flowStage W VL VR ζ η x ω, h' ω)), a ∈ N4_1.Good2 :=
      (ae_map_iff hlaw.1 N4_1.measurableSet_Good2).2
        (hfg.mono fun ω hω => N4_1.good2_of_generated hω.2 (h' ω))
    filter_upwards [hG] with a ha
    rw [PathMeasurable.path_eq_raw ha.1]
  have heq : (fun ω => ((A ω).map (translate (-x)), h' ω)) =ᵐ[P]
      (fun a : Stage × HField => (a.1.path, a.2)) ∘
        (fun ω => (flowStage W VL VR ζ η x ω, h' ω)) := by
    filter_upwards [hAe, hlt, hco, htr] with ω hAω hζ hc ht
    have hr : Regular (η ω) ⊤ := by
      rw [hζ] at hc ht
      exact ⟨hc, ht⟩
    show ((A ω).map (translate (-x)), h' ω) = ((flowStage W VL VR ζ η x ω).path, h' ω)
    rw [hAω, hζ, map_translate_completedTrace hr x]
    exact (congrArg (fun c => (c, h' ω))
      (path_eq_completedTrace (a := flowStage W VL VR ζ η x ω) hζ)).symm
  have hcomp : AEMeasurable ((fun a : Stage × HField => (a.1.path, a.2)) ∘
      (fun ω => (flowStage W VL VR ζ η x ω, h' ω))) P := hg.comp_aemeasurable hlaw.1
  refine ⟨hcomp.congr heq.symm, ?_⟩
  have e1 : P.map (fun ω => ((A ω).map (translate (-x)), h' ω)) =
      P.map ((fun a : Stage × HField => (a.1.path, a.2)) ∘
        (fun ω => (flowStage W VL VR ζ η x ω, h' ω))) := Measure.map_congr heq
  have e2 := AEMeasurable.map_map_of_aemeasurable hg hlaw.1
  rw [hlaw.2] at e2
  exact e1.trans e2.symm

end IGBlueprint.Lib.N5_2

