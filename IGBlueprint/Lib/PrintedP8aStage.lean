import IGBlueprint.Boundary
import IGBlueprint.Lib.N2_8Transfer
import IGBlueprint.Lib.N4_3Start
import IGBlueprint.Lib.N5_2P
import IGBlueprint.Lib.N5_2Q
import IGBlueprint.Lib.N5_2T
import IGBlueprint.Lib.N5_2Y
import IGBlueprint.Lib.N61_1U
import IGBlueprint.Lib.StageLaw
import InteractingSLE.Spec.Exist.StagedCongr

/-!
# A boundary flow line as the path of a stage with a frozen driver

The driver of a flow line is only constrained before its lifetime.  Freezing it gives a stage whose coupling
with the translated field is still an optional hull coupling, and whose path is the flow line moved to the
origin.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.PrintedIV

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.StageLaw

/-- The optional hull coupling is kept when the driver and the force points change only after the lifetime. -/
theorem coupling_congr_drive {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {κ : ℝ} {nL nR : ℕ}
    {xL : Fin nL → ℝ} {xR : Fin nR → ℝ} {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} {𝓕 𝓖 : Filtration ℝ≥0 mΩ}
    {W W' : ℝ≥0 → Ω → ℝ} {VL VL' : Fin nL → ℝ≥0 → Ω → ℝ} {VR VR' : Fin nR → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → LQGMetric.DistOn InteractingSLE.upperHalfPlaneOpens}
    (hC : InteractingSLE.IsOptionalHullCoupling κ xL xR ρL ρR P 𝓕 W VL VR B ζ h)
    (hE' : InteractingSLE.IsIntegratedSLEEvolution κ xL xR ρL ρR P 𝓖 W' VL' VR' B ζ)
    (hag : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
      W' t ω = W t ω ∧ (∀ i, VL' i t ω = VL i t ω) ∧ ∀ j, VR' j t ω = VR j t ω) :
    InteractingSLE.IsOptionalHullCoupling κ xL xR ρL ρR P 𝓖 W' VL' VR' B ζ h := by
  obtain ⟨-, hhm, hgff, hX, hcl⟩ := hC
  have hX' := InteractingSLE.Coupling.IsIntegratedSLEEvolution.isMeasurableKilledDriving hE'
  refine ⟨hE', hhm, hgff, hX', fun τ hτ hτζ => ?_⟩
  have hAB : ∀ᵐ ω ∂P, InteractingSLE.Exist.AgreeBefore W W' VL VL' VR VR' ζ ζ ω := by
    filter_upwards [hag] with ω hω
    exact ⟨rfl, fun t ht => hω t ht⟩
  have hfilt : InteractingSLE.drivingFiltration P hX = InteractingSLE.drivingFiltration P hX' :=
    InteractingSLE.Exist.drivingFiltration_congr_ae hX hX' hAB
  have hτ₀ : IsStoppingTime (InteractingSLE.drivingFiltration P hX) τ := by rw [hfilt]; exact hτ
  have hσ : hτ₀.measurableSpace = hτ.measurableSpace :=
    InteractingSLE.Exist.measurableSpace_congr hfilt hτ₀ hτ
  have hτζ₀ : ∀ᵐ ω ∂P, (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞) < ζ ω := by
    filter_upwards [hτζ] with ω h1
    rw [InteractingSLE.Exist.Staged.coe_untopD_of_lt h1]; exact h1
  obtain ⟨hloc, hform⟩ := hcl τ hτ₀ hτζ
  have hgood : ∀ᵐ ω ∂P, (((τ ω).untopD 0 : ℝ≥0) : ℝ≥0∞) < ζ ω ∧ ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω →
      W' t ω = W t ω ∧ (∀ i, VL' i t ω = VL i t ω) ∧ ∀ j, VR' j t ω = VR j t ω := by
    filter_upwards [hτζ₀, hag] with ω h1 h2
    exact ⟨h1, h2⟩
  refine ⟨InteractingSLE.Exist.Staged.IsLocalSet.congr_ae hloc (hgood.mono fun ω hω =>
    InteractingSLE.Exist.Staged.fwdHull_eq_of_agree (fun t ht => (hω.2 t ht).1) hω.1), ?_⟩
  intro u' hu' φ
  classical
  set dL : Ω → Fin nL → ℝ := fun ω i => VL i ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω with hdL
  set dR : Ω → Fin nR → ℝ := fun ω j => VR j ((τ ω).untopD 0) ω - W ((τ ω).untopD 0) ω with hdR
  set dL' : Ω → Fin nL → ℝ := fun ω i => VL' i ((τ ω).untopD 0) ω - W' ((τ ω).untopD 0) ω with hdL'
  set dR' : Ω → Fin nR → ℝ := fun ω j => VR' j ((τ ω).untopD 0) ω - W' ((τ ω).untopD 0) ω with hdR'
  set u : Ω → ℂ → ℝ := fun ω => if dL' ω = dL ω ∧ dR' ω = dR ω then u' ω else
    (InteractingSLE.Spec.Provider.existsUnique_isBoundedHarmonicExtension_forceBoundaryData (κ := κ) (ρL := ρL)
      (ρR := ρR) (vL := dL ω) (vR := dR ω)).choose with hudef
  have hu : ∀ ω, InteractingSLE.IsBoundedHarmonicExtension (InteractingSLE.forceBoundaryData κ ρL ρR (dL ω) (dR ω))
      (InteractingSLE.forceJumpSet (dL ω) (dR ω)) (u ω) := by
    intro ω
    by_cases hω : dL' ω = dL ω ∧ dR' ω = dR ω
    · have := hu' ω
      change InteractingSLE.IsBoundedHarmonicExtension
        (InteractingSLE.forceBoundaryData κ ρL ρR (dL' ω) (dR' ω))
        (InteractingSLE.forceJumpSet (dL' ω) (dR' ω)) (u' ω) at this
      rw [hω.1, hω.2] at this
      simp only [hudef, hω, and_self, ↓reduceIte]
      exact this
    · simp only [hudef, hω, ↓reduceIte]
      exact (InteractingSLE.Spec.Provider.existsUnique_isBoundedHarmonicExtension_forceBoundaryData (κ := κ)
        (ρL := ρL) (ρR := ρR) (vL := dL ω) (vR := dR ω)).choose_spec.1
  have hold := hform u hu φ
  rw [hσ] at hold
  filter_upwards [hold, hgood] with ω hω ⟨hτω, hW⟩ hdisj
  have hW1 : ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → W' t ω = W t ω := fun t ht => (hW t ht).1
  have hhull := InteractingSLE.Exist.Staged.fwdHull_eq_of_agree hW1 hτω
  have hEq := InteractingSLE.Exist.Staged.eqOn_Icc_of_agree hW1 hτω
  have hWτ : W' ((τ ω).untopD 0) ω = W ((τ ω).untopD 0) ω := hW1 _ hτω
  have hd : dL' ω = dL ω ∧ dR' ω = dR ω :=
    ⟨funext fun i => by simp only [hdL, hdL', (hW _ hτω).2.1 i, hWτ],
      funext fun j => by simp only [hdR, hdR', (hW _ hτω).2.2 j, hWτ]⟩
  rw [hhull] at hdisj
  rw [hω hdisj]
  have huω : u ω = u' ω := by simp only [hudef, hd, and_self, ↓reduceIte]
  have hint : (∫ z, InteractingSLE.couplingMean κ (fun s : ℝ => W s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0) (u' ω) z
        * φ z) =
      ∫ z, InteractingSLE.couplingMean κ (fun s : ℝ => W' s.toNNReal ω) ((τ ω).untopD 0 : ℝ≥0) (u' ω) z * φ z := by
    congr 1
    funext z
    congr 1
    exact InteractingSLE.Sec7.Lemma71B.couplingMean_congr ((τ ω).untopD 0).2 hEq κ (u' ω) z
  rw [huω, InteractingSLE.Exist.Staged.loewnerGreenEnergy_congr hEq, hint]

/-- A generating trace only sees the driver before the lifetime. -/
theorem generatingTrace_congr_drive {w w' : ℝ≥0 → ℝ} {T : ℝ≥0∞} {η : ℝ≥0 → ℂ}
    (h : InteractingSLE.IsGeneratingTrace w T η) (hw : ∀ t : ℝ≥0, (t : ℝ≥0∞) < T → w' t = w t) :
    InteractingSLE.IsGeneratingTrace w' T η :=
  ⟨h.1, h.2.1, fun t ht => by
    rw [InteractingSLE.Exist.Staged.fwdHull_eq_of_agree hw ht]; exact h.2.2 t ht⟩

/-- The trace which a frozen driver reads off is the given trace, stopped at the lifetime. -/
theorem ctrace_of_generating {a : Drive} {η₀ : ℝ≥0 → ℂ}
    (hη : InteractingSLE.IsGeneratingTrace a.W a.life η₀) (hw : Continuous a.W) (hw0 : a.W 0 = 0) :
    ctrace a = fun t : ℝ≥0 => η₀ (min (t : ℝ≥0∞) a.life).toNNReal := by
  have hdt : (InteractingSLE.LP.drivingTrace (a.life, a.W)).2 =
      fun t : ℝ≥0 => η₀ (min (t : ℝ≥0∞) a.life).toNNReal :=
    congrArg Prod.snd (InteractingSLE.LP.drivingTrace_eq hη hw.continuousOn hw0 fun _ _ => rfl)
  have hcont : Continuous fun t : ℝ≥0 => η₀ (min (t : ℝ≥0∞) a.life).toNNReal := by
    refine hη.2.1.comp_continuous ?_ fun t => ?_
    · exact ENNReal.continuousOn_toNNReal.comp_continuous (ENNReal.continuous_coe.min continuous_const)
        fun t => ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _)
    · show ((min (t : ℝ≥0∞) a.life).toNNReal : ℝ≥0∞) ≤ a.life
      rw [ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_left _ _))]
      exact min_le_right _ _
  unfold ctrace
  rw [hdt]
  exact creg_eq hcont

/-- The completed trace of a flow line is the path of the stage of its trace moved to the origin. -/
theorem completedTrace_eq_map_stage {a : Stage} (ha : a.generated) {η : ℝ≥0 → ℂ} {x : ℝ}
    (hη : ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ a.life → a.η t = η t - x) :
    completedTrace η a.life = a.path.map (translate x) := by
  show Curve.ofFun (N5_2.ctFun η a.life) = (Curve.ofFun a.fromTime).map (translate x)
  rw [N5_2.map_ofFun (N4_3Start.fromTime_continuousOn ha) (N5_2.continuous_translate _)]
  congr 1
  funext u
  by_cases hu : u < 1
  · simp only [Function.comp_apply, Stage.fromTime, N5_2.ctFun, ite_eq_left hu]
    set s : ℝ≥0 := (u / (1 - u)).toNNReal
    set m : ℝ≥0 := (min a.life (s : ℝ≥0∞)).toNNReal
    have hm : (m : ℝ≥0∞) = min a.life (s : ℝ≥0∞) :=
      ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
    have hs : a.η s = a.η m := by
      rcases le_total (s : ℝ≥0∞) a.life with h | h
      · have : m = s := by simp only [m, min_eq_right h, ENNReal.toNNReal_coe]
        rw [this]
      · have : m = a.life.toNNReal := by simp only [m, min_eq_left h]
        rw [this]
        exact ha.2.2.1 s h
    rw [hs, hη m (hm.le.trans (min_le_left _ _))]
    simp only [translate, atInfinity, pt, OnePoint.map_some]
    exact congrArg _ (sub_add_cancel _ _).symm
  · simp only [Function.comp_apply, N5_2.ctFun, ite_eq_right hu, Stage.fromTime, Stage.endPoint]
    split_ifs with h
    · simp only [translate, atInfinity, pole]
      rfl
    · rw [hη _ (ENNReal.coe_toNNReal h).le]
      simp only [translate, atInfinity, pt, OnePoint.map_some]
      exact congrArg _ (sub_add_cancel _ _).symm

/-- **A flow line is the path of a frozen stage** of the word of its data, coupled with the translated field. -/
theorem exists_stage_of_flow_line {Ω : Type} [mΩ : MeasurableSpace Ω] {k x θ : ℝ} (hk : 0 < k) {b : Steps}
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}
    (hF : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∃ (𝓕 : Filtration ℝ≥0 mΩ) (Y : Ω → Stage) (B : ℝ≥0 → Ω → ℝ) (h' : Ω → HField),
      (∀ ω, InteractingSLE.IsTranslateAddConst x (θ * QuantumZipper.chiC k) (h ω) (h' ω)) ∧
      Measurable Y ∧ SignedCoupling k (b.word k x θ) P 𝓕 Y B h' ∧
      (∀ᵐ ω ∂P, (Y ω).toDrive.frozen (b.word k x θ) ∧ (Y ω).generated) ∧
      ∀ᵐ ω ∂P, completedTrace (η ω) (ζ ω) = (Y ω).path.map (translate x) := by
  have hF' := hF
  obtain ⟨h', F, W, VL, VR, B, htr, hC, hgen⟩ := hF'
  set w := b.word k x θ with hw
  set S := N5_2.flowStage W VL VR ζ η x with hS
  obtain ⟨-, hC₁, hgen₁⟩ := N5_2.signed_flow hC hgen
  have hE := hC₁.1
  set D := driveOf w (fun t ω => (S ω).W t) (fun i t ω => (S ω).toDrive.left w i t)
    (fun j t ω => (S ω).toDrive.right w j t) (fun ω => (S ω).life) with hD
  obtain ⟨hEv, hfr⟩ := evolves_driveOf hk hE
  have hDm : Measurable D := measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  have hgood : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : ℝ≥0∞) < (S ω).life → (D ω).W t = (S ω).W t ∧
      (∀ i, (D ω).left w i t = (S ω).toDrive.left w i t) ∧
      ∀ j, (D ω).right w j t = (S ω).toDrive.right w j t := by
    filter_upwards [hE.2.2.2.2, InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE hk]
      with ω hp hl
    exact (mkDrive_good hp fun y hy hT => by
      obtain ⟨a, b', c, hh, -⟩ := hl y hy hT
      exact ⟨a, b', c, hh⟩).2.2
  have h0 : ∀ᵐ ω ∂P, (D ω).W 0 = 0 := by
    filter_upwards [hEv.2.2.2.2.2] with ω hp
    exact hp.1
  have hgen₂ : ∀ᵐ ω ∂P, InteractingSLE.IsGeneratingTrace (D ω).W (D ω).life (S ω).η := by
    filter_upwards [hgen₁, hgood] with ω h1 h2
    exact generatingTrace_congr_drive h1 fun t ht => (h2 t ht).1
  have htrans := N5_2.ae_transient hk (N5_2.word_ordered b k x θ) hF
  have hY : ∀ᵐ ω ∂P, (N61_1.mkStage (D ω)).generated ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ ζ ω → (N61_1.mkStage (D ω)).η t = η ω t - x := by
    filter_upwards [hgen₂, h0, htrans] with ω h1 h2 h3
    have hc : Continuous (D ω).W := (continuous_driveOf ω).1
    refine ⟨generated_ctrace h1 hc h2 fun htop => ?_, fun t ht => ?_⟩
    · have h4 := N2_8Transfer.tendsto_norm_of_pole (h3 htop)
      refine tendsto_atTop_mono (fun t => ?_) (tendsto_atTop_add_const_right _ (-‖(x : ℂ)‖) h4)
      show ‖η ω t‖ + -‖(x : ℂ)‖ ≤ ‖η ω t - x‖
      linarith [norm_sub_norm_le (η ω t) (x : ℂ)]
    · show ctrace (D ω) t = η ω t - x
      rw [ctrace_of_generating h1 hc h2]
      show η ω (min (t : ℝ≥0∞) (ζ ω)).toNNReal - x = η ω t - x
      rw [min_eq_left ht, ENNReal.toNNReal_coe]
  refine ⟨InteractingSLE.usualAugmentation F P, fun ω => N61_1.mkStage (D ω), B, h', htr,
    N61_1.measurable_mkStage.comp hDm, ⟨inferInstance, coupling_congr_drive hC₁ hEv.2 hgood, ?_⟩, ?_, ?_⟩
  · filter_upwards [hY] with ω h1
    exact h1.1.1
  · filter_upwards [hY, hfr] with ω h1 h2
    exact ⟨h2, h1.1⟩
  · filter_upwards [hY] with ω h1
    exact completedTrace_eq_map_stage h1.1 h1.2

end IGBlueprint.PrintedIV
