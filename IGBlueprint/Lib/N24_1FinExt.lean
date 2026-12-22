import IGBlueprint.Lib.N4_6Kernel
import IGBlueprint.Lib.N24_1FinCore
import IGBlueprint.Lib.N2_3KK
import InteractingSLE.Spec.Restart.Aux54Main
import InteractingSLE.Spec.Restart.Aux54Loc
import InteractingSLE.Spec.Restart.FlowStopIdentGRule
import InteractingSLE.Spec.Supplement.GW4LeafPiece
import InteractingSLE.Spec.Wire.RetMatchRegular

/-!
# Node 24.1: the stopped coupling is the start of a full coupling

`ExitFibre.exists_stage`: for a fibre whose clock is the first exit of its trace from a ball, the
stopped reference coupling extends to a completed coupling of the word on a larger space, whose trace
agrees with the given trace through the clock and whose field is the given field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N24_1Fin

open IGBlueprint IGBlueprint.Lib.N2_3 IGBlueprint.Lib.N2_3KK
open InteractingSLE.Restart InteractingSLE.Restart.DomainMarkov
open InteractingSLE.Sec7.PocketTraversal InteractingSLE.LawUnique

/-- The frozen stage of a coupling is generated and agrees with the coupling before the lifetime. -/
theorem ae_stageOfC {k : ℝ} (hk : 0 < k) {w : Word} (hw : w.ordered) {Ω : Type}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [hP : IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ}
    {W : ℝ≥0 → Ω → ℝ} {VL : Fin w.left.length → ℝ≥0 → Ω → ℝ} {VR : Fin w.right.length → ℝ≥0 → Ω → ℝ}
    {B : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞} {h : Ω → HField}
    (hC : IsOptionalHullCoupling k w.xL w.xR w.ρL w.ρR P 𝓕 W VL VR B ζ h) :
    ∀ᵐ ω ∂P, (stageOfC w W VL VR ζ ω).generated ∧ (stageOfC w W VL VR ζ ω).life = ζ ω ∧
      Continuous (stageOfC w W VL VR ζ ω).W ∧ (stageOfC w W VL VR ζ ω).W 0 = 0 ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < ζ ω → (stageOfC w W VL VR ζ ω).W t = W t ω := by
  have hE := hC.1
  obtain ⟨hEv, hfrz⟩ := StageLaw.evolves_driveOf hk hE
  have hgood : ∀ᵐ ω ∂P, StageLaw.Good k w (fun t => B t ω) (ζ ω) (fun t => W t ω)
      (fun i t => VL i t ω) (fun j t => VR j t ω) := by
    filter_upwards [hE.2.2.2.2, InteractingSLE.IsIntegratedSLEEvolution.ae_tendsto_threshold hE hk]
      with ω hp hl
    exact StageLaw.mkDrive_good hp fun x hx hT => by
      obtain ⟨a, b, c, hh, -⟩ := hl x hx hT
      exact ⟨a, b, c, hh⟩
  have hE' : IsIntegratedSLEEvolution k w.xL w.xR w.ρL w.ρR P (usualAugmentation 𝓕 P)
      (fun t ω => (stageOfC w W VL VR ζ ω).W t) (fun i t ω => (stageOfC w W VL VR ζ ω).toDrive.left w i t)
      (fun j t ω => (stageOfC w W VL VR ζ ω).toDrive.right w j t) B
      (fun ω => (stageOfC w W VL VR ζ ω).life) := hEv.2
  have h13 := InteractingSLE.IsIntegratedSLEEvolution.ae_exists_isGeneratingTrace (hE := hE') hk hw
  filter_upwards [h13, hfrz, hE'.2.2.2.2, hgood] with ω h1 h2 h3 h4
  obtain ⟨-, η₀, hη, hinf⟩ := h1
  exact ⟨StageLaw.generated_ctrace hη h2.1 h3.1 hinf, rfl, h2.1, h3.1, fun t ht => (h4.2.2 t ht).1⟩

theorem isGeneratingTrace_mono {w : ℝ≥0 → ℝ} {T T' : ℝ≥0∞} {η : ℝ≥0 → ℂ} (h : IsGeneratingTrace w T η)
    (hT : T' ≤ T) : IsGeneratingTrace w T' η :=
  ⟨h.1, h.2.1.mono fun _ ht => le_trans ht hT, fun t ht => h.2.2 t (lt_of_lt_of_le ht hT)⟩

/-- The clock of a fibre is the first exit of its trace from the ball of radius `R`. -/
structure ExitTrace {S : Type} [MeasurableSpace S] {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} (D : ExitFibre S xL xR ρL ρR) (R : ℝ) (Γ : S → ℝ≥0 → ℂ) :
    Prop where
  trace : ∀ᵐ ω ∂D.P, IsGeneratingTrace (D.W · ω) (D.e ω) (Γ ω)
  fin : ∀ᵐ ω ∂D.P, D.e ω ≠ ⊤
  inside : ∀ᵐ ω ∂D.P, ∀ s : ℝ≥0, (s : ℝ≥0∞) < D.e ω → ‖Γ ω s‖ < R
  exit : ∀ᵐ ω ∂D.P, ‖Γ ω (D.e ω).toNNReal‖ = R

namespace ExitFibre

variable {S : Type} [mS : MeasurableSpace S]

/-- The exit rule, read off killed histories. -/
def rule (nL nR : ℕ) (R : ℝ) : HistorySpace nL nR → ℝ≥0∞ :=
  FlowStopIdentG.hitRule (FlowStopIdentG.histTrace 0) (ball (0 : ℂ) R)ᶜ

theorem rule_eq {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} (D : ExitFibre S xL xR ρL ρR) {R : ℝ} {Γ : S → ℝ≥0 → ℂ}
    (hΓ : ExitTrace D R Γ) : ∀ᵐ ω ∂D.P, D.e ω = rule nL nR R (killedHistory D.W D.VL D.VR D.e ω) := by
  filter_upwards [hΓ.trace, hΓ.fin, hΓ.inside, hΓ.exit, D.ae_e_pos] with ω h1 h2 h3 h4 h5
  have hT : ((D.e ω).toNNReal : ℝ≥0∞) = D.e ω := ENNReal.coe_toNNReal h2
  have hcont : ContinuousOn (fun t => (D.W t ω, fun i => D.VL i t ω, fun j => D.VR j t ω))
      {t | (t : ℝ≥0∞) < D.e ω} :=
    ((D.continuous ω).prodMk ((continuous_pi fun i => (isForcePath_geomLW D.continuous _ ω i).1).prodMk
      (continuous_pi fun j => (isForcePath_geomRW D.continuous _ ω j).1))).continuousOn
  have h := FlowStopIdentG.hitRule_eq_of_hit (nL := nL) (nR := nR)
    (ψ := FlowStopIdentG.histTrace 0) (F := (ball (0 : ℂ) R)ᶜ) isOpen_ball.isClosed_compl
    (γ := killedHistory D.W D.VL D.VR D.e ω) (g := Γ ω) (T := (D.e ω).toNNReal)
    (ENNReal.toNNReal_pos h5.ne' h2) hT.symm
    (h1.2.1.mono fun s hs => by
      show (s : ℝ≥0∞) ≤ D.e ω
      rw [← hT]; exact ENNReal.coe_le_coe.2 hs)
    (fun s hs => by
      have := h3 s (by rw [← hT]; exact ENNReal.coe_lt_coe.2 hs)
      simpa using this)
    (by simp [h4])
    (fun p hp => FlowStopIdentG.histTrace_killedHistory hcont (D.zero ω)
      (by simpa using h1) (by rw [← hT]; exact hp))
  rw [rule, h, hT]

/-- **The full coupling extending the fibre.** -/
theorem exists_stage {w : Word} (hw : w.ordered) (D : ExitFibre S w.xL w.xR w.ρL w.ρR) {R : ℝ}
    {Γ : S → ℝ≥0 → ℂ} (hΓ : ExitTrace D R Γ) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P') (π : Ω' → S)
      (X : Ω' → Stage), Measurable X ∧ Measurable π ∧ P'.map π = D.tilt ∧
      (∀ N : Set S, (∀ᵐ p ∂P', π p ∈ N) → ∀ᵐ ω ∂D.tilt, ω ∈ N) ∧
      coupled D.κ w = P'.map (fun p => (X p, D.field (π p))) ∧
      ∀ᵐ p ∂P', (X p).generated ∧ D.e (π p) ≤ (X p).life ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ D.e (π p) → (X p).η t = Γ (π p) t := by
  obtain ⟨ν, hν, 𝓕, B, hSC⟩ := D.exists_stoppedHullCoupling
  have hfst : ∀ {q : S → Prop}, (∀ᵐ ω ∂D.tilt, q ω) → ∀ᵐ p ∂D.tilt.prod ν, q p.1 := fun h =>
    ConverseBefore.ae_fst_of_ae (P₀ := ν) h
  have hrule := hfst (D.tilt_ac.ae_le (D.rule_eq hΓ))
  have hfrz : ∀ᵐ p ∂D.tilt.prod ν, ∀ T : ℝ≥0, (T : ℝ≥0∞) = D.e p.1 → ∀ t : ℝ≥0, T ≤ t →
      D.W t p.1 = D.W T p.1 := ae_of_all _ fun p T hT t ht => by
    rw [D.frozen p.1 t (by rw [← hT]; exact ENNReal.coe_le_coe.2 ht), ← hT, ENNReal.toNNReal_coe]
  obtain ⟨C, mC, K, hK, 𝓕', W', VL', VR', B', ζ', hC, hag⟩ :=
    Aux54.stoppedHullExtendRStatement.{0} D.κ_pos w.xL w.xR w.ρL w.ρR hw (rule _ _ R)
      (FlowStopIdentG.measurable_hitRule (fun p => FlowStopIdentG.measurable_histTrace 0 _) _)
      (FlowStopIdentG.isStrongGalmarino_hitRule (FlowStopIdentG.isNonAnticipating_histTrace 0) _).isHistGalmarino
      (D.tilt.prod ν) 𝓕 _ _ _ B _ _ hSC hrule (Aux54.isRegularStop_of_frozen hSC hfrz)
  refine ⟨(S × (ℕ → ℝ)) × C, inferInstance, (D.tilt.prod ν) ⊗ₘ K, inferInstance, fun p => p.1.1,
    stageOfC w W' VL' VR' ζ', N4_6.measurable_stageOfC hC, measurable_fst.comp measurable_fst, ?_, ?_, ?_, ?_⟩
  · have e1 : ((D.tilt.prod ν) ⊗ₘ K).map Prod.fst = D.tilt.prod ν := by
      rw [← Measure.fst, Measure.fst_compProd]
    have e2 : (D.tilt.prod ν).map Prod.fst = D.tilt := Measure.map_fst_prod.trans (by simp)
    rw [show (fun p : (S × (ℕ → ℝ)) × C => p.1.1) = Prod.fst ∘ Prod.fst from rfl,
      ← Measure.map_map measurable_fst measurable_fst, e1, e2]
  · intro N hN
    have h1 : ∀ᵐ q ∂D.tilt.prod ν, q.1 ∈ N := by
      have h2 := Measure.ae_ae_of_ae_compProd hN
      filter_upwards [h2] with q hq
      by_contra hc
      have h3 : ∀ᵐ c ∂K q, False := hq.mono fun c hc' => hc hc'
      rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot] at h3
      exact IsProbabilityMeasure.ne_zero (K q) h3
    exact ConverseBefore.ae_of_ae_fst (P₀ := ν) h1
  · have hμ := isCoupledLaw_of_coupling D.κ_pos hw hC
    exact isCoupledLaw_unique D.κ_pos hw (Classical.epsilon_spec ⟨_, hμ⟩) hμ
  · have hΓ' : ∀ᵐ p ∂(D.tilt.prod ν) ⊗ₘ K, IsGeneratingTrace (D.W · p.1.1) (D.e p.1.1) (Γ p.1.1) := by
      have h1 := hfst (D.tilt_ac.ae_le hΓ.trace)
      have e1 : ((D.tilt.prod ν) ⊗ₘ K).map Prod.fst = D.tilt.prod ν := by
        rw [← Measure.fst, Measure.fst_compProd]
      rw [← e1] at h1
      exact ae_of_ae_map measurable_fst.aemeasurable h1
    filter_upwards [ae_stageOfC D.κ_pos hw hC, hag, hΓ'] with p h1 h2 h3
    obtain ⟨hgen, hlife, hWc, hW0, hWag⟩ := h1
    have hle : D.e p.1.1 ≤ (stageOfC w W' VL' VR' ζ' p).life := by rw [hlife]; exact h2.1
    refine ⟨hgen, hle, ?_⟩
    have h4 : IsGeneratingTrace (D.W · p.1.1) (D.e p.1.1) (stageOfC w W' VL' VR' ζ' p).η := by
      refine StoppedK2.isGeneratingTrace_congr (fun t ht => ?_) (isGeneratingTrace_mono hgen.1 hle)
      rw [hWag t (ht.trans_le h2.1)]
      exact (h2.2 t ht.le (ht.trans_le h2.1)).1
    exact Theorem14.GW4Leaf.eqOn_of_isGeneratingTrace h3 h4 (D.continuous p.1.1).continuousOn (D.zero p.1.1)

end ExitFibre

end IGBlueprint.Lib.N24_1Fin
