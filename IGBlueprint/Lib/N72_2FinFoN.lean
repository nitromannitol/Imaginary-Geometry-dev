import IGBlueprint.Lib.N24_1FinExt
import IGBlueprint.Lib.N72_2FinFoE

/-!
# Node 72.2, FollowStep: the full coupling which extends a fibre with a general window

`exists_stage` is the statement of `N24_1FinExt` for the first exit from an open set `V`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory Filter Set Topology Metric InteractingSLE
open scoped NNReal ENNReal ComplexConjugate Interval

namespace IGBlueprint.Lib.N72_2Fin.Fo

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.SW IGBlueprint.Lib.WinDet IGBlueprint.Lib.GapPath
  IGBlueprint.Lib.ChartPath IGBlueprint.Lib.N21_1Pair
open QuantumZipper (fwdMap fwdHull)
open InteractingSLE.MartChar.RealFlow (rightImg)
open IGBlueprint.Lib.N24_1Fin

open ProbabilityTheory
open IGBlueprint.Lib.N2_3 IGBlueprint.Lib.N2_3KK
open InteractingSLE.Restart InteractingSLE.Restart.DomainMarkov
open InteractingSLE.Sec7.PocketTraversal InteractingSLE.LawUnique

/-- The clock of a fibre is the first exit of its trace from the open set `V`. -/
structure ExitV {S : Type} [MeasurableSpace S] {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} (D : ExitFibre S xL xR ρL ρR) (V : Set ℂ) (Γ : S → ℝ≥0 → ℂ) :
    Prop where
  trace : ∀ᵐ ω ∂D.P, IsGeneratingTrace (D.W · ω) (D.e ω) (Γ ω)
  fin : ∀ᵐ ω ∂D.P, D.e ω ≠ ⊤
  inside : ∀ᵐ ω ∂D.P, ∀ s : ℝ≥0, (s : ℝ≥0∞) < D.e ω → Γ ω s ∈ V
  exit : ∀ᵐ ω ∂D.P, Γ ω (D.e ω).toNNReal ∉ V

namespace ExitFibre

open IGBlueprint.Lib.N24_1Fin.ExitFibre
variable {S : Type} [mS : MeasurableSpace S]

/-- The exit rule, read off killed histories. -/
def rule (nL nR : ℕ) (V : Set ℂ) : HistorySpace nL nR → ℝ≥0∞ :=
  FlowStopIdentG.hitRule (FlowStopIdentG.histTrace 0) Vᶜ

theorem rule_eq {nL nR : ℕ} {xL : Fin nL → ℝ} {xR : Fin nR → ℝ}
    {ρL : Fin nL → ℝ} {ρR : Fin nR → ℝ} (D : ExitFibre S xL xR ρL ρR) {V : Set ℂ} (hV : IsOpen V) {Γ : S → ℝ≥0 → ℂ}
    (hΓ : ExitV D V Γ) : ∀ᵐ ω ∂D.P, D.e ω = rule nL nR V (killedHistory D.W D.VL D.VR D.e ω) := by
  filter_upwards [hΓ.trace, hΓ.fin, hΓ.inside, hΓ.exit, D.ae_e_pos] with ω h1 h2 h3 h4 h5
  have hT : ((D.e ω).toNNReal : ℝ≥0∞) = D.e ω := ENNReal.coe_toNNReal h2
  have hcont : ContinuousOn (fun t => (D.W t ω, fun i => D.VL i t ω, fun j => D.VR j t ω))
      {t | (t : ℝ≥0∞) < D.e ω} :=
    ((D.continuous ω).prodMk ((continuous_pi fun i => (isForcePath_geomLW D.continuous _ ω i).1).prodMk
      (continuous_pi fun j => (isForcePath_geomRW D.continuous _ ω j).1))).continuousOn
  have h := FlowStopIdentG.hitRule_eq_of_hit (nL := nL) (nR := nR)
    (ψ := FlowStopIdentG.histTrace 0) (F := Vᶜ) hV.isClosed_compl
    (γ := killedHistory D.W D.VL D.VR D.e ω) (g := Γ ω) (T := (D.e ω).toNNReal)
    (ENNReal.toNNReal_pos h5.ne' h2) hT.symm
    (h1.2.1.mono fun s hs => by
      show (s : ℝ≥0∞) ≤ D.e ω
      rw [← hT]; exact ENNReal.coe_le_coe.2 hs)
    (fun s hs => by
      exact not_not.2 (h3 s (by rw [← hT]; exact ENNReal.coe_lt_coe.2 hs)))
    h4
    (fun p hp => FlowStopIdentG.histTrace_killedHistory hcont (D.zero ω)
      (by simpa using h1) (by rw [← hT]; exact hp))
  rw [rule, h, hT]

/-- **The full coupling extending the fibre.** -/
theorem exists_stage {w : Word} (hw : w.ordered) (D : ExitFibre S w.xL w.xR w.ρL w.ρR) {V : Set ℂ} (hV : IsOpen V)
    {Γ : S → ℝ≥0 → ℂ} (hΓ : ExitV D V Γ) :
    ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P') (π : Ω' → S)
      (X : Ω' → Stage), Measurable X ∧ Measurable π ∧ P'.map π = D.tilt ∧
      (∀ N : Set S, (∀ᵐ p ∂P', π p ∈ N) → ∀ᵐ ω ∂D.tilt, ω ∈ N) ∧
      coupled D.κ w = P'.map (fun p => (X p, D.field (π p))) ∧
      ∀ᵐ p ∂P', (X p).generated ∧ D.e (π p) ≤ (X p).life ∧
        ∀ t : ℝ≥0, (t : ℝ≥0∞) ≤ D.e (π p) → (X p).η t = Γ (π p) t := by
  obtain ⟨ν, hν, 𝓕, B, hSC⟩ := D.exists_stoppedHullCoupling
  have hfst : ∀ {q : S → Prop}, (∀ᵐ ω ∂D.tilt, q ω) → ∀ᵐ p ∂D.tilt.prod ν, q p.1 := fun h =>
    ConverseBefore.ae_fst_of_ae (P₀ := ν) h
  have hrule := hfst (D.tilt_ac.ae_le (rule_eq D hV hΓ))
  have hfrz : ∀ᵐ p ∂D.tilt.prod ν, ∀ T : ℝ≥0, (T : ℝ≥0∞) = D.e p.1 → ∀ t : ℝ≥0, T ≤ t →
      D.W t p.1 = D.W T p.1 := ae_of_all _ fun p T hT t ht => by
    rw [D.frozen p.1 t (by rw [← hT]; exact ENNReal.coe_le_coe.2 ht), ← hT, ENNReal.toNNReal_coe]
  obtain ⟨C, mC, K, hK, 𝓕', W', VL', VR', B', ζ', hC, hag⟩ :=
    Aux54.stoppedHullExtendRStatement.{0} D.κ_pos w.xL w.xR w.ρL w.ρR hw (rule _ _ V)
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

end IGBlueprint.Lib.N72_2Fin.Fo
