import IGBlueprint.Lib.N16_1FinWord
import IGBlueprint.Lib.N15_1Range
import IGBlueprint.Lib.N5_2F
import IGBlueprint.Lib.ExtYuLaw
import InteractingSLE.Spec.AuditFix.FrontierInputs

/-!
# Node 16.1: the path of a flow-line driver

`driver_path`: for a flow-line driver of legal data, the stage of the driver and its generating trace:
infinite lifetime, `drvPath` is the path of the stage, and the law of the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace IGBlueprint.Lib.N16_1Fin

open IGBlueprint IGBlueprint.Lib.FlowLineLaw IGBlueprint.Lib.GFFField
open InteractingSLE

/-- A complete stage with a continuous driver from `0`. -/
def Nice (a : Stage) : Prop := a.generated ∧ a.life = ⊤ ∧ Continuous a.W ∧ a.W 0 = 0

theorem Nice.trace {a : Stage} (h : Nice a) : IsGeneratingTrace a.W ⊤ a.η := h.2.1 ▸ h.1.1

theorem Nice.cont {a : Stage} (h : Nice a) : Continuous a.η := by
  have := h.trace.2.1
  simp only [le_top, ofPred_true] at this
  exact continuousOn_univ.1 this

theorem Nice.drvPath {a : Stage} (h : Nice a) : drvPath a.W ⊤ = a.path := by
  rw [← N61_1.pathOf_killed ⟨[], []⟩ h.1 h.2.2.1 h.2.2.2]
  have hW : StageLaw.frzVal 0 ⊤ a.W = a.W := by
    funext t; simp [StageLaw.frzVal]
  refine N19_4Add.pathOf_killed_congr _ _ ?_ h.2.1.symm
  show StageLaw.frzPath 0 ⊤ a.W = a.W
  rw [StageLaw.frzPath_eq (by rw [hW]; exact h.2.2.1), hW]

/-- The tip of the chain of a nice stage in any chart. -/
theorem Nice.tip {a : Stage} (h : Nice a) (t : ℝ≥0) :
    Tendsto (fun y : ℝ => QuantumZipper.fwdMapInv (fun s : ℝ => a.W s.toNNReal) t (y * Complex.I))
      (𝓝[>] 0) (𝓝 (a.η t)) :=
  h.trace.tendsto_fwdMapInv_mul_I h.2.2.1.continuousOn h.2.2.2 ENNReal.coe_lt_top

theorem Nice.tipSet {a : Stage} (h : Nice a) : Chart.id.tipSet a.W ⊤ = range a.η := by
  ext z
  constructor
  · rintro ⟨t, -, ht⟩
    exact ⟨t, tendsto_nhds_unique (h.tip t) ht⟩
  · rintro ⟨t, rfl⟩
    exact ⟨t, le_top, h.tip t⟩

theorem word_flow (κ : ℝ) (b : ℝ → ℝ) (J : Finset ℝ) (θ : ℝ) :
    (Steps.mk b J).word κ 0 θ = flowWord κ b J θ := rfl

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **The path of a flow-line driver of legal data.** -/
theorem driver_path {κ : ℝ} (hκ : 0 < κ) {b : ℝ → ℝ} {J : Finset ℝ} {θ : ℝ}
    {h : Ω → LQGMetric.DistOn upperHalfPlaneOpens} {W : ℝ≥0 → Ω → ℝ} {ζ : Ω → ℝ≥0∞}
    (hF : IsFlowLineDriver κ b J θ P h W ζ) (hl : (flowWord κ b J θ).legal) :
    AEMeasurable (fun ω => drvPath (fun t => W t ω) (ζ ω)) P ∧
      P.map (fun ω => drvPath (fun t => W t ω) (ζ ω)) = chordal κ (flowWord κ b J θ) ∧
      ∀ᵐ ω ∂P, ζ ω = ⊤ ∧ ∃ a : Stage, Nice a ∧ (a.W = fun t => W t ω) ∧
        drvPath (fun t => W t ω) (ζ ω) = a.path := by
  refine ⟨?_, (chordal_flowWord hκ hF).symm, ?_⟩
  · obtain ⟨h₁, 𝓕, VL, VR, B, _, hC⟩ := hF
    obtain ⟨VL', VR', hE⟩ := evolution_wordOf hC.1
    exact ExtYu.aemeasurable_drvPath (w := flowWord κ b J θ) hκ hE
  have hγ := Theorem14.GW2aSingle.ae_chosenTrace InteractingSLE.Wire.T14Asm7.h13 hκ hF
  have hline : IsFlowLine κ b J 0 θ P h (Theorem14.GW2aSingle.chosenTrace W ζ) ζ := by
    obtain ⟨h₁, 𝓕, VL, VR, B, h2, hC⟩ := hF
    refine ⟨h₁, 𝓕, W, VL, VR, B, h2, hC, ?_⟩
    filter_upwards [hγ] with ω hω
    simpa using hω.1
  have hlife := N5_2.ae_life_top (b := Steps.mk b J) hκ hl hline
  filter_upwards [hγ, hlife, Supp8.GB6.ae_driver_zero_continuousOn hF] with ω h1 h2 h3
  refine ⟨h2, ?_⟩
  rw [h2] at h1 h3 ⊢
  have hWc : Continuous fun t => W t ω := by
    have hc := h3.2
    simp only [ENNReal.coe_lt_top, ofPred_true] at hc
    exact continuousOn_univ.1 hc
  set a : Stage := ⟨⟨fun t => W t ω, fun _ _ _ => 0, ⊤⟩, Theorem14.GW2aSingle.chosenTrace W ζ ω⟩ with ha
  have hη := h1.2 rfl
  have hn : Nice a := by
    refine ⟨⟨h1.1, fun t ht => ?_, fun t ht => ?_, fun _ => ?_⟩, rfl, hWc, h3.1⟩
    · exact StageLaw.im_nonneg_of_isGeneratingTrace h1.1 hWc.continuousOn h3.1 ht
    · exact absurd (top_le_iff.1 ht) ENNReal.coe_ne_top
    · have h4 := tendsto_norm_atTop_iff_cobounded.1 hη
      rw [Metric.cobounded_eq_cocompact, ← coclosedCompact_eq_cocompact] at h4
      exact OnePoint.tendsto_coe_infty.comp h4
  exact ⟨a, hn, rfl, hn.drvPath⟩

end IGBlueprint.Lib.N16_1Fin
