import IGBlueprint.Lib.PrintedP4LineBanked
import IGBlueprint.Lib.N27_4FinOrder

/-!
# The flow line heights of the field along its own flow line, on any probability space

Also for a line with a finite lifetime, before that lifetime. The only condition of the height theorem is that the word
is ready at time 0, and a word which is not ready has a line with lifetime 0.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint.Lib.N62_8Fin IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {k x θ : ℝ} {b : Steps}
  {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}

/-- The line of the word, read on the field, is the completed trace of the flow line. -/
theorem line_eq_flow (hk : 0 < k) (hη : IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, b.line k x θ (h ω) = completedTrace (η ω) (ζ ω) := by
  obtain ⟨h', hT, -, hP⟩ := flow_path hk hη (A := fun ω => completedTrace (η ω) (ζ ω))
    (Eventually.of_forall fun _ => rfl)
  filter_upwards [IGBlueprint.Lib.N6_3Fin.ae_graph hk (word_ordered b k x θ) hP] with ω h1
  show (graphPath k (b.word k x θ) (pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) (h ω))).map
    (translate x) = _
  have h3 : pullAdd hWin (fun z => z + (x : ℂ)) (fun _ => θ * chi k) (h ω) = h' ω := IGBlueprint.Lib.N27_4Fin.translate_eq (hT ω)
  rw [h3, h1, IGBlueprint.Lib.N6_3Fin.map_translate_back]

/-- A word which is not ready has a line with lifetime 0. -/
theorem life_zero_of_not_ready (hη : IsFlowLine k b.value b.changes x θ P h η ζ)
    (hw : ¬ (b.word k x θ).ready) : ∀ᵐ ω ∂P, ζ ω = 0 := by
  have hth : ForceWord.ThresholdCondition (b.word k x θ).ρL (b.word k x θ).ρR 0 (b.word k x θ).xL (b.word k x θ).xR :=
    not_not.1 fun h => hw ⟨word_ordered b k x θ, h⟩
  obtain ⟨_, F, W, VL, VR, B, -, hC, -⟩ := hη
  have hE : Evolves k (b.word k x θ) P F (flowDrive W VL VR ζ) B := evolves_flow hC.1
  filter_upwards [hE.2.2.2.2.2] with ω hp
  obtain ⟨hw0, hL0, hR0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hnt, -, -⟩ := hp
  by_contra h0
  have h1 := hnt 0 (show ((0 : ℝ≥0) : ℝ≥0∞) < ζ ω by simpa using pos_iff_ne_zero.2 h0)
  rw [hw0] at h1
  simp only [hL0, hR0] at h1
  exact h1 hth

/-- **The heights of the field along its flow line**, at all times of the line in the half-plane, finite lifetime
included. -/
theorem flow_heights (hk : flowing k) (hb : b.valid) (hw : (b.word k x θ).ready) (hlaw : HasLawOn P h b.law)
    (hη : IsFlowLine k b.value b.changes x θ P h η ζ) :
    ∀ᵐ ω ∂P, ∀ r ∈ Ioo (0 : ℝ) 1,
      (boundaryPassage k θ (completedTrace (η ω) (ζ ω))).pos r ∈ H →
        Banked k (h ω) (boundaryPassage k θ (completedTrace (η ω) (ζ ω))) r := by
  have h1 := line_banked_everywhere k hk b hb x θ hw
  rw [← hlaw.2] at h1
  filter_upwards [ae_of_ae_map hlaw.1 h1, line_eq_flow hk.1 hη] with ω h2 h3
  rw [h3] at h2
  exact h2

end IGBlueprint.PrintedIV.Segment
