import IGBlueprint.Lib.PrintedP8eHeights
import IGBlueprint.Lib.PrintedP8eStage
import IGBlueprint.Lib.PrintedP8eMean
import IGBlueprint.Lib.PrintedP8eLimits

/-!
# The stopped line when a first move is impossible

The lifetime is zero, so the stopped line is the starting point, the mean is the mean without
observation, and no time of a bank is before the end.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace IGBlueprint.PrintedIV.Segment

open IGBlueprint IGBlueprint.Lib InteractingSLE

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {k x θ : ℝ} {b : Steps}
  {h : Ω → HField} {η : Ω → ℝ≥0 → ℂ} {ζ : Ω → ℝ≥0∞}

theorem sample_idle [IsProbabilityMeasure P] (hk : flowing k) (hb : b.valid)
    (hh : InteractingSLE.IsGFFWithBoundaryData P h b.value b.changes) (hlaw : HasLawOn P h b.law)
    (hη : InteractingSLE.IsFlowLine k b.value b.changes x θ P h η ζ) (τ : Ω → ℝ≥0∞)
    (hw : ¬ (b.word k x θ).ready) :
    let last : Ω → ℝ≥0∞ := fun ω => min (τ ω) (ζ ω)
    let stop : Ω → ℝ≥0 → ℂ := fun ω s => η ω (min (s : ℝ≥0∞) (last ω)).toNNReal
    let seg : Ω → Set ℂ := fun ω => closure (range (stop ω))
    let rest : Ω → Set ℂ := fun ω => H \ seg ω
    ∃ M : Ω → HField,
      (∀ᵐ ω ∂P, HarmonicDist (M ω) (rest ω)) ∧
      GreenGiven P (readSigma P (fun ω => (stop ω, last ω))) h M rest ∧
      ∀ᵐ ω ∂P, (∀ t : ℝ≥0, ¬ (t : ℝ≥0∞) < last ω) ∧
        (∀ y : ℝ, (y : ℂ) ∉ seg ω → y ∉ b.changes →
          Tendsto (hvalue (M ω)) (𝓝[rest ω] (y : ℂ)) (𝓝 (b.value y))) := by
  intro last stop seg rest
  have hζ := life_zero_of_not_ready hη hw
  have h0 : ∀ᵐ ω ∂P, η ω 0 = x := by
    obtain ⟨h', Y, F, Bm, -, -, -, hae⟩ := flow_signed (x := x) hk.1 hη
    filter_upwards [hae, hζ] with ω h1 h2
    have h3 : (Y ω).η 0 = 0 := h1.2.1.1.1
    have h4 := h1.2.2.2 0 zero_le
    rw [h3] at h4
    exact sub_eq_zero.1 h4.symm
  have hl : ∀ᵐ ω ∂P, last ω = 0 := by
    filter_upwards [hζ] with ω h1
    show min (τ ω) (ζ ω) = 0
    rw [h1]
    exact min_eq_right zero_le
  have hV : ∀ᵐ ω ∂P, (stop ω, last ω) = (fun _ => (x : ℂ), 0) := by
    filter_upwards [hl, h0] with ω h1 h2
    refine Prod.ext (funext fun s => ?_) h1
    show η ω (min (s : ℝ≥0∞) (last ω)).toNNReal = x
    rw [h1, min_eq_right zero_le]
    simpa using h2
  have hm : Measurable h := hh.1
  obtain ⟨hHD, hGG⟩ := idle_mean hb hm hlaw x (fun ω => (stop ω, last ω)) hV
  refine ⟨fun _ => regular hWin b.mean, hHD, hGG, ?_⟩
  have hlim := line_limits (V := fun ω => (stop ω, last ω)) (K := seg) hb hm hlaw measurable_const
    (fun _ => isClosed_closure) hGG hHD
  filter_upwards [hlim, hl] with ω h1 h2
  exact ⟨fun t ht => by rw [h2] at ht; exact absurd ht (not_lt.2 zero_le), h1⟩

end IGBlueprint.PrintedIV.Segment
