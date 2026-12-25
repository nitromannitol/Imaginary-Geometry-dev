import IGBlueprint.Lib.N27_1CorridorFit
import IGBlueprint.Lib.N5_4ActualCorridor
import IGBlueprint.Lib.N25_6CorridorArc
import IGBlueprint.Lib.N17_2Far
import IGBlueprint.Lib.N5_4CorridorLaw
import IGBlueprint.Lib.N4_1ExperimentEquivActual
import IGBlueprint.Lib.N4_5ZT
import IGBlueprint.Lib.N27_1_DirectInside

/-! 27.1: direct landings give the decoder set positive mass. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem DecoderMass {k : ℝ} {w : Word} {obs : Window} {J : Set ℝ}
    (hp : Positive (paired k w) {z | landsIn obs J z.1})
    {Y : Curve × HField → ℕ → Curve} {B : Set (ℕ → Curve)}
    (hd : ∀ᵐ z ∂paired k w, landsIn obs J z.1 → Y z ∈ B) :
    0 < paired k w (Y ⁻¹' B) := by
  obtain ⟨D, hD, hDs, hpos⟩ := hp
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h1 : ∀ᵐ z ∂paired k w, z ∉ Y ⁻¹' B := measure_eq_zero_iff_ae_notMem.1 h0
  have h2 : ∀ᵐ z ∂paired k w, z ∉ D := by
    filter_upwards [h1, hd] with z hz hz' hzD
    exact hz (hz' (hDs hzD))
  exact (ne_of_gt hpos) (measure_eq_zero_iff_ae_notMem.2 h2)

end IGBlueprint.Lib.N27_1
