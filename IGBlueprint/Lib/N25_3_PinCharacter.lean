import IGBlueprint.Lib.N30_2EnergyDistribution
import IGBlueprint.Lib.N30_2CompletedMultiplier
import IGBlueprint.Lib.N21_2AnchorRestrict
import IGBlueprint.Lib.N25_2Pin

/-! 25.3: pinning does not change an admissible character. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open scoped NNReal ENNReal Real Classical RealInnerProductSpace
namespace IGBlueprint.Lib.N25_3
open QuantumZipper QuantumZipper.K3 LQGMetric LQGMetric.MarkovZB LQGMetric.MarkovGauss
open LQGMetric.MarkovGermVer LQGMetric.Blueprint
open N22_1 N30_2CompletedMultiplier N30_2EnergyDistribution

theorem PinCharacter {g : Gauge} (hg : g.plane) {W : Window} (hw : (points W).Nonempty)
    {φ : Test W} (hp : g.frequencies φ) (F : Fld W) :
    IGBlueprint.cis (g.pin F φ) = IGBlueprint.cis (F φ) ∧
      (IGBlueprint.mass φ = 0 → g.pin F φ = F φ) := by
  cases g with
  | absolute => exact absurd hg id
  | constants =>
    have hm : IGBlueprint.mass φ = 0 := hp
    have h : Gauge.constants.pin F φ = F φ := by
      rw [N25_2Pin.pin_constants_apply, hm, mul_zero, sub_zero]
    exact ⟨by rw [h], fun _ => h⟩
  | turns r =>
    have hr : 0 < r := hg
    refine ⟨N21_2.character_reduce_window hr (N25_2Pin.mass_unitTest hw) hp F, fun hm => ?_⟩
    rw [N25_2Pin.pin_turns hw hr]
    unfold N25_2Pin.canon
    rw [N25_2Pin.shift_apply, hm, mul_zero, add_zero]

end IGBlueprint.Lib.N25_3
