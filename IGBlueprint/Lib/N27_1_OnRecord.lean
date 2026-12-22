import IGBlueprint.Lib.N27_1_OnFrame

/-! Node 27.1, piece 15b: the trial probabilities diverge for almost every input of a record. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1.Q025
open IGBlueprint IGBlueprint.Lib LQGMetric
open IGBlueprint.Lib.N27_1 N25_6
open RefLaw RefScale RefSucc CollarRef
open InteractingSLE.Chart (pullField)

namespace Items
namespace Diverge
variable {Ω : Type} [MeasurableSpace Ω] {d : Exp Ω} {p : d.Plan}
  {k : ℝ} {j : ℕ} {r : Rc} {c : Frame d.b} {S : Set WallSample}

-- 15b
theorem onRecord (hk : flowing k) (hv : d.valid k) (hp : d.prepared k j p)
    (hc : d.goodFrame k p r c) (hS : MeasurableSet S)
    (hs : 0 < wallLaw k d.e S)
    (h : ∀ᵐ x ∂p.R r, ∀ᶠ n in atTop,
      refSucc k d.e S trialDisk (c.scaled n x.1) ≤ d.prob p x n) :
    ∀ᵐ x ∂p.R r, ∑' n, d.prob p x n = ∞ := by
  filter_upwards [onFrame hk hv hp hc hS hs, h] with x hx hle
  have h1 : ∑' n, min (refSucc k d.e S trialDisk (c.scaled n x.1)) (d.prob p x n) = ∞ := by
    refine tsum_eq_top_of_eventuallyEq
      (g := fun n => refSucc k d.e S trialDisk (c.scaled n x.1)) (fun n => ?_) ?_ hx
    · exact ne_top_of_le_ne_top ENNReal.one_ne_top
        ((refSucc_spec n22_1 hk d.e S trialDisk).2.1 _)
    · filter_upwards [hle] with n hn
      exact min_eq_left hn
  exact top_le_iff.1 (h1 ▸ ENNReal.tsum_le_tsum fun n => min_le_right _ _)

end Diverge
end Items
end IGBlueprint.Lib.N27_1.Q025
