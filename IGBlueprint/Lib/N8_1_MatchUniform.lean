import IGBlueprint.Lib.N8_1_ConnectMoving
import IGBlueprint.Lib.StrongMarkovJoint
import IGBlueprint.Lib.N2_3Code

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N8_1StageAlign
open IGBlueprint IGBlueprint.Lib N7_3Base N7_3Geometry N8_2PassPrem

/-- Sequential convergence on matched pairs gives an eventual bound that is uniform in the match. -/
theorem MatchUniform {X Y : Type} {R : ℕ → X → Y → Prop} {f : X → ℝ} {g : ℕ → Y → ℝ}
    {x : X} (h : ∀ (m : ℕ → ℕ), Tendsto m atTop atTop → ∀ y : ℕ → Y,
      (∀ j, R (m j) x (y j)) → Tendsto (fun j => g (m j) (y j)) atTop (𝓝 (f x))) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ y, R n x y → |g n y - f x| < δ := by
  by_contra hcon
  rw [eventually_atTop] at hcon
  push Not at hcon
  choose m hm y hR hbad using hcon
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono hm tendsto_id
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp (h m hmt y hR) δ hδ).exists
  rw [Real.dist_eq] at hj
  exact absurd hj (not_lt.mpr (hbad j))

end IGBlueprint.Lib.N8_1StageAlign
