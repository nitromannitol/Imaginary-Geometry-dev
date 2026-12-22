import IGBlueprint.Lib.N27_1_MatchedObs
import IGBlueprint.Lib.N27_1_WallEnd
import IGBlueprint.Lib.N27_1_WallTurn
import IGBlueprint.Lib.N27_1_AllContacts
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6
open scoped N25Bank

/-- IG 27.1 card 402: the collar condition at a contact with the window boundary. -/
theorem ShoreCollar {k y : ℝ} {e : Side} {r : ℝ × PlaneRay} {f : ℂ → ℂ} {a g : ℂ → ℝ}
    (hy : y ∈ e.ray) (hd : DifferentiableOn ℂ f IGBlueprint.H) (hi : InjOn f IGBlueprint.H)
    (hm : MapsTo f IGBlueprint.H (points (cutResidual WallU r))) (hc : contactMean k e r g)
    {t : ℝ} (he : realEscape (cutResidual WallU r) f t)
    (hk : flowing k) (ht : |t-y| < |y|/2) {p : ℂ} (hp : p ∉ points WallU)
    (hV : points (cutResidual WallU r) = points WallU \ r.2.trace r.1)
    (h : Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 p))
    (ha : Tendsto a (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (e.sign * fullTurn))) :
    wallCollar (cutResidual WallU r) k e y f a g t := by
  have hpV : p ∉ points (cutResidual WallU r) := by
    rw [hV]
    exact fun h => hp h.1
  have h1 := (hc f hd hi hm t he p h).2 hp
  exact ⟨⟨p, hpV, h⟩, fun _ => ⟨(WallEnd (k := k) hy hk ht).2.1, WallTurn hy hk ht h1 ha⟩⟩

end IGBlueprint.Lib.N27_1
