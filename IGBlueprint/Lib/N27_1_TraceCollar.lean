import IGBlueprint.Lib.N27_1_MatchedObs
import IGBlueprint.Lib.N27_1_WallStart
import IGBlueprint.Lib.N27_1_AllContacts
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric
open N25_6
open scoped N25Bank

/-- IG 27.1 card 401: the collar condition at a contact with the trace. -/
theorem TraceCollar {k y : ℝ} {e : Side} {r : ℝ × PlaneRay} {f : ℂ → ℂ} {a g : ℂ → ℝ}
    (hy : y ∈ e.ray) (hd : DifferentiableOn ℂ f IGBlueprint.H) (hi : InjOn f IGBlueprint.H)
    (hm : MapsTo f IGBlueprint.H (points (cutResidual WallU r))) (hc : contactMean k e r g)
    {t : ℝ} (he : realEscape (cutResidual WallU r) f t)
    (ht : |t| < |y|/2) {p : ℂ} (hp : p ∈ r.2.trace r.1)
    (hV : points (cutResidual WallU r) = points WallU \ r.2.trace r.1)
    (h : Tendsto f (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 p))
    (hw : t ≠ 0 → Tendsto (fun z => r.2.mean (Seed.flow k 0 0) r.1 (f z) - chi k * a z)
      (𝓝[IGBlueprint.H] (t : ℂ)) (𝓝 (if t < 0 then -lam k else lam k))) :
    wallCollar (cutResidual WallU r) k e y f a g t := by
  have hpV : p ∉ points (cutResidual WallU r) := by
    rw [hV]
    exact fun h => h.2 hp
  refine ⟨⟨p, hpV, h⟩, fun ht0 => ⟨(WallStart (k := k) hy ht0 ht).1, ?_⟩⟩
  have h2 := ((hc f hd hi hm t he p h).1 hp).add (hw ht0)
  rw [zero_add] at h2
  rw [(WallStart (k := k) hy ht0 ht).2]
  exact h2.congr fun z => by ring

end IGBlueprint.Lib.N27_1
