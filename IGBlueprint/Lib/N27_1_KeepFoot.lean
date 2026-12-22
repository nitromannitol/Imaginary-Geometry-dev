import IGBlueprint.Lib.N25_1Replay
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

def frontAt (a : PlaneRay) (s : ℝ) : Set ℂ :=
  (fun z : ℂ => z + Complex.I) '' a.trace s

def above (a : PlaneRay) (s : ℝ) := a.η s + Complex.I

/-- IG 27.1 card 222: a fixed foot on the front stays on the front of an earlier cut. -/
theorem KeepFoot {a : PlaneRay} {T : ℝ} {q : ℂ}
    (hq : q ∈ frontAt a T) (hn : q ≠ above a T) :
    ∀ᶠ s in 𝓝[<] T, ∃ u < s, q ∈ frontAt a u := by
  obtain ⟨p, hp, rfl⟩ := hq
  rcases hp with hp | ⟨v, hv, rfl⟩
  · refine Eventually.of_forall (fun s => ?_)
    exact ⟨s-1, by linarith, p, Or.inl hp, rfl⟩
  · have hvT : v < T := lt_of_le_of_ne hv (fun h => hn (by rw [h]; rfl))
    have h2 : ∀ᶠ s in 𝓝[<] T, v < s := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hvT)
    filter_upwards [h2] with s hs
    exact ⟨v, hs, a.η v, Or.inr ⟨v, self_mem_Iic, rfl⟩, rfl⟩

end IGBlueprint.Lib.N27_1
