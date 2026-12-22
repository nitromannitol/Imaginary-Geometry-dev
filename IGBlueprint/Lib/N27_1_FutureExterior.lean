import IGBlueprint.Lib.N27_1_KeepFoot
import IGBlueprint.Lib.N27_1TipCut

/-! Node 27.1, card 247: the later times of the ray are exterior to the cut. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1

open IGBlueprint IGBlueprint.Lib LQGMetric
open TipCut

theorem FutureExterior {b : PlaneRay} {s : ℝ}
    {q : ℂ} {d : ℝ} {U : Set Sph} {F : SphereMap}
    (hf : Extended F half U)
    (hm : MapsTo (fun z => localCoord F z - Complex.I) IGBlueprint.H (b.exterior s))
    {T : ℝ} (ht : ∀ t ∈ Ioc s T, pt (above b t) ∈ U) :
    ∀ t ∈ Ioo s T, b.η t ∈ b.exterior s := by
  intro t htm
  have h := hf.1.2.2.1.surjOn (ht t ⟨htm.1, htm.2.le⟩)
  obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := h
  have e' : localCoord F z = above b t := by
    show value (F (pt z)) = above b t
    rw [e]
    rfl
  have h2 := hm hz
  simp only [e', above, add_sub_cancel_right] at h2
  exact h2

end IGBlueprint.Lib.N27_1
