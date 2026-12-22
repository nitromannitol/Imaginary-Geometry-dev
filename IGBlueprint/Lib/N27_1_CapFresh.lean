import IGBlueprint.Lib.N27_2Turn
import IGBlueprint.Lib.N27_1WallGap
import IGBlueprint.Lib.N27_1_PastFresh

/-! 27.1: a contact arc inside a cap away from the past is fresh. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N27_1
open IGBlueprint IGBlueprint.Lib LQGMetric

theorem CapFresh {a b : Passage} {s t T : ℝ} {C : Set ℂ} (he : a.pos s = b.pos t)
    (hT : s < T) (hiA : a.isolatedIn (a.I ∩ Iic T) s)
    (harc : b.localArc t) (htI : Iic t ⊆ b.I) (hbC : ContinuousOn b.pos (Iic t))
    {z : ℂ} (hstart : Tendsto b.pos atBot (𝓝 z)) (hne : b.pos t ≠ z)
    (hcap : b.pos '' (b.I ∩ Iio t) ⊆ C) (hd : Disjoint C (a.earlier T)) :
    b.fresh t := by

  refine PastFresh harc htI hbC hstart hne fun u hu h => ?_
  have h1 : b.pos u ∈ C := hcap ⟨u, ⟨htI (le_of_lt hu), hu⟩, rfl⟩
  have h2 : a.pos s ∈ a.earlier T := subset_closure ⟨s, hiA.2.1, rfl⟩
  exact Set.disjoint_left.1 hd h1 (by rw [h, ← he]; exact h2)

end IGBlueprint.Lib.N27_1
